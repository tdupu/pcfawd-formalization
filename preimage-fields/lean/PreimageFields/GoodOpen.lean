/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import Pcf.Palomar.Statement
public import Pcf.Palomar.Bridge
public import Pcf.Bounding.SchemeExtraction
public import Pcf.Bounding.NormalSchemePCFComparison
public import Pcf.Bounding.AllCodimEtaleOfGoodCharZero
public import Pcf.Bounding.CriticalLoci
public import Pcf.Bounding.SingularLocusClosedPerfectField
public import Pcf.Bounding.RegularLocus
public import Pcf.Bounding.GlobalNormalizationNormal
public import Pcf.Bounding.SchemeDynamics
public import Pcf.Stacks.Purity.Tag0BMBSchemeAPI
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# `lem:good-open` (`latex/preimage-fields.tex`)
Invariant étale open set; used by `posDimNormalCore` in `Core.lean`.

* `goodOpenPC φ` : the image in `X` of the post-critical set of the lift of `φ` to the
  normalization (an isomorphism, `X` being normal); finite when `φ` is normalized-PCF.
* `formallyEtale_stalkMap_of_coheight_eq_one` : `φ` is étale at codimension-one points not
  mapping into `goodOpenPC φ` (ramification index one, characteristic zero).
* `formallyEtale_stalkMap_of_notMem` : purity of the branch locus (Stacks `0BMB`, via
  `Pcf.Stacks.exists_etale_of_zariskiNagataPurity_of_locallyOfFiniteType`) at points over
  the complement of `closure (goodOpenPC φ) ∪ Sing X`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

open Pcf Pcf.Palomar

section PC

variable {X : Scheme.{u}} [IsIntegral X] (φ : X ⟶ X) [IsFinite φ] [IsDominant φ]

/-- The image in `X` of the post-critical set of the lift of `φ` to the normalization. -/
noncomputable def goodOpenPC : Set X :=
  normalizationMap X '' postcriticalSet (schemeGlobalNormalizationLift φ)

theorem normalizationMap_lift_apply (z : normalization X) :
    normalizationMap X (schemeGlobalNormalizationLift φ z) = φ (normalizationMap X z) := by
  rw [← Scheme.Hom.comp_apply, schemeGlobalNormalizationLift_comp, Scheme.Hom.comp_apply]

theorem normalizationMap_lift_iterate_apply (n : ℕ) (z : normalization X) :
    normalizationMap X ((⇑(schemeGlobalNormalizationLift φ))^[n] z) =
      (⇑φ)^[n] (normalizationMap X z) :=
  Function.Semiconj.iterate_right (fun z ↦ normalizationMap_lift_apply φ z) n z

theorem mapsTo_goodOpenPC : Set.MapsTo φ (goodOpenPC φ) (goodOpenPC φ) := by
  rintro _ ⟨_, ⟨x, hx, hram, n, rfl⟩, rfl⟩
  refine ⟨_, ⟨x, hx, hram, n + 1, rfl⟩, ?_⟩
  rw [Function.iterate_succ_apply', normalizationMap_lift_apply]

theorem finite_goodOpenPC (h : IsNormalizedPCF φ) : (goodOpenPC φ).Finite :=
  ((isNormalizedPCF_iff_lift φ).mp h).image _

theorem eq_genericPoint_of_coheight_eq_zero {y : X} (hy : Order.coheight y = 0) :
    y = genericPoint X := by
  have hle : y ≤ genericPoint X :=
    Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ y))
  exact ((Scheme.le_iff_specializes.mp (Order.coheight_eq_zero.mp hy hle)).antisymm
    (Scheme.le_iff_specializes.mp hle)).eq

variable [IsNormalScheme X] [IsLocallyNoetherian X]

theorem coheight_iterate_apply (n : ℕ) (z : X) :
    Order.coheight ((⇑φ)^[n] z) = Order.coheight z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, coheight_apply_eq_of_finite_dominant_normal]

theorem coheight_of_mem_goodOpenPC {p : X} (hp : p ∈ goodOpenPC φ) : Order.coheight p = 1 := by
  obtain ⟨_, ⟨x, hx, -, n, rfl⟩, rfl⟩ := hp
  have : IsIso (normalizationMap X) := normalScheme_normalizationMap_isIso X
  rw [normalizationMap_lift_iterate_apply, coheight_iterate_apply]
  exact (coheight_eq_of_isOpenImmersion (normalizationMap X)).trans hx


/-- In characteristic zero, `φ` is formally étale at a codimension-one point `x'` whose image is
not in `goodOpenPC φ`: otherwise the lift to the normalization is ramified at the corresponding
point, whose image is then post-critical. -/
theorem formallyEtale_stalkMap_of_coheight_eq_one (K : Type u) [Field K] [CharZero K]
    (s : X ⟶ Spec (.of K)) {x' : X} (hx' : Order.coheight x' = 1) (hP : φ x' ∉ goodOpenPC φ) :
    (φ.stalkMap x').hom.FormallyEtale := by
  have : IsIso (normalizationMap X) := normalScheme_normalizationMap_isIso X
  have : IsLocallyNoetherian (normalization X) :=
    isLocallyNoetherian_of_isOpenImmersion (normalizationMap X)
  set g := schemeGlobalNormalizationLift φ
  let z := (inv (normalizationMap X)) x'
  have hz : normalizationMap X z = x' := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  have hc : Order.coheight z = 1 := by
    rw [← coheight_eq_of_isOpenImmersion (normalizationMap X)]
    exact hz ▸ hx'
  rw [← hz, ← normalScheme_formallyEtale_normalizationLift_iff φ z]
  refine formallyEtale_of_ramificationIdx_eq_one_of_charZero K (normalizationMap X ≫ s) g
    ⟨z, hc⟩ ?_
  have hpos := schemeDivisorRamificationIdx_pos g ⟨z, hc⟩
  by_contra hne
  refine hP ⟨g z, ⟨z, hc, ?_, 0, rfl⟩, ?_⟩
  · change 1 < schemeDivisorRamificationIdx g ⟨z, hc⟩
    omega
  · rw [normalizationMap_lift_apply, hz]


/-- Purity of the branch locus: `φ` is formally étale at every `y` whose image is outside
`closure (goodOpenPC φ) ∪ Sing X`. -/
theorem formallyEtale_stalkMap_of_notMem (K : Type u) [Field K] [CharZero K]
    (s : X ⟶ Spec (.of K)) {y : X}
    (hy : φ y ∉ closure (goodOpenPC φ) ∪ stalkSingularLocus X) :
    (φ.stalkMap y).hom.FormallyEtale := by
  by_cases hpos : 1 ≤ ringKrullDim (X.presheaf.stalk y)
  · have : IsRegularLocalRing (X.presheaf.stalk (φ y)) :=
      isRegularLocalRing_stalk_of_notMem_stalkSingularLocus fun h ↦ hy (Or.inr h)
    have := IsNormalScheme.stalk_integrallyClosed X y
    have hdim : ringKrullDim (X.presheaf.stalk y) = ringKrullDim (X.presheaf.stalk (φ y)) := by
      rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
        coheight_apply_eq_of_finite_dominant_normal]
    obtain ⟨W, hyW, hW⟩ :=
      Stacks.exists_etale_of_zariskiNagataPurity_of_locallyOfFiniteType φ y
      (φ.quasiFiniteAt y) hdim hpos fun x' hx'y hx'1 ↦ by
        have hc : Order.coheight x' = 1 := by
          rw [ringKrullDim_stalk_eq_coheight] at hx'1
          exact_mod_cast hx'1
        have hP : φ x' ∉ goodOpenPC φ := fun h ↦ hy (Or.inl
          ((hx'y.map φ.continuous).mem_closed isClosed_closure (subset_closure h)))
        have h := formallyEtale_stalkMap_of_coheight_eq_one φ K s hc hP
        let := (φ.stalkMap x').hom.toAlgebra
        have : Algebra.FormallyEtale (X.presheaf.stalk (φ x')) (X.presheaf.stalk x') := h
        exact (inferInstance :
          Algebra.FormallyUnramified (X.presheaf.stalk (φ x')) (X.presheaf.stalk x'))
    have h := hW.stalkMap_formallyEtale ⟨y, hyW⟩
    rw [Scheme.Hom.stalkMap_comp W.ι φ ⟨y, hyW⟩] at h
    exact (@RingHom.RespectsIso.cancel_right_isIso _ formallyEtale_respectsIso _ _ _
      (φ.stalkMap (W.ι ⟨y, hyW⟩)) (W.ι.stalkMap ⟨y, hyW⟩)
      (IsOpenImmersion.instIsIsoCommRingCatStalkMap W.ι ⟨y, hyW⟩)).mp h
  · have h0 : Order.coheight y = 0 := by
      rw [ringKrullDim_stalk_eq_coheight] at hpos
      have : Order.coheight y < 1 := by exact_mod_cast not_le.mp hpos
      exact Order.lt_one_iff.mp this
    obtain rfl := eq_genericPoint_of_coheight_eq_zero h0
    have := charZero_stalk_of_field K s (genericPoint X)
    exact formallyEtale_stalkMap_genericPoint_of_finite_dominant_charZero φ


end PC

variable {K : Type u} [Field K] [CharZero K]

/-- **`lem:good-open`, explicit form**: for `Z = PC(φ) ∪ Sing(X)` — here `closure (goodOpenPC φ)`
(the closure of the finitely many postcritical points, i.e. the union of the postcritical
divisors) together with `stalkSingularLocus X` — the open `U = X ∖ Z` is nonempty, satisfies
`φ⁻¹(U) ⊆ U`, and `φ` is étale (formally étale stalks) over `U`. This is the source's `U`. -/
theorem lem_good_open_explicit {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [Pcf.IsNormalScheme X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (hpcf : Pcf.Palomar.IsNormalizedPCF φ) :
    IsClosed (closure (goodOpenPC φ) ∪ stalkSingularLocus X) ∧
      (closure (goodOpenPC φ) ∪ stalkSingularLocus X)ᶜ.Nonempty ∧
      ⇑φ ⁻¹' (closure (goodOpenPC φ) ∪ stalkSingularLocus X)ᶜ ⊆
        (closure (goodOpenPC φ) ∪ stalkSingularLocus X)ᶜ ∧
      ∀ y : X, φ y ∉ closure (goodOpenPC φ) ∪ stalkSingularLocus X →
        (φ.stalkMap y).hom.FormallyEtale := by
  set s := X ↘ Spec (.of K)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  set Z := closure (goodOpenPC φ) ∪ stalkSingularLocus X
  have hZ : IsClosed Z := isClosed_closure.union (isClosed_stalkSingularLocus_of_charZero K s)
  have het (y : X) (hy : φ y ∉ Z) : (φ.stalkMap y).hom.FormallyEtale :=
    formallyEtale_stalkMap_of_notMem φ K s hy
  refine ⟨hZ, ⟨genericPoint X, ?_⟩, ?_, het⟩
  · rintro (h | h)
    · rw [← Set.biUnion_of_singleton (goodOpenPC φ),
        (finite_goodOpenPC φ hpcf).closure_biUnion] at h
      obtain ⟨p, hp, hpη⟩ := Set.mem_iUnion₂.mp h
      have hη : genericPoint X = p :=
        ((genericPoint_spec X).specializes (Set.mem_univ p)).antisymm
          (specializes_iff_mem_closure.mpr hpη) |>.eq
      have h1 := coheight_of_mem_goodOpenPC φ hp
      rw [← hη, Order.coheight_eq_zero.mpr fun b _ ↦
        Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ b))] at h1
      exact zero_ne_one h1
    · exact genericPoint_notMem_stalkSingularLocus h
  · intro y hy
    rintro (h | h)
    · exact hy (Or.inl (map_mem_closure φ.continuous h (mapsTo_goodOpenPC φ)))
    · have hφy : φ y ∉ stalkSingularLocus X := fun h' ↦ hy (Or.inr h')
      rw [stalkSingularLocus_eq_compl_smoothLocus_of_perfectField K s] at h hφy
      rw [Set.notMem_compl_iff] at hφy
      refine h ?_
      have hcomp : φ ≫ s = s := CategoryTheory.comp_over φ (Spec (.of K))
      have h1 : ((φ ≫ s).stalkMap y).hom.FormallySmooth := by
        rw [Scheme.Hom.stalkMap_comp]
        have h2 := het y hy
        let := (φ.stalkMap y).hom.toAlgebra
        have : Algebra.FormallyEtale (X.presheaf.stalk (φ y)) (X.presheaf.stalk y) := h2
        exact RingHom.FormallySmooth.comp hφy
          (inferInstance : Algebra.FormallySmooth (X.presheaf.stalk (φ y)) (X.presheaf.stalk y))
      rw [Scheme.Hom.stalkMap_congr_hom (φ ≫ s) s hcomp y] at h1
      exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mp h1

/-- **`lem:good-open`, existential form**: for normal `X` and finite surjective PCF `φ` in
characteristic zero there is a nonempty open `U` with `φ⁻¹(U) ⊆ U` over which `φ` is étale
(formally étale stalks). The source names `U = X ∖ (PC(φ) ∪ Sing X)`; the proof of the theorem
uses only these properties.

Proof: `U` is the complement of `closure (goodOpenPC φ) ∪ Sing X`. It contains the generic point,
since post-critical points have codimension one. Étaleness over `U` is
`formallyEtale_stalkMap_of_notMem` (purity of the branch locus). If `φ y ∈ U` then
`y ∉ closure PC` because `φ` maps `PC` into itself, and `y` is regular because, over a field of
characteristic zero, regular means smooth over `K`, and `φ` is étale at `y`. -/
theorem lem_good_open {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [Pcf.IsNormalScheme X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (hpcf : Pcf.Palomar.IsNormalizedPCF φ) :
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ ⇑φ ⁻¹' U ⊆ U ∧
      ∀ y : X, φ y ∈ U → (φ.stalkMap y).hom.FormallyEtale := by
  obtain ⟨hZ, hne, hinv, het⟩ := lem_good_open_explicit (K := K) φ hpcf
  exact ⟨⟨_, hZ.isOpen_compl⟩, hne, hinv, het⟩
end PreimageFields
