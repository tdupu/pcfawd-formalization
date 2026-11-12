/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.CoreDefs
public import PreimageFields.Residue
public import PreimageFields.GoodOpen
public import Pcf.Bounding.GlobalNormalizationFinite
public import Pcf.Bounding.PointRamificationIdx
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# R1, reduction of the geometric core to normal `X` (`preimage-fields.tex` l.420–437).
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

section Subfield

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

/-- **Subfields** (Stacks 0EXR): if `L' ≤ L` are finite extensions of `K` inside `K̄` and `L` is
unramified outside `S`, so is `L'`. A prime of `O_{L'}` lies under a prime of `O_L`, and
unramifiedness descends along `R → O_{L'} → O_L` (`Algebra.IsUnramifiedAt.of_liesOver`). -/
theorem IsUnramifiedOutside.of_le [IsDedekindDomain R] [IsFractionRing R K] [CharZero K]
    {L L' : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K L]
    [FiniteDimensional K L'] (hle : L' ≤ L) {S : Set (Ideal R)}
    (h : IsUnramifiedOutside R (L := L) S) : IsUnramifiedOutside R (L := L') S := by
  intro 𝔭 hp h0 hS P' hP' hlo
  let A := integralClosure R L'
  let B := integralClosure R L
  have : IsDedekindDomain A := integralClosure.isDedekindDomain R K L'
  have : Module.Finite R A := IsIntegralClosure.finite R K L' A
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  let i : L' →ₐ[R] L := (IntermediateField.inclusion hle).restrictScalars R
  let f : A →ₐ[R] B := i.mapIntegralClosure
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r ↦ (f.commutes r).symm)
  have hf : Function.Injective (algebraMap A B) := by
    intro a b hab
    have := congrArg (fun z : B ↦ (z : L)) hab
    exact Subtype.ext (i.toRingHom.injective this)
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hf
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.tower_top R
  have : Module.IsTorsionFree A B := FaithfulSMul.to_isTorsionFree A B
  obtain ⟨P, -, hP, hPP'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P' (⊥ : Ideal B)
    (by simp [← RingHom.ker_eq_comap_bot])
  have : P.LiesOver P' := ⟨hPP'.symm⟩
  have : P.LiesOver 𝔭 := Ideal.LiesOver.trans P P' 𝔭
  have : Algebra.IsUnramifiedAt R P := h 𝔭 hp h0 hS P hP inferInstance
  exact Algebra.IsUnramifiedAt.of_liesOver R P' P

end Subfield

section Residue

variable {K : Type u} [Field K]

/-- The residue field map of a morphism over `K` is a map of `K`-algebras for
`residueAlgebra`. -/
theorem residueFieldMap_algebraMap {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] (f : Y ⟶ X) [f.IsOver (Spec (.of K))] (y : Y) (k : K) :
    f.residueFieldMap y (letI := residueAlgebra K X (f y); algebraMap K _ k) =
      (letI := residueAlgebra K Y y; algebraMap K _ k) := by
  have h : Spec.preimage (X.fromSpecResidueField (f y) ≫ (X ↘ Spec (.of K))) ≫
      f.residueFieldMap y = Spec.preimage (Y.fromSpecResidueField y ≫ (Y ↘ Spec (.of K))) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc, comp_over]
  exact congrArg (fun g ↦ g.hom k) h

/-- A `K`-embedding of `κ(y)` induces one of `κ(f y)` with smaller image. -/
theorem exists_residueEmbedding_range_le {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] (f : Y ⟶ X) [f.IsOver (Spec (.of K))] (y : Y)
    (τ : ResidueEmbedding K y) : ∃ σ : ResidueEmbedding K (f y), σ.range ≤ τ.range := by
  let := residueAlgebra K X (f y)
  let := residueAlgebra K Y y
  let r : X.residueField (f y) →ₐ[K] Y.residueField y :=
    { (f.residueFieldMap y).hom with
      commutes' := residueFieldMap_algebraMap f y }
  let τ' : Y.residueField y →ₐ[K] AlgebraicClosure K := τ
  refine ⟨τ'.comp r, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨r a, rfl⟩

end Residue

section PCF

open Pcf.Palomar

/-- Precomposition with an isomorphism does not change the stalk index. -/
theorem ramificationIndexAt_iso_comp {U X Y : Scheme.{u}} (j : U ⟶ X) [IsIso j] (f : X ⟶ Y)
    (x : U) : ramificationIndexAt (j ≫ f) x = ramificationIndexAt f (j x) := by
  let e := asIso (j.stalkMap x)
  have h := Pcf.ramificationIdx_maximalIdeal_eq_of_ringEquiv
    (f.stalkMap (j x)).hom ((j ≫ f).stalkMap x).hom (RingEquiv.refl _)
    e.commRingCatIsoToRingEquiv (by
      rw [Scheme.Hom.stalkMap_comp]
      rfl)
  exact h.symm

/-- Postcomposition with an isomorphism does not change the stalk index. -/
theorem ramificationIndexAt_comp_iso {U V Y : Scheme.{u}} (g : U ⟶ V) (i : V ⟶ Y) [IsIso i]
    (x : U) : ramificationIndexAt (g ≫ i) x = ramificationIndexAt g x := by
  let e := asIso (i.stalkMap (g x))
  exact Pcf.ramificationIdx_maximalIdeal_eq_of_ringEquiv
    ((g ≫ i).stalkMap x).hom (g.stalkMap x).hom e.commRingCatIsoToRingEquiv
    (RingEquiv.refl _) (by
      rw [Scheme.Hom.stalkMap_comp]
      rfl)

/-- PCF transfers along a conjugation by an isomorphism `e` with `g ≫ e = e ≫ f`. -/
theorem isPCF_of_comp_iso {A B : Scheme.{u}} (e : A ⟶ B) [IsIso e] (g : A ⟶ A) (f : B ⟶ B)
    (h : g ≫ e = e ≫ f) (hf : IsPCF f) : IsPCF g := by
  have hsc : Function.Semiconj e g f := fun z ↦ by
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  have hsub : postcriticalSet g ⊆ ⇑e ⁻¹' postcriticalSet f := by
    rintro _ ⟨a, ha, hram, n, rfl⟩
    refine ⟨e a, ?_, ?_, n, (hsc.iterate_right (n + 1) a).symm⟩
    · exact (coheight_eq_of_isOpenImmersion e).trans ha
    · rwa [← ramificationIndexAt_iso_comp, ← h, ramificationIndexAt_comp_iso]
  exact (hf.preimage e.isOpenEmbedding.injective.injOn).subset hsub

end PCF

variable (R : Type u) {K : Type u} [CommRing R] [Field K] [Algebra R K]

variable [IsDedekindDomain R] [IsFractionRing R K] [CharZero K]

/-- **R1, reduction to normal `X`** (l.420–437): pass to the normalization `X̃`, lift `φ`, use
the finitely many points of `X̃` over `x` and `κ(β) ⊆ κ(β̃)`. -/
theorem core_of_normalCore (hN : NormalCore R K)
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsSeparated (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    (hpcf : Pcf.Palomar.IsNormalizedPCF φ) (x : X) (hx : IsClosed ({x} : Set X)) :
    CoreConclusion R (K := K) φ x := by
  classical
  set s := X ↘ Spec (.of K)
  set ν := Pcf.Palomar.normalizationMap X
  have : IsFinite ν := Pcf.schemeGlobalNormalizationMap_isFinite X K s
  let : (Pcf.Palomar.normalization X).Over (Spec (.of K)) := ⟨ν ≫ s⟩
  have : ν.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsSeparated (Pcf.Palomar.normalization X ↘ Spec (.of K)) :=
    inferInstanceAs (IsSeparated (ν ≫ s))
  have : LocallyOfFiniteType (Pcf.Palomar.normalization X ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ s))
  have : QuasiCompact (Pcf.Palomar.normalization X ↘ Spec (.of K)) :=
    inferInstanceAs (QuasiCompact (ν ≫ s))
  set φ' := Pcf.schemeGlobalNormalizationLift φ
  have : Surjective φ' :=
    surjective_of_isDominant_of_isClosed_range _ φ'.isClosedMap.isClosed_range
  have : φ'.IsOver (Spec (.of K)) := ⟨by
    change φ' ≫ ν ≫ s = ν ≫ s
    rw [← Category.assoc, Pcf.schemeGlobalNormalizationLift_comp, Category.assoc, comp_over]⟩
  have hpcf' : Pcf.Palomar.IsNormalizedPCF φ' := by
    intro g hg
    have := Pcf.normalScheme_normalizationMap_isIso (Pcf.Palomar.normalization X)
    exact isPCF_of_comp_iso _ g φ' hg.1 (hpcf φ' (Pcf.Palomar.isNormalizationLift_lift φ))
  have : Finite (ν ⁻¹' {x}) := (ν.finite_preimage (Set.finite_singleton x)).to_subtype
  have hcl (y : ν ⁻¹' {x}) : IsClosed ({y.1} : Set _) :=
    isClosed_singleton_of_isFinite ν (by rw [show ν y.1 = x from y.2]; exact hx)
  choose S hS hSun using fun y : ν ⁻¹' {x} ↦ hN _ φ' hpcf' y.1 (hcl y)
  refine ⟨⋃ y, S y, Set.finite_iUnion hS, ?_⟩
  intro n β hβ
  obtain ⟨β', rfl⟩ := ν.surjective β
  have hy : ν ((⇑φ')^[n] β') = x := by
    rw [normalizationMap_lift_iterate_apply, hβ]
  obtain ⟨τ, hτ⟩ := hSun ⟨_, hy⟩ n β' rfl
  obtain ⟨σ, hσ⟩ := exists_residueEmbedding_range_le ν β' τ
  have h1 := finiteDimensional_residueField (K := K) φ' (hcl ⟨_, hy⟩) (n := n) (β := β') rfl
  have h2 := finiteDimensional_residueField (K := K) φ hx hβ
  have := finiteDimensional_range h1 τ
  have := finiteDimensional_range h2 σ
  exact ⟨σ, (hτ.mono (Set.subset_iUnion S ⟨_, hy⟩)).of_le hσ⟩

end PreimageFields
