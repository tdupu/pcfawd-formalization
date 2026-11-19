/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Unnormalized.PaperPBranchZeroDifferentials
public import Pcf.Palomar.Bridge
public import Pcf.Bounding.AllCodimChartProofAffine
public import Mathlib.RingTheory.Etale.Locus
public import Pcf.Bounding.CoverDescent
public import Pcf.Bounding.PaperPNormalizationLiftUnique
public import Pcf.Bounding.GlobalNormalizationFinite

/-!
# The full branch and critical loci of `paper-p.tex`

`latex/paper-p.tex`, Definitions `def:crit-unnormalized`, `def:branch-loci` and `def:star-pcf`
(working copy of 2026-11-10). The library's `schemeUnnormalizedBranchZero` etc. are the
*divisorial* parts `Branchᵢ^div`; this file adds the **full** loci, closed subsets of any
codimension:

* `schemeCriticalZeroFull g = Supp Ω_{A/B}` (`Crit₀`);
* `schemeCriticalOneFull g` = points where the stalk map is not formally étale (`Crit₁`);
* `schemeBranchZeroFull g = g(Crit₀)`, `schemeBranchOneFull g = g(Crit₁)` (`Branch₀`, `Branch₁`);
* `schemeBranchZeroNu f = ν(Branch₀(f̃))` for an endomorphism `f` and its normalization lift
  (`Branch₀^ν`);
* `schemePostcriticalFull B f = ⋃ₙ fⁿ(B)` (`PC_*`) and `IsStarPCF B f` (`*`-PCF).

For finite morphisms of varieties, "the stalk map is formally étale" agrees with "étale at the
point" (finite presentation); `Crit₁` uses the formal predicate already used by
`schemeUnnormalizedBranchOne`.

Not imported by `Pcf.lean` (added by the 2026-11-10 Lean loop; see
`ai/2026-11-10-lean-formalization-loop/progress.md`). Build with
`lake build Pcf.PaperP.FullLoci`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Pcf.PaperP

variable {X Y : Scheme.{u}}

/-- `Crit₀(g) = Supp Ω_{A/B}` (`def:crit-unnormalized` (1)). -/
abbrev schemeCriticalZeroFull (g : X ⟶ Y) : Set X := schemeDifferentialSupport g

/-- `Crit₁(g)`: the points of `A` at which `g` is not étale (`def:crit-unnormalized` (2)), with
étaleness of the stalk map in the formal sense. -/
def schemeCriticalOneFull (g : X ⟶ Y) : Set X := {x | SchemeStalkNotFormallyEtaleAt g x}

/-- `Branch₀(g) = g(Supp Ω_{A/B})` (`def:branch-loci` (1)). -/
def schemeBranchZeroFull (g : X ⟶ Y) : Set Y := g '' schemeCriticalZeroFull g

/-- `Branch₁(g)`: the image of the non-étale points (`def:branch-loci` (2)). -/
def schemeBranchOneFull (g : X ⟶ Y) : Set Y := g '' schemeCriticalOneFull g

/-- `Branch₀^ν(f) = ν(Branch₀(f̃))` for an endomorphism `f` of an integral scheme and its lift
`f̃` to the normalization (`def:branch-loci` (4), self-map case). The union over lifts is a
union over one lift: `Pcf.Palomar.existsUnique_isNormalizationLift`. -/
def schemeBranchZeroNu [IsIntegral X] (f : X ⟶ X) : Set X :=
  ⋃ (g : Palomar.normalization X ⟶ Palomar.normalization X)
    (_ : Palomar.IsNormalizationLift f g),
    Palomar.normalizationMap X '' schemeBranchZeroFull g

/-- The `*`-postcritical locus `PC_*(f) = ⋃_{n ≥ 0} fⁿ(B)` of a locus `B = Branch_*(f)`
(`def:star-pcf` (1)). -/
def schemePostcriticalFull (B : Set X) (f : X ⟶ X) : Set X :=
  ⋃ n : ℕ, (⇑f)^[n] '' B

/-- The irreducible components `Irr(Z)` of a subset `Z`: its maximal irreducible subsets. -/
def componentsOf {α : Type*} [TopologicalSpace α] (Z : Set α) : Set (Set α) :=
  {T | Maximal (fun S : Set α ↦ S ⊆ Z ∧ IsIrreducible S) T}

/-- `*`-PCF (`def:star-pcf` (2)): every component `D` of `B = Branch_*(f)` eventually lands in
the iterates of a component `E` of `B` with finite forward orbit: there are such an `E` and an
`N` with `∀ n ≥ N, ∃ m, fⁿ(D) ⊆ fᵐ(E)`. -/
def IsStarPCF (B : Set X) (f : X ⟶ X) : Prop :=
  ∀ D ∈ componentsOf B, ∃ E ∈ componentsOf B,
    (Set.range fun m : ℕ ↦ (⇑f)^[m] '' E).Finite ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, (⇑f)^[n] '' D ⊆ (⇑f)^[m] '' E

/-- `Crit₀` is closed (`lem:branch-zero`, ingredient). -/
theorem isClosed_schemeCriticalZeroFull (g : X ⟶ Y) [LocallyOfFiniteType g] :
    IsClosed (schemeCriticalZeroFull g) :=
  isClosed_schemeDifferentialSupport g

/-- `Branch₀` is closed for a finite morphism (`lem:branch-zero`, closedness of `Branch₀`). -/
theorem isClosed_schemeBranchZeroFull (g : X ⟶ Y) [IsFinite g] :
    IsClosed (schemeBranchZeroFull g) :=
  g.isClosedMap _ (isClosed_schemeCriticalZeroFull g)

/-- The divisorial part of `Branch₀` is the set of divisors contained in the full `Branch₀`
(`def:branch-loci` (3), `i = 0`), restating the library's
`schemeUnnormalizedBranchZero_eq_divisors_in_image_differentialSupport`. -/
theorem schemeUnnormalizedBranchZero_eq_divisors_in_full
    (g : X ⟶ Y) [IsFinite g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (k : Type u) [Field k] [CharZero k]
    [∀ U : Y.affineOpens, Algebra k Γ(Y, U)] :
    schemeUnnormalizedBranchZero g = {E | closure {E.1} ⊆ schemeBranchZeroFull g} :=
  schemeUnnormalizedBranchZero_eq_divisors_in_image_differentialSupport g k

/-- For `A → B` and primes `p = P ∩ A`, the local map `A_p → B_P` is formally étale iff `B` is
étale over `A` at `P` (`A → A_p` is formally étale; `Algebra.FormallyEtale.iff_restrictScalars`). -/
theorem formallyEtale_localRingHom_iff_isEtaleAt {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (P : Ideal B) [P.IsPrime] (p : Ideal A) [p.IsPrime]
    (h : p = P.comap (algebraMap A B)) :
    (Localization.localRingHom p P (algebraMap A B) h).FormallyEtale ↔
      Algebra.IsEtaleAt A P := by
  subst h
  let := (Localization.localRingHom (P.comap (algebraMap A B)) P (algebraMap A B) rfl).toAlgebra
  have : IsScalarTower A (Localization.AtPrime (P.comap (algebraMap A B)))
      (Localization.AtPrime P) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      simp only [RingHom.algebraMap_toAlgebra, Localization.localRingHom_to_map]
      exact IsScalarTower.algebraMap_apply A B _ r
  have : Algebra.FormallyEtale A (Localization.AtPrime (P.comap (algebraMap A B))) :=
    Algebra.FormallyEtale.of_isLocalization (P.comap (algebraMap A B)).primeCompl
  exact (Algebra.FormallyEtale.iff_restrictScalars (R := A)
    (A := Localization.AtPrime (P.comap (algebraMap A B))) (B := Localization.AtPrime P)).symm

/-- On an affine chart, the stalk map is formally étale exactly at the primes in Mathlib's étale
locus of `Γ(U) → Γ(V)`. -/
theorem formallyEtale_stalkMap_iff_mem_etaleLocus (g : X ⟶ Y) {x : X} (U : Y.Opens)
    (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (hx : x ∈ V) :
    (g.stalkMap x).hom.FormallyEtale ↔
      letI := (g.appLE U V hVU).hom.toAlgebra
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.etaleLocus Γ(Y, U) Γ(X, V) := by
  rw [formallyEtale_stalkMap_iff_localRingHom g U hU V hV hVU hx]
  let := (g.appLE U V hVU).hom.toAlgebra
  exact formallyEtale_localRingHom_iff_isEtaleAt (A := Γ(Y, U)) (B := Γ(X, V)) _ _ _

/-- The étale-stalk locus `{x | 𝒪_{Y,g x} → 𝒪_{X,x} formally étale}` is open for `g` locally of
finite presentation; equivalently `Crit₁` is closed (`lem:branch-zero`, ingredient). -/
theorem isClosed_schemeCriticalOneFull (g : X ⟶ Y) [LocallyOfFinitePresentation g] :
    IsClosed (schemeCriticalOneFull g) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [schemeCriticalOneFull, SchemeStalkNotFormallyEtaleAt, Set.mem_compl_iff,
    Set.mem_ofPred_eq, not_not] at hx
  obtain ⟨U, hU, hgx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top (g x))
  obtain ⟨V, hV, hxV, hVle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    X.isBasis_affineOpens (show x ∈ g ⁻¹ᵁ U from hgx)
  replace hU : IsAffineOpen U := hU
  replace hV : IsAffineOpen V := hV
  let := (g.appLE U V hVle).hom.toAlgebra
  have : Algebra.FinitePresentation Γ(Y, U) Γ(X, V) :=
    HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) g inferInstance ⟨U, hU⟩
      ⟨V, hV⟩ hVle
  have := hV.isOpenImmersion_fromSpec
  refine ⟨hV.fromSpec '' Algebra.etaleLocus Γ(Y, U) Γ(X, V), ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hyV : hV.fromSpec q ∈ V := by
      have h : hV.fromSpec q ∈ Set.range hV.fromSpec := ⟨q, rfl⟩
      rwa [hV.range_fromSpec] at h
    have hq' : hV.primeIdealOf ⟨_, hyV⟩ = q :=
      hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hyV⟩)
    simp only [schemeCriticalOneFull, SchemeStalkNotFormallyEtaleAt, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_not]
    exact (formallyEtale_stalkMap_iff_mem_etaleLocus g U hU V hV hVle hyV).mpr
      (by rw [hq']; exact hq)
  · exact hV.fromSpec.isOpenEmbedding.isOpenMap _ Algebra.isOpen_etaleLocus
  · refine ⟨hV.primeIdealOf ⟨x, hxV⟩,
      (formallyEtale_stalkMap_iff_mem_etaleLocus g U hU V hV hVle hxV).mp hx, ?_⟩
    exact hV.fromSpec_primeIdealOf ⟨x, hxV⟩

/-- `Branch₁` is closed for a finite morphism of finite presentation. -/
theorem isClosed_schemeBranchOneFull (g : X ⟶ Y) [IsFinite g] [LocallyOfFinitePresentation g] :
    IsClosed (schemeBranchOneFull g) :=
  g.isClosedMap _ (isClosed_schemeCriticalOneFull g)

/-- `Crit₀ ⊆ Crit₁`: a formally étale stalk map is formally unramified, so `Ω = 0` there. -/
theorem schemeCriticalZeroFull_subset_one (g : X ⟶ Y) :
    schemeCriticalZeroFull g ⊆ schemeCriticalOneFull g := by
  intro x hx hfe
  let := (g.stalkMap x).hom.toAlgebra
  have : Algebra.FormallyEtale (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := hfe
  exact not_subsingleton_iff_nontrivial.mpr hx inferInstance

/-- `Branch₀ ⊆ Branch₁` (`prop:six-inclusions` (1), last inclusion). -/
theorem schemeBranchZeroFull_subset_one (g : X ⟶ Y) :
    schemeBranchZeroFull g ⊆ schemeBranchOneFull g :=
  Set.image_mono (schemeCriticalZeroFull_subset_one g)

/-- The divisorial part of `Branch₁` is the set of divisors contained in the full `Branch₁`
(`def:branch-loci` (3), `i = 1`). -/
theorem schemeUnnormalizedBranchOne_eq_divisors_in_full (g : X ⟶ Y) [IsFinite g]
    [LocallyOfFinitePresentation g] :
    schemeUnnormalizedBranchOne g = {E | closure {E.1} ⊆ schemeBranchOneFull g} := by
  ext E
  rw [Set.mem_ofPred_eq, (isClosed_schemeBranchOneFull g).closure_subset_iff,
    Set.singleton_subset_iff]
  constructor
  · rintro ⟨x, hx, hne⟩
    exact ⟨x, hne, hx⟩
  · rintro ⟨x, hne, hx⟩
    exact ⟨x, hx, hne⟩

/-- The generic point of `B` is not in `Branch₁` (char 0): only the generic point of `A` lies over
it, and there `K(B) → K(A)` is finite separable, hence formally étale (`lem:branch-zero` (b),
properness). -/
theorem genericPoint_notMem_schemeBranchOneFull (g : X ⟶ Y) [IsFinite g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y] [CharZero (Y.presheaf.stalk (genericPoint Y))] :
    genericPoint Y ∉ schemeBranchOneFull g := by
  rintro ⟨x, hx, hgx⟩
  obtain rfl := eq_genericPoint_of_map_eq_genericPoint_of_isFinite g x hgx
  exact hx (formallyEtale_stalkMap_genericPoint_of_cover_charZero g)

/-- The generic point of `B` is not in `Branch₀` (char 0). -/
theorem genericPoint_notMem_schemeBranchZeroFull (g : X ⟶ Y) [IsFinite g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y] [CharZero (Y.presheaf.stalk (genericPoint Y))] :
    genericPoint Y ∉ schemeBranchZeroFull g :=
  fun h ↦ genericPoint_notMem_schemeBranchOneFull g (schemeBranchZeroFull_subset_one g h)

/-- `Branch₁` is a proper subset (`lem:branch-zero` (b)). -/
theorem schemeBranchOneFull_ne_univ (g : X ⟶ Y) [IsFinite g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y] [CharZero (Y.presheaf.stalk (genericPoint Y))] :
    schemeBranchOneFull g ≠ Set.univ :=
  fun h ↦ genericPoint_notMem_schemeBranchOneFull g (h ▸ Set.mem_univ _)

/-- `Branch₀` is a proper subset (`lem:branch-zero` (b)). -/
theorem schemeBranchZeroFull_ne_univ (g : X ⟶ Y) [IsFinite g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y] [CharZero (Y.presheaf.stalk (genericPoint Y))] :
    schemeBranchZeroFull g ≠ Set.univ :=
  fun h ↦ genericPoint_notMem_schemeBranchZeroFull g (h ▸ Set.mem_univ _)

/-- A lift of a finite `f` to a finite normalization is finite (`g ≫ ν = ν ≫ f`, `ν` separated). -/
theorem isFinite_of_isNormalizationLift [IsIntegral X] (f : X ⟶ X) [IsFinite f]
    [IsFinite (Palomar.normalizationMap X)]
    {g : Palomar.normalization X ⟶ Palomar.normalization X}
    (hg : Palomar.IsNormalizationLift f g) : IsFinite g := by
  have : IsFinite (g ≫ Palomar.normalizationMap X) := by
    rw [hg.1]
    infer_instance
  exact IsFinite.of_comp g (Palomar.normalizationMap X)

/-- `Branch₀^ν(f)` is closed when `X` is locally of finite type over a field and `f` is finite
dominant: it is `ν(Branch₀(f̃))` for the unique lift, `Branch₀(f̃)` is closed and `ν` is finite
(`lem:star-pcf-closed` for `* = 0^ν`, closedness input). -/
theorem isClosed_schemeBranchZeroNu [IsIntegral X] (k : Type u) [Field k]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (f : X ⟶ X) [IsFinite f] [IsDominant f] :
    IsClosed (schemeBranchZeroNu f) := by
  have : IsFinite (Palomar.normalizationMap X) := schemeGlobalNormalizationMap_isFinite X k s
  obtain ⟨g₀, hg₀, huniq⟩ := Palomar.existsUnique_isNormalizationLift f
  have heq : schemeBranchZeroNu f = Palomar.normalizationMap X '' schemeBranchZeroFull g₀ := by
    ext y
    simp only [schemeBranchZeroNu, Set.mem_iUnion]
    constructor
    · rintro ⟨g, hg, hy⟩
      rwa [huniq g hg] at hy
    · exact fun hy ↦ ⟨g₀, hg₀, hy⟩
  have : IsFinite g₀ := isFinite_of_isNormalizationLift f hg₀
  rw [heq]
  exact (Palomar.normalizationMap X).isClosedMap _ (isClosed_schemeBranchZeroFull g₀)

/-- A formally unramified stalk map of a morphism locally of finite type has ramification index
one (Mathlib `Ideal.ramificationIdx_eq_one`). -/
theorem ramificationIndexAt_eq_one_of_formallyUnramified (g : X ⟶ Y) [LocallyOfFiniteType g]
    (y : X) (h : (g.stalkMap y).hom.FormallyUnramified) :
    Palomar.ramificationIndexAt g y = 1 := by
  let := (g.stalkMap y).hom.toAlgebra
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (g y)) (X.presheaf.stalk y) := h
  have : Algebra.EssFiniteType (Y.presheaf.stalk (g y)) (X.presheaf.stalk y) :=
    LocallyOfFiniteType.stalkMap g y
  exact Ideal.ramificationIdx_eq_one _ _

/-- A point where the ramification index exceeds one lies in `Crit₀ = Supp Ω` (Stacks 02GF (6)). -/
theorem mem_schemeCriticalZeroFull_of_one_lt (g : X ⟶ Y) [LocallyOfFiniteType g] (y : X)
    (hy : 1 < Palomar.ramificationIndexAt g y) : y ∈ schemeCriticalZeroFull g := by
  rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff]
  intro h
  rw [ramificationIndexAt_eq_one_of_formallyUnramified g y h] at hy
  exact lt_irrefl _ hy

/-- **`prop:six-inclusions` (1), first inclusion, `Branch ⊆ Branch₀^ν`**: the normalized branch
points `ν(f̃(y))`, `y` a codimension-one point of `X̃` with `e_{f̃}(y) > 1`, lie in
`Branch₀^ν(f) = ν(Branch₀(f̃))`. -/
theorem normalizationMap_lift_mem_schemeBranchZeroNu [IsIntegral X] (f : X ⟶ X)
    {g : Palomar.normalization X ⟶ Palomar.normalization X} (hg : Palomar.IsNormalizationLift f g)
    [LocallyOfFiniteType g] (y : Palomar.normalization X)
    (hy : 1 < Palomar.ramificationIndexAt g y) :
    Palomar.normalizationMap X (g y) ∈ schemeBranchZeroNu f :=
  Set.mem_iUnion₂.2 ⟨g, hg, ⟨g y, ⟨y, mem_schemeCriticalZeroFull_of_one_lt g y hy, rfl⟩, rfl⟩⟩

/-- **`prop:six-inclusions` (1), first inclusion, as sets**: the normalized branch locus
`Branch(f) = ⋃ closure {ν(f̃ y)}` (`y` codimension one on `X̃` with `e_{f̃}(y) > 1`) is contained
in `Branch₀^ν(f)`, which is closed. -/
theorem closure_normalizationMap_lift_subset_schemeBranchZeroNu [IsIntegral X] (k : Type u)
    [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (f : X ⟶ X) [IsFinite f]
    [IsDominant f] {g : Palomar.normalization X ⟶ Palomar.normalization X}
    (hg : Palomar.IsNormalizationLift f g) [LocallyOfFiniteType g]
    (y : Palomar.normalization X) (hy : 1 < Palomar.ramificationIndexAt g y) :
    closure {Palomar.normalizationMap X (g y)} ⊆ schemeBranchZeroNu f :=
  (isClosed_schemeBranchZeroNu k s f).closure_subset_iff.mpr
    (Set.singleton_subset_iff.mpr (normalizationMap_lift_mem_schemeBranchZeroNu f hg y hy))

section Topology

variable {α : Type*} [TopologicalSpace α]

/-- If `B` is a finite union of closed irreducible sets `S`, every component of `B` is one of
them. -/
theorem componentsOf_subset_of_eq_sUnion {B : Set α} {S : Set (Set α)}
    (hSi : ∀ t ∈ S, IsIrreducible t) (hSc : ∀ t ∈ S, IsClosed t) (hSf : S.Finite)
    (hBS : B = ⋃₀ S) : componentsOf B ⊆ S := by
  intro D hD
  lift S to Finset (Set α) using hSf
  obtain ⟨t, htS, hDt⟩ := isIrreducible_iff_sUnion_isClosed.1 hD.1.2 S
    (fun z hz ↦ hSc z (Finset.mem_coe.2 hz)) (hBS ▸ hD.1.1)
  have htB : t ⊆ B := hBS ▸ Set.subset_sUnion_of_mem (Finset.mem_coe.2 htS)
  rwa [hDt.antisymm (hD.2 ⟨htB, hSi t (Finset.mem_coe.2 htS)⟩ hDt)]

/-- If `B` is a finite union of closed irreducible sets `S`, each member of `S` lies in a
component of `B`. -/
theorem exists_mem_componentsOf_of_eq_sUnion {B : Set α} {S : Set (Set α)}
    (hSi : ∀ t ∈ S, IsIrreducible t) (hSc : ∀ t ∈ S, IsClosed t) (hSf : S.Finite)
    (hBS : B = ⋃₀ S) {t : Set α} (ht : t ∈ S) : ∃ D ∈ componentsOf B, t ⊆ D := by
  obtain ⟨b, htb, hb⟩ := hSf.exists_le_maximal ht
  refine ⟨b, ⟨⟨hBS ▸ Set.subset_sUnion_of_mem hb.1, hSi b hb.1⟩, fun y hy hby ↦ ?_⟩, htb⟩
  have hSf' := hSf
  lift S to Finset (Set α) using hSf
  obtain ⟨z, hzS, hyz⟩ := isIrreducible_iff_sUnion_isClosed.1 hy.2 S
    (fun z hz ↦ hSc z (Finset.mem_coe.2 hz)) (hBS ▸ hy.1)
  exact hyz.trans (hb.2 (Finset.mem_coe.2 hzS) (hby.trans hyz))

/-- In a Noetherian space a closed set has finitely many components, all closed, and it is
their union. -/
theorem componentsOf_props [TopologicalSpace.NoetherianSpace α] {B : Set α}
    (hB : IsClosed B) :
    (componentsOf B).Finite ∧ (∀ D ∈ componentsOf B, IsClosed D) ∧ B = ⋃₀ componentsOf B := by
  obtain ⟨S, hSf, hSc, hSi, hBS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hB
  have hsub := componentsOf_subset_of_eq_sUnion hSi hSc hSf hBS
  refine ⟨hSf.subset hsub, fun D hD ↦ hSc D (hsub hD), ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    rw [hBS] at hx
    obtain ⟨t, htS, hxt⟩ := hx
    obtain ⟨D, hD, htD⟩ := exists_mem_componentsOf_of_eq_sUnion hSi hSc hSf hBS htS
    exact ⟨D, hD, htD hxt⟩
  · exact Set.sUnion_subset fun D hD ↦ hD.1.1

theorem isClosedMap_iterate {F : α → α} (hF : IsClosedMap F) (n : ℕ) : IsClosedMap F^[n] := by
  induction n with
  | zero => exact IsClosedMap.id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hF

/-- **`lem:star-pcf-closed`, ⇒ (set level).** In a Noetherian space, for a closed map `F` and a
closed set `B` satisfying the `*`-PCF condition, the postcritical set `⋃ₙ Fⁿ(B)` is closed: it is
the finite union, over the components `D`, of `Fⁿ(D)` for `n < N_D` and of the finitely many sets
`Fᵐ(E_D)`. -/
theorem isClosed_iUnion_iterate_image_of_starPCF [TopologicalSpace.NoetherianSpace α]
    {F : α → α} (hF : IsClosedMap F) {B : Set α} (hB : IsClosed B)
    (h : ∀ D ∈ componentsOf B, ∃ E ∈ componentsOf B,
      (Set.range fun m : ℕ ↦ F^[m] '' E).Finite ∧
        ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, F^[n] '' D ⊆ F^[m] '' E) :
    IsClosed (⋃ n : ℕ, F^[n] '' B) := by
  obtain ⟨hCf, hCc, hBC⟩ := componentsOf_props hB
  choose! E hE hEf N hN using h
  have heq : (⋃ n : ℕ, F^[n] '' B) = ⋃ D ∈ componentsOf B,
      ((⋃ n ∈ Finset.range (N D), F^[n] '' D) ∪ ⋃₀ Set.range fun m : ℕ ↦ F^[m] '' E D) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨n, x, hxB, rfl⟩ := Set.mem_iUnion.1 hy
      rw [hBC] at hxB
      obtain ⟨D, hD, hxD⟩ := hxB
      refine Set.mem_biUnion hD ?_
      by_cases hn : n < N D
      · exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hn)) ⟨x, hxD, rfl⟩)
      · obtain ⟨m, hm⟩ := hN D hD n (not_lt.1 hn)
        exact Or.inr ⟨_, ⟨m, rfl⟩, hm ⟨x, hxD, rfl⟩⟩
    · refine Set.iUnion₂_subset fun D hD ↦ Set.union_subset ?_ ?_
      · exact Set.iUnion₂_subset fun n _ ↦
          (Set.image_mono (hD.1.1)).trans (Set.subset_iUnion (fun n ↦ F^[n] '' B) n)
      · rintro y ⟨_, ⟨m, rfl⟩, hy⟩
        exact Set.mem_iUnion.2 ⟨m, Set.image_mono (hE D hD).1.1 hy⟩
  rw [heq]
  refine hCf.isClosed_biUnion fun D hD ↦ IsClosed.union ?_ ?_
  · exact (Finset.range (N D)).finite_toSet.isClosed_biUnion fun n _ ↦
      isClosedMap_iterate hF n _ (hCc D hD)
  · exact (hEf D hD).isClosed_sUnion fun T ⟨m, hm⟩ ↦
      hm ▸ isClosedMap_iterate hF m _ (hCc _ (hE D hD))

end Topology

/-- **`lem:star-pcf-closed`, ⇒.** If `f` is finite and `*`-PCF for a closed locus `B` on a
Noetherian scheme, then `PC_*(f)` is closed. -/
theorem isClosed_schemePostcriticalFull_of_isStarPCF [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ X) [IsFinite f]
    {B : Set X} (hB : IsClosed B) (h : IsStarPCF B f) :
    IsClosed (schemePostcriticalFull B f) :=
  isClosed_iUnion_iterate_image_of_starPCF f.isClosedMap hB h

end Pcf.PaperP
