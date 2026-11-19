/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.FullDivisorial
public import Pcf.Bounding.PaperPBoundingBranchRestrict
public import Pcf.Bounding.FiniteTypeGenericRegularity
public import Pcf.Bounding.SchemeWeightedCriticalFinite

/-!
# Purity over the regular locus of a singular target

`latex/paper-p.tex`, the unlabelled paragraph after `thm:purity`: a codimension-at-least-two
component of the critical locus of a finite separable map from a normal variety maps into the
singular locus of the target. We first transport the critical locus through an actual open
restriction of the map.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Pcf.PaperP

variable {X Y : Scheme.{u}}

set_option linter.style.haveILetI false

/-- The support of relative differentials restricts to an open target subset. -/
theorem mem_schemeCriticalZeroFull_morphismRestrict_iff (g : X ⟶ Y)
    (U : Y.Opens) (x : g ⁻¹ᵁ U) :
    x ∈ schemeCriticalZeroFull (g ∣_ U) ↔ x.1 ∈ schemeCriticalZeroFull g := by
  calc
    x ∈ schemeCriticalZeroFull (g ∣_ U) ↔
        SchemeStalkNotFormallyUnramifiedAt (g ∣_ U) x :=
      mem_schemeDifferentialSupport_iff (g ∣_ U) x
    _ ↔ SchemeStalkNotFormallyUnramifiedAt g x.1 := by
      unfold SchemeStalkNotFormallyUnramifiedAt
      exact not_congr (RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
        (morphismRestrictStalkMap g U x))
    _ ↔ x.1 ∈ schemeCriticalZeroFull g :=
      (mem_schemeDifferentialSupport_iff g x.1).symm

/-- If the image of a critical point lies in an open set of regular target points, a critical
codimension-one generization still exists in the original source scheme. This is the
pointwise purity assertion needed for the singular-target paragraph after `thm:purity`. -/
theorem exists_coheight_one_critical_generization_over_regular_open
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (hgeneric : (g.stalkMap (genericPoint X)).hom.FormallyEtale)
    (U : Y.Opens)
    (hreg : ∀ y : Y, y ∈ U → IsRegularLocalRing (Y.presheaf.stalk y))
    {x : X} (hx : x ∈ schemeCriticalZeroFull g) (hxU : g x ∈ U) :
    ∃ x' : X, Order.coheight x' = 1 ∧ x' ⤳ x ∧
      x' ∈ schemeCriticalZeroFull g := by
  let xU : g ⁻¹ᵁ U := ⟨x, hxU⟩
  letI : Nonempty (U : Scheme.{u}) := ⟨⟨g x, hxU⟩⟩
  letI : Nonempty (g ⁻¹ᵁ U : Scheme.{u}) := ⟨xU⟩
  letI : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  letI : IsIntegral (g ⁻¹ᵁ U : Scheme.{u}) :=
    isIntegral_of_isOpenImmersion (g ⁻¹ᵁ U).ι
  letI : IsLocallyNoetherian (U : Scheme.{u}) :=
    isLocallyNoetherian_of_isOpenImmersion U.ι
  letI : IsNormalScheme (g ⁻¹ᵁ U : Scheme.{u}) :=
    isNormalScheme_opens (g ⁻¹ᵁ U)
  haveI : Surjective g := ⟨g.surjective⟩
  letI : Surjective (g ∣_ U) := surjective_morphismRestrict g U
  have hregU : ∀ y : U, IsRegularLocalRing (U.toScheme.presheaf.stalk y) := by
    intro y
    letI : IsRegularLocalRing (Y.presheaf.stalk y.1) := hreg y.1 y.2
    exact IsRegularLocalRing.of_ringEquiv
      (U.stalkIso y).commRingCatIsoToRingEquiv.symm
  have hx' : xU ∈ schemeCriticalZeroFull (g ∣_ U) :=
    (mem_schemeCriticalZeroFull_morphismRestrict_iff g U xU).2 hx
  have hgenericU : ((g ∣_ U).stalkMap (genericPoint (g ⁻¹ᵁ U))).hom.FormallyEtale := by
    have heq : (g ⁻¹ᵁ U).ι (genericPoint (g ⁻¹ᵁ U)) = genericPoint X :=
      genericPoint_eq_of_isOpenImmersion (g ⁻¹ᵁ U).ι
    have h : (g.stalkMap ((g ⁻¹ᵁ U).ι (genericPoint (g ⁻¹ᵁ U)))).hom.FormallyEtale :=
      heq ▸ hgeneric
    exact (formallyEtale_respectsIso.arrow_mk_iso_iff
      (morphismRestrictStalkMap g U (genericPoint (g ⁻¹ᵁ U)))).2 h
  obtain ⟨x', hc, hs, hcrit⟩ :=
    exists_coheight_eq_one_specializes_mem_schemeCriticalZeroFull_of_genericEtale
      (g ∣_ U) hregU hgenericU hx'
  refine ⟨x'.1, ?_, hs.map (g ⁻¹ᵁ U).ι.continuous, ?_⟩
  · exact (coheight_eq_of_isOpenImmersion (f := (g ⁻¹ᵁ U).ι) (x := x')).trans hc
  · exact (mem_schemeCriticalZeroFull_morphismRestrict_iff g U x').1 hcrit

/-- At a critical point over the regular locus, critical codimension-one points specialize to
it. Equivalently, a critical point with no such generization maps into the singular locus. -/
theorem mem_stalkSingularLocus_of_no_critical_divisor_generization
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (k : Type u) [Field k] (s : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s]
    (hgeneric : (g.stalkMap (genericPoint X)).hom.FormallyEtale)
    {x : X} (hx : x ∈ schemeCriticalZeroFull g)
    (hno : ∀ x' : X, Order.coheight x' = 1 → x' ⤳ x →
      x' ∉ schemeCriticalZeroFull g) :
    g x ∈ stalkSingularLocus Y := by
  have hclosed : IsClosed (stalkSingularLocus Y) :=
    isClosed_stalkSingularLocus_of_locallyOfFiniteType k s
  let U : Y.Opens := ⟨(stalkSingularLocus Y)ᶜ, hclosed.isOpen_compl⟩
  by_contra hn
  have hxU : g x ∈ U := by simpa [U] using hn
  have hreg : ∀ y : Y, y ∈ U → IsRegularLocalRing (Y.presheaf.stalk y) := by
    intro y hy
    apply isRegularLocalRing_stalk_of_notMem_stalkSingularLocus
    simpa [U] using hy
  obtain ⟨x', hc, hs, hcrit⟩ :=
    exists_coheight_one_critical_generization_over_regular_open
      g hgeneric U hreg hx hxU
  exact hno x' hc hs hcrit

/-- **Purity paragraph after `thm:purity`.** For a finite dominant map of integral varieties
over a field, with normal source and generically étale map, the image of an irreducible component
of `Supp Ω` whose generic point is not codimension one lies in the singular locus of the
target. The manuscript states this for components of codimension at least two; the generic
point case is also excluded by generic étaleness. -/
theorem image_critical_component_subset_singular_of_not_coheight_one
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (k : Type u) [Field k] (s : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s]
    (hgeneric : (g.stalkMap (genericPoint X)).hom.FormallyEtale)
    {D : Set X} (hD : D ∈ componentsOf (schemeCriticalZeroFull g))
    (hcodim : Order.coheight hD.1.2.genericPoint ≠ 1) :
    g '' D ⊆ stalkSingularLocus Y := by
  let B := schemeCriticalZeroFull g
  have hBclosed : IsClosed B := isClosed_schemeCriticalZeroFull g
  have hDclosed : IsClosed D := by
    apply isClosed_of_closure_subset
    exact hD.2 ⟨closure_minimal hD.1.1 hBclosed, hD.1.2.closure⟩ subset_closure
  let η : X := hD.1.2.genericPoint
  change Order.coheight η ≠ 1 at hcodim
  have hDeta : D = closure ({η} : Set X) :=
    (hD.1.2.closure_genericPoint hDclosed).symm
  have hηD : η ∈ D := by
    rw [hDeta]
    exact subset_closure (by simp)
  have hηcrit : η ∈ schemeCriticalZeroFull g := hD.1.1 hηD
  have hno : ∀ x' : X, Order.coheight x' = 1 → x' ⤳ η →
      x' ∉ schemeCriticalZeroFull g := by
    intro x' hc hs hx'crit
    have hclcrit : closure ({x'} : Set X) ⊆ B :=
      closure_minimal (Set.singleton_subset_iff.mpr hx'crit) hBclosed
    have hDsub : D ⊆ closure ({x'} : Set X) := by
      rw [hDeta]
      exact closure_minimal (Set.singleton_subset_iff.mpr
        (specializes_iff_mem_closure.mp hs)) isClosed_closure
    have hsubD : closure ({x'} : Set X) ⊆ D :=
      hD.2 ⟨hclcrit, isIrreducible_singleton.closure⟩ hDsub
    have hx'D : x' ∈ D := hsubD (subset_closure (by simp))
    have hback : η ⤳ x' := specializes_iff_mem_closure.mpr (hDeta ▸ hx'D)
    have heq : x' = η := (Specializes.antisymm hs hback).eq
    exact hcodim (heq ▸ hc)
  have hηsing : g η ∈ stalkSingularLocus Y :=
    mem_stalkSingularLocus_of_no_critical_divisor_generization g k s hgeneric hηcrit hno
  have hsingclosed : IsClosed (stalkSingularLocus Y) :=
    isClosed_stalkSingularLocus_of_locallyOfFiniteType k s
  rintro y ⟨x, hxD, rfl⟩
  have hηx : η ⤳ x := specializes_iff_mem_closure.mpr (hDeta ▸ hxD)
  exact (hηx.map g.continuous).mem_closed hsingclosed hηsing

/-- Exact codimension-at-least-two form of the singular-target purity assertion in
`latex/paper-p.tex`, paragraph following `thm:purity`. -/
theorem image_codim_ge_two_critical_component_subset_singular
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (k : Type u) [Field k] (s : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s]
    (hsep : IsGenericallySeparableSchemeMap g)
    {D : Set X} (hD : D ∈ componentsOf (schemeCriticalZeroFull g))
    (hcodim : 2 ≤ Order.coheight hD.1.2.genericPoint) :
    g '' D ⊆ stalkSingularLocus Y :=
  image_critical_component_subset_singular_of_not_coheight_one g k s
    (formallyEtale_genericPoint_of_isGenericallySeparableSchemeMap g hsep) hD
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hcodim))

/-- Over a regular target, every irreducible component of `Supp Ω` is an integral effective
divisor, as asserted in the purity paragraph after `thm:purity`. The divisor is represented by
its codimension-one generic point and its closure. -/
theorem critical_component_eq_integral_effective_divisor_of_regular_target
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (k : Type u) [Field k] (s : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s]
    (hsep : IsGenericallySeparableSchemeMap g)
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    {D : Set X} (hD : D ∈ componentsOf (schemeCriticalZeroFull g)) :
    ∃ P : SchemeDivisorPoint X, D = closure {P.1} := by
  have hDclosed : IsClosed D := by
    apply isClosed_of_closure_subset
    exact hD.2 ⟨closure_minimal hD.1.1 (isClosed_schemeCriticalZeroFull g),
      hD.1.2.closure⟩ subset_closure
  let η : X := hD.1.2.genericPoint
  have hDeta : D = closure ({η} : Set X) :=
    (hD.1.2.closure_genericPoint hDclosed).symm
  have hηD : η ∈ D := by
    rw [hDeta]
    exact subset_closure (by simp)
  have hc : Order.coheight η = 1 := by
    by_contra hn
    have hsing := image_critical_component_subset_singular_of_not_coheight_one
      g k s (formallyEtale_genericPoint_of_isGenericallySeparableSchemeMap g hsep) hD hn
    have hηsing : g η ∈ stalkSingularLocus Y := hsing ⟨η, hηD, rfl⟩
    exact hηsing (hreg (g η))
  exact ⟨⟨η, hc⟩, hDeta⟩

end Pcf.PaperP
