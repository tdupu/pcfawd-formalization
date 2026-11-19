/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.NuInclusionGeneral
public import Pcf.PaperP.NuDivisorial

/-!
# Divisorial normalized branch locus for distinct source and target
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Pcf.PaperP

variable {X Y : Scheme.{u}}

/-- The normalized ramification-index branch locus for a finite dominant map. -/
def schemeBranchNuGeneral [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] : Set X :=
  ⋃ (y : Palomar.normalization Y)
    (_ : Order.coheight y = 1 ∧
      1 < Palomar.ramificationIndexAt (schemeGlobalNormalizationMorphism f) y),
    closure {Palomar.normalizationMap X (schemeGlobalNormalizationMorphism f y)}

theorem isClosed_schemeBranchZeroNuGeneral [IsIntegral X] [IsIntegral Y]
    (k : Type u) [Field k] (sX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sY] (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    IsClosed (schemeBranchZeroNuGeneral f) := by
  have : IsFinite (Palomar.normalizationMap X) :=
    schemeGlobalNormalizationMap_isFinite X k sX
  have : IsFinite (Palomar.normalizationMap Y) :=
    schemeGlobalNormalizationMap_isFinite Y k sY
  unfold schemeBranchZeroNuGeneral
  exact (Palomar.normalizationMap X).isClosedMap _
    (isClosed_schemeBranchZeroFull (schemeGlobalNormalizationMorphism f))

/-- The first inclusion in the full chain for different source and target. -/
theorem schemeBranchNuGeneral_subset_schemeBranchZeroNuGeneral
    [IsIntegral X] [IsIntegral Y] (k : Type u) [Field k]
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    schemeBranchNuGeneral f ⊆ schemeBranchZeroNuGeneral f := by
  have : IsFinite (Palomar.normalizationMap X) :=
    schemeGlobalNormalizationMap_isFinite X k sX
  have : IsFinite (Palomar.normalizationMap Y) :=
    schemeGlobalNormalizationMap_isFinite Y k sY
  have hclosed := isClosed_schemeBranchZeroNuGeneral k sX sY f
  refine Set.iUnion₂_subset fun y ⟨_, hy⟩ ↦ ?_
  apply hclosed.closure_subset_iff.mpr
  apply Set.singleton_subset_iff.mpr
  exact ⟨schemeGlobalNormalizationMorphism f y,
    ⟨y, mem_schemeCriticalZeroFull_of_one_lt _ y hy, rfl⟩, rfl⟩

/-- The codimension-one components of the normalized differential branch locus. -/
theorem sUnion_codimOneComponentsOf_schemeBranchZeroNuGeneral
    [IsIntegral X] [IsIntegral Y] (k : Type u) [Field k] [CharZero k]
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    ⋃₀ codimOneComponentsOf (schemeBranchZeroNuGeneral f) =
      schemeBranchNuGeneral f := by
  have : IsFinite (Palomar.normalizationMap X) :=
    schemeGlobalNormalizationMap_isFinite X k sX
  have : IsFinite (Palomar.normalizationMap Y) :=
    schemeGlobalNormalizationMap_isFinite Y k sY
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : IsLocallyNoetherian (Palomar.normalization X) :=
    LocallyOfFiniteType.isLocallyNoetherian (Palomar.normalizationMap X ≫ sX)
  let g := schemeGlobalNormalizationMorphism f
  have : IsFinite g := inferInstance
  have : IsDominant g := inferInstance
  let μ := Palomar.normalizationMap X
  have hclosed : IsClosed (schemeBranchZeroNuGeneral f) :=
    isClosed_schemeBranchZeroNuGeneral k sX sY f
  have hgen : genericPoint X ∉ schemeBranchZeroNuGeneral f := by
    unfold schemeBranchZeroNuGeneral
    rintro ⟨z, hz, hμz⟩
    obtain rfl := eq_genericPoint_of_map_eq_genericPoint_of_isFinite μ z hμz
    have : CharZero ((Palomar.normalization X).presheaf.stalk
        (genericPoint (Palomar.normalization X))) :=
      charZero_stalk_of_field k (μ ≫ sX) _
    exact genericPoint_notMem_schemeBranchZeroFull g hz
  rw [← divisorsIn_eq_codimOneComponentsOf hclosed hgen, sUnion_divisorsIn]
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun E hE ↦ ?_
    have hEB : E.1 ∈ schemeBranchZeroNuGeneral f := hE (subset_closure rfl)
    obtain ⟨_, ⟨x, hx, rfl⟩, hxE⟩ := hEB
    have hx1 : Order.coheight x = 1 :=
      coheight_eq_one_of_finite_preimage (g ≫ μ) x
        (by rw [Scheme.Hom.comp_apply, hxE]; exact E.2)
    have he : 1 < Palomar.ramificationIndexAt g x := by
      by_contra hle
      have hpos := schemeDivisorRamificationIdx_pos g ⟨x, hx1⟩
      have hle' : ¬ 1 < schemeDivisorRamificationIdx g ⟨x, hx1⟩ := hle
      have he1 : schemeDivisorRamificationIdx g ⟨x, hx1⟩ = 1 := by omega
      exact schemeCriticalZeroFull_subset_one g hx
        ((PaperCharZero.ramificationIdx_eq_one_iff_formallyEtale_charZero k
          (Palomar.normalizationMap X ≫ sX) g ⟨x, hx1⟩).mp he1)
    rw [← hxE]
    exact Set.subset_iUnion₂ (s := fun y (_ : Order.coheight y = 1 ∧
      1 < Palomar.ramificationIndexAt g y) ↦ closure {μ (g y)}) x ⟨hx1, he⟩
  · refine Set.iUnion₂_subset fun y ⟨hy1, he⟩ ↦ ?_
    have hE : Order.coheight (μ (g y)) = 1 := by
      rw [← Scheme.Hom.comp_apply]
      exact coheight_apply_eq_one_of_finite_of_locallyOfFiniteType k sX
        (g ≫ μ) ⟨y, hy1⟩
    refine Set.subset_iUnion₂_of_subset
      (⟨μ (g y), hE⟩ : SchemeDivisorPoint X) ?_ subset_rfl
    have hmem : μ (g y) ∈ schemeBranchZeroNuGeneral f :=
      ⟨g y, ⟨y, mem_schemeCriticalZeroFull_of_one_lt g y he, rfl⟩, rfl⟩
    exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem)

/-- All inclusions among the full and divisorial branch loci that hold for
arbitrary finite dominant maps in characteristic zero. -/
theorem six_branch_inclusions_general
    [IsIntegral X] [IsIntegral Y] (k : Type u) [Field k] [CharZero k]
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    schemeBranchNuGeneral f ⊆ schemeBranchZeroNuGeneral f ∧
    schemeBranchZeroNuGeneral f ⊆ schemeBranchZeroFull f ∧
    schemeBranchZeroFull f ⊆ schemeBranchOneFull f ∧
    schemeBranchNuGeneral f ⊆ ⋃₀ divisorsIn (schemeBranchZeroFull f) ∧
    (⋃₀ divisorsIn (schemeBranchZeroFull f)) ⊆
      (⋃₀ divisorsIn (schemeBranchOneFull f)) ∧
    (⋃₀ divisorsIn (schemeBranchOneFull f)) ⊆ schemeBranchOneFull f ∧
    (⋃₀ divisorsIn (schemeBranchZeroFull f)) ⊆ schemeBranchZeroFull f := by
  have : IsFinite (Palomar.normalizationMap X) :=
    schemeGlobalNormalizationMap_isFinite X k sX
  have : IsFinite (Palomar.normalizationMap Y) :=
    schemeGlobalNormalizationMap_isFinite Y k sY
  have hν : schemeBranchNuGeneral f ⊆ schemeBranchZeroNuGeneral f :=
    schemeBranchNuGeneral_subset_schemeBranchZeroNuGeneral k sX sY f
  have hν₀ : schemeBranchZeroNuGeneral f ⊆ schemeBranchZeroFull f :=
    schemeBranchZeroNuGeneral_subset_schemeBranchZeroFull f
  have h₀₁ := schemeBranchZeroFull_subset_one f
  refine ⟨hν, hν₀, h₀₁, ?_, ?_, ?_, ?_⟩
  · let g := schemeGlobalNormalizationMorphism f
    have : IsFinite g := inferInstance
    refine Set.iUnion₂_subset fun y ⟨hy1, he⟩ ↦ ?_
    let E : SchemeDivisorPoint X :=
      ⟨Palomar.normalizationMap X (g y),
        by
          rw [← Scheme.Hom.comp_apply]
          exact coheight_apply_eq_one_of_finite_of_locallyOfFiniteType k sX
            (g ≫ Palomar.normalizationMap X) ⟨y, hy1⟩⟩
    have hmem : E.1 ∈ schemeBranchZeroFull f :=
      hν₀ ⟨g y, ⟨y, mem_schemeCriticalZeroFull_of_one_lt g y he, rfl⟩, rfl⟩
    have hE : closure {E.1} ⊆ schemeBranchZeroFull f :=
      (isClosed_schemeBranchZeroFull f).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hmem)
    intro z hz
    exact ⟨closure {E.1}, ⟨E, rfl, hE⟩, hz⟩
  · rintro z ⟨D, ⟨E, hDE, hD⟩, hz⟩
    exact ⟨D, ⟨E, hDE, hD.trans h₀₁⟩, hz⟩
  · rintro z ⟨D, ⟨E, hDE, hD⟩, hz⟩
    exact hD (hDE ▸ hz)
  · rintro z ⟨D, ⟨E, hDE, hD⟩, hz⟩
    exact hD (hDE ▸ hz)

end Pcf.PaperP
