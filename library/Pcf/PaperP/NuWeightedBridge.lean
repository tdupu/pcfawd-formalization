/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.NuDivisorialGeneral
public import Pcf.Bounding.PaperPBlowupUniformBranch
public import Pcf.Bounding.PaperPTower.RestrictionMonodromy

/-!
# Comparison with the weighted branch locus

This connects the general-carrier six-locus proof to the weighted branch definition
corresponding to the manuscript's valuative definition.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Pcf.PaperP

variable {X Y : Scheme.{u}}

/-- The ramification-index and weighted generic branch point sets coincide in
characteristic zero. -/
theorem weightedBranchPointSet_eq_ramification_image
    [IsIntegral X] [IsIntegral Y] (k : Type u) [Field k] [CharZero k]
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsFinite (Palomar.normalizationMap X)]
    [IsFinite (Palomar.normalizationMap Y)]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    weightedBranchPointSet f =
      {z | ∃ y : Palomar.normalization Y,
        Order.coheight y = 1 ∧
        1 < Palomar.ramificationIndexAt (schemeGlobalNormalizationMorphism f) y ∧
        Palomar.normalizationMap X (schemeGlobalNormalizationMorphism f y) = z} := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsFinite (Palomar.normalizationMap X) :=
    schemeGlobalNormalizationMap_isFinite X k sX
  have : IsFinite (Palomar.normalizationMap Y) :=
    schemeGlobalNormalizationMap_isFinite Y k sY
  let g := schemeGlobalNormalizationMorphism f
  have : IsFinite g := inferInstance
  ext z
  constructor
  · rintro ⟨q, ⟨p, hpq, hp⟩, hqz⟩
    refine ⟨p.1, p.2, ?_, ?_⟩
    · change 1 < schemeDivisorRamificationIdx g p
      rw [← Bounding.schemeDivisorDelta_eq_ramificationIdx_of_charZero k
        (Palomar.normalizationMap X ≫ sX) g p]
      exact hp
    · rw [← hqz, ← hpq]
      rfl
  · rintro ⟨y, hy1, he, rfl⟩
    let p : SchemeDivisorPoint (Palomar.normalization Y) := ⟨y, hy1⟩
    refine ⟨p.mapFiniteDominantNormal g, ⟨p, rfl, ?_⟩, rfl⟩
    rw [Bounding.schemeDivisorDelta_eq_ramificationIdx_of_charZero k
      (Palomar.normalizationMap X ≫ sX) g p]
    exact he

/-- The normalized branch locus used in the general six-inclusion theorem is
exactly the manuscript's weighted branch locus. -/
theorem schemeBranchNuGeneral_eq_weightedBranchLocus
    [IsIntegral X] [IsIntegral Y] (k : Type u) [Field k] [CharZero k]
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsFinite (Palomar.normalizationMap X)]
    [IsFinite (Palomar.normalizationMap Y)]
    [NoetherianSpace Y]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    schemeBranchNuGeneral f = weightedBranchLocus f := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsFinite (Palomar.normalizationMap X) :=
    schemeGlobalNormalizationMap_isFinite X k sX
  have : IsFinite (Palomar.normalizationMap Y) :=
    schemeGlobalNormalizationMap_isFinite Y k sY
  have hsep : IsGenericallySeparableSchemeMap f :=
    PaperPTower.genericallySeparable_of_finite_charZero k sX f
  rw [weightedBranchLocus_eq_union_of_genericallySeparable f hsep,
    weightedBranchPointSet_eq_ramification_image k sX sY f]
  ext z
  simp only [schemeBranchNuGeneral, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hy1, he⟩, hz⟩
    exact ⟨_, ⟨y, hy1, he, rfl⟩, hz⟩
  · rintro ⟨_, ⟨y, hy1, he, rfl⟩, hz⟩
    exact ⟨y, ⟨hy1, he⟩, hz⟩

/-- Proposition six-inclusions, stated with the manuscript's weighted branch
locus and the six original-scheme loci. -/
theorem weightedBranchLocus_six_inclusions_general
    [IsIntegral X] [IsIntegral Y] (k : Type u) [Field k] [CharZero k]
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsFinite (Palomar.normalizationMap X)]
    [IsFinite (Palomar.normalizationMap Y)]
    [NoetherianSpace Y]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    weightedBranchLocus f ⊆ schemeBranchZeroNuGeneral f ∧
    schemeBranchZeroNuGeneral f ⊆ schemeBranchZeroFull f ∧
    schemeBranchZeroFull f ⊆ schemeBranchOneFull f ∧
    weightedBranchLocus f ⊆ ⋃₀ divisorsIn (schemeBranchZeroFull f) ∧
    (⋃₀ divisorsIn (schemeBranchZeroFull f)) ⊆
      (⋃₀ divisorsIn (schemeBranchOneFull f)) ∧
    (⋃₀ divisorsIn (schemeBranchOneFull f)) ⊆ schemeBranchOneFull f ∧
    (⋃₀ divisorsIn (schemeBranchZeroFull f)) ⊆ schemeBranchZeroFull f ∧
    ⋃₀ codimOneComponentsOf (schemeBranchZeroNuGeneral f) =
      weightedBranchLocus f := by
  rw [← schemeBranchNuGeneral_eq_weightedBranchLocus k sX sY f]
  rcases six_branch_inclusions_general k sX sY f with
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    sUnion_codimOneComponentsOf_schemeBranchZeroNuGeneral k sX sY f⟩

end Pcf.PaperP
