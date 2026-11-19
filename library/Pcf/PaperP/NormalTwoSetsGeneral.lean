/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.NormalTwoSets
public import Pcf.PaperP.NuWeightedBridge
public import Pcf.Bounding.AllSubvarietyCharZeroSeparable

/-!
# `prop:normal-two-sets` for maps between two normal varieties

`NormalTwoSets` proves the second display of Proposition `prop:normal-two-sets`
in `paper-p.tex` for `Branch₀ = Branch₁`, and `Branch₀^ν = Branch₀` only for
self-maps. This module proves both displays for a finite surjective map
`f : Y ⟶ X` between two normal integral schemes of finite type over a field
of characteristic zero, with `Branch₀^ν` the general
`schemeBranchZeroNuGeneral f = ν_X(Branch₀(f̃))`:

* `schemeBranchZeroNuGeneral_eq_schemeBranchZeroFull`: `Branch₀^ν(f) = Branch₀(f)`;
* `normal_two_sets`: `Branch(f) = Branch₀^div(f) = Branch₁^div(f)` and
  `Branch₀^ν(f) = Branch₀(f) = Branch₁(f)`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Pcf.PaperP

variable {X Y : Scheme.{u}}

/-- Transport of `Crit₀` along isomorphisms of source and target: if
`G ≫ νX = νY ≫ f` with `νX`, `νY` isomorphisms, then
`y ∈ Crit₀(G) ↔ νY y ∈ Crit₀(f)`. -/
theorem mem_schemeCriticalZeroFull_iff_of_comp_eq₂ {X' Y' : Scheme.{u}}
    (νX : X' ⟶ X) [IsIso νX] (νY : Y' ⟶ Y) [IsIso νY]
    (f : Y ⟶ X) (G : Y' ⟶ X') (hfG : G ≫ νX = νY ≫ f) (y : Y') :
    y ∈ schemeCriticalZeroFull G ↔ νY y ∈ schemeCriticalZeroFull f := by
  rw [schemeCriticalZeroFull, schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff,
    mem_schemeDifferentialSupport_iff, SchemeStalkNotFormallyUnramifiedAt,
    SchemeStalkNotFormallyUnramifiedAt, not_iff_not]
  have : IsIso (νY.stalkMap y) := (isIso_iff_isIso_stalkMap νY).mp inferInstance |>.2 y
  have : IsIso (νX.stalkMap (G y)) :=
    (isIso_iff_isIso_stalkMap νX).mp inferInstance |>.2 (G y)
  calc
    (G.stalkMap y).hom.FormallyUnramified ↔ ((G ≫ νX).stalkMap y).hom.FormallyUnramified := by
      rw [Scheme.Hom.stalkMap_comp]
      exact (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso _ _).symm
    _ ↔ ((νY ≫ f).stalkMap y).hom.FormallyUnramified := by rw [hfG]
    _ ↔ (f.stalkMap (νY y)).hom.FormallyUnramified := by
      rw [Scheme.Hom.stalkMap_comp]
      exact RingHom.FormallyUnramified.respectsIso.cancel_right_isIso _ _

/-- **`prop:normal-two-sets`, `Branch₀^ν = Branch₀`**, for a finite dominant map between two
normal integral schemes: both normalizations are isomorphisms. -/
theorem schemeBranchZeroNuGeneral_eq_schemeBranchZeroFull [IsIntegral X] [IsIntegral Y]
    [IsNormalScheme X] [IsNormalScheme Y] (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    schemeBranchZeroNuGeneral f = schemeBranchZeroFull f := by
  have : IsIso (Palomar.normalizationMap X) := normalScheme_normalizationMap_isIso X
  have : IsIso (Palomar.normalizationMap Y) := normalScheme_normalizationMap_isIso Y
  let G := schemeGlobalNormalizationMorphism f
  have hG : G ≫ Palomar.normalizationMap X = Palomar.normalizationMap Y ≫ f :=
    schemeGlobalNormalizationMorphism_comp f
  have hpt (z : Palomar.normalization Y) :
      Palomar.normalizationMap X (G z) = f (Palomar.normalizationMap Y z) := by
    rw [← Scheme.Hom.comp_apply, hG, Scheme.Hom.comp_apply]
  ext x
  simp only [schemeBranchZeroNuGeneral, schemeBranchZeroFull]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, (mem_schemeCriticalZeroFull_iff_of_comp_eq₂ _ _ f G hG z).mp hz, (hpt z).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := (Palomar.normalizationMap Y).surjective y
    exact ⟨_, ⟨z, (mem_schemeCriticalZeroFull_iff_of_comp_eq₂ _ _ f G hG z).mpr hy, rfl⟩,
      hpt z⟩

/-- **`prop:normal-two-sets`.** Let `f : Y ⟶ X` be a finite surjective morphism of normal
integral schemes of finite type over a field of characteristic zero. Then
`Branch(f) = Branch₀^div(f) = Branch₁^div(f)` and `Branch₀^ν(f) = Branch₀(f) = Branch₁(f)`. -/
theorem normal_two_sets [IsIntegral X] [IsIntegral Y] [IsNormalScheme X] [IsNormalScheme Y]
    (k : Type u) [Field k] [CharZero k]
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsFinite (Palomar.normalizationMap X)] [IsFinite (Palomar.normalizationMap Y)]
    [NoetherianSpace Y]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f] :
    (weightedBranchLocus f = ⋃₀ divisorsIn (schemeBranchZeroFull f) ∧
      ⋃₀ divisorsIn (schemeBranchZeroFull f) = ⋃₀ divisorsIn (schemeBranchOneFull f)) ∧
    (schemeBranchZeroNuGeneral f = schemeBranchZeroFull f ∧
      schemeBranchZeroFull f = schemeBranchOneFull f) := by
  have : CharZero (X.presheaf.stalk (genericPoint X)) := charZero_stalk_of_field k sX _
  have hnu := schemeBranchZeroNuGeneral_eq_schemeBranchZeroFull f
  have h01 : schemeBranchOneFull f = schemeBranchZeroFull f :=
    schemeBranchOneFull_eq_schemeBranchZeroFull f
  have hW := (weightedBranchLocus_six_inclusions_general k sX sY f).2.2.2.2.2.2.2
  refine ⟨⟨?_, by rw [h01]⟩, hnu, h01.symm⟩
  rw [← hW, hnu, sUnion_divisorsIn_schemeBranchZeroFull]

end Pcf.PaperP
