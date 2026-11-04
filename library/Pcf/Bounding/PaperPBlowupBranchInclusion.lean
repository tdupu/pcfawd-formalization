/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Bounding.AllCodimBlowupGlobalNormalizedBranch
public import Pcf.Bounding.PaperPBoundingBranchBridge
public import Pcf.Bounding.SchemeDeltaEtaleNoetherian
public import Pcf.Bounding.FieldExtensionNormalizationFieldEquiv

/-!
# Normalized blow-up: function field and branch inclusion

`paper-p.tex`, Proposition `prop:normalized-blowup-branch`.

* `paperP_normalized_blowup_functionField`: part (1), the function-field
  square `f'^* β^* = α^* f^*` with `α^*`, `β^*` bijective.
* `paperP_normalized_blowup_branch_subset`: part (2), in point form:
  every generic point of a normalized branch divisor of `f'` lies in `β⁻¹(B)`
  or is the generic point of the strict transform of a normalized branch
  divisor of `f`.
* `paperP_normalized_blowup_branch_subset_closure`: the same as an inclusion
  of closed sets of `Y'`.
-/

@[expose] public section

namespace Pcf.Bounding.AllCodimBlowup

open AlgebraicGeometry CategoryTheory TopologicalSpace Pcf

universe u
noncomputable section

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem schemeGenericFieldHom_bijective_of_genericStalk_isIso
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (φ : Y ⟶ X) [IsDominant φ] [IsIso (φ.stalkMap (genericPoint Y))] :
    Function.Bijective (schemeGenericFieldHom φ) := by
  have hgp := map_genericPoint_eq_of_isDominant φ
  have h := schemeGenericFieldHom_eq_stalkCongr φ
  have hb : Function.Bijective (φ.stalkMap (genericPoint Y)).hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hb2 : Function.Bijective ((φ.stalkMap (genericPoint Y)).hom.comp
      (X.presheaf.stalkCongr (Inseparable.of_eq hgp)).commRingCatIsoToRingEquiv.symm.toRingHom) :=
    hb.comp (RingEquiv.bijective _)
  simpa only [h] using hb2

section

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsFinite f]
  [IsDominant f] (I : Y.IdealSheafData) [hI : Fact (genericPoint Y ∉ I.support)]
  (k : Type u) [Field k] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]

/-- `prop:normalized-blowup-branch` (1): the lift `f'` has the function field
extension of `f`. With `α : X' ⟶ X`, `β : Y' ⟶ Y` the natural maps, the
pullbacks `α^*`, `β^*` on function fields are bijective and
`f'^* ∘ β^* = α^* ∘ f^*`.

Here `X'` is the normalized blow-up of `X` along the scheme-theoretic preimage `I.comap f`
of the centre `I` (the TeX's `f⁻¹(B)`), and `I` is any ideal sheaf whose support omits the
generic point of `Y`. -/
theorem paperP_normalized_blowup_functionField :
    Function.Bijective (schemeGenericFieldHom (globalNormalizedBlowupToBase (I.comap f))) ∧
    Function.Bijective (schemeGenericFieldHom (globalNormalizedBlowupToBase I)) ∧
    (schemeGenericFieldHom (globalNormalizedBlowupMap f I)).comp
        (schemeGenericFieldHom (globalNormalizedBlowupToBase I)) =
      (schemeGenericFieldHom (globalNormalizedBlowupToBase (I.comap f))).comp
        (schemeGenericFieldHom f) := by
  refine ⟨schemeGenericFieldHom_bijective_of_genericStalk_isIso _,
    schemeGenericFieldHom_bijective_of_genericStalk_isIso _, ?_⟩
  rw [← schemeGenericFieldHom_comp, ← schemeGenericFieldHom_comp]
  exact schemeGenericFieldHom_congr (globalNormalizedBlowupMap_comm f I)

variable [IsNormalScheme X] [IsNormalScheme Y]

/-- The normalized branch locus of a finite dominant morphism of normal
integral schemes (`paper-p.tex`, Definition `def:crit-branch`, where the
normalization is trivial): the images of the codimension-one points with
`δ > 1`, as generic points of divisors of the target.  Its agreement with
`weightedBranchPointSet` is `weightedBranchPointSet_eq_schemeDelta_image_of_normal`. -/
def normalBranchPoints {X Y : Scheme.{u}} (g : X ⟶ Y) : Set Y :=
  (fun d : SchemeDivisorPoint X => g d.1) '' {d | 1 < schemeDivisorDelta g d}

include k s in
/-- `prop:normalized-blowup-branch` (2), point form.  Let `e` be the generic
point of a divisor of `Y'` in the normalized branch locus of `f'`.  Then
either `e ∈ β⁻¹(B)` (`B = I.support`), or `β e` is the generic point of a
divisor in the normalized branch locus of `f`, so `e` is the generic point of
its strict transform (`β` is an isomorphism near `e`). -/
theorem paperP_normalized_blowup_branch_subset
    (e : globalNormalizedBlowup I)
    (he : e ∈ normalBranchPoints (globalNormalizedBlowupMap f I)) :
    globalNormalizedBlowupToBase I e ∈ I.support ∨
      (globalNormalizedBlowupToBase I e ∉ I.support ∧
        globalNormalizedBlowupToBase I e ∈ normalBranchPoints f) := by
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  haveI := globalNormalizedBlowupMap_isFinite f I k s
  haveI : LocallyOfFiniteType (globalNormalizedBlowupToBase I ≫ s) :=
    globalNormalizedBlowup_locallyOfFiniteType_over I k s
  haveI : IsLocallyNoetherian (globalNormalizedBlowup I) :=
    LocallyOfFiniteType.isLocallyNoetherian (globalNormalizedBlowupToBase I ≫ s)
  obtain ⟨w, hw, rfl⟩ := he
  change 1 < schemeDivisorDelta (globalNormalizedBlowupMap f I) w at hw
  by_cases hc : globalNormalizedBlowupToBase I (globalNormalizedBlowupMap f I w.1) ∈ I.support
  · exact Or.inl hc
  · right
    refine ⟨hc, ?_⟩
    have hne : ¬ ((globalNormalizedBlowupMap f I).stalkMap w.1).hom.FormallyEtale := by
      intro het
      have := (schemeDivisorDelta_eq_one_iff_formallyEtale
        (globalNormalizedBlowupMap f I) w).2 het
      omega
    obtain ⟨d, -, hd, hpt⟩ :=
      globalNormalizedBlowupMap_branch_offCentre I f w.1 w.2 hc hne
    rw [hpt]
    refine ⟨d, ?_, rfl⟩
    change 1 < schemeDivisorDelta f d
    by_contra hlt
    have hpos := schemeDivisorDelta_pos_of_isFinite f d
    have h1 : schemeDivisorDelta f d = 1 := by omega
    exact hd ((schemeDivisorDelta_eq_one_iff_formallyEtale f d).1 h1)

include k s in
/-- `prop:normalized-blowup-branch` (2), as an inclusion of closed subsets of
`Y'`: `branch(f') ⊆ β⁻¹(B) ∪ (strict transform of branch(f))`, where
`branch(·)` is the union of the closures of its divisor generic points and the
strict transform is the closure of `β⁻¹(branch(f) ∖ B)`. -/
theorem paperP_normalized_blowup_branch_subset_closure :
    (⋃ e ∈ normalBranchPoints (globalNormalizedBlowupMap f I), closure {e}) ⊆
      globalNormalizedBlowupToBase I ⁻¹' I.support ∪
        closure (globalNormalizedBlowupToBase I ⁻¹'
          ((⋃ y ∈ normalBranchPoints f, closure {y}) \ I.support)) := by
  intro z hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨e, he, hz⟩ := hz
  rcases paperP_normalized_blowup_branch_subset f I k s e he with h | ⟨h1, h2⟩
  · left
    have hcl : IsClosed (globalNormalizedBlowupToBase I ⁻¹' (I.support : Set Y)) :=
      (I.support.isClosed).preimage (globalNormalizedBlowupToBase I).continuous
    have hsub : ({e} : Set (globalNormalizedBlowup I)) ⊆
        globalNormalizedBlowupToBase I ⁻¹' (I.support : Set Y) :=
      Set.singleton_subset_iff.2 h
    exact closure_minimal hsub hcl hz
  · right
    refine closure_mono ?_ hz
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Set.mem_biUnion h2 (subset_closure rfl), h1⟩

end

#print axioms schemeGenericFieldHom_bijective_of_genericStalk_isIso
#print axioms paperP_normalized_blowup_functionField
#print axioms paperP_normalized_blowup_branch_subset
#print axioms paperP_normalized_blowup_branch_subset_closure

end
end Pcf.Bounding.AllCodimBlowup
