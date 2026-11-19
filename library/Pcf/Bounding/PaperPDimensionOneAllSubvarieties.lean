/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Bounding.PaperPDimensionZeroKMorphism
public import Pcf.Bounding.AllSubvarietyIterationConverse

/-!
# PCF all the way down on curves

This proves the unlabelled assertion following `paper-p.tex`, Definition
`def:pcfawd`, for the paper's current recursion through **all** proper
integral closed subvarieties. In dimension zero, the recursion is automatic
for finite dominant morphisms over the base field. In dimension at most one,
each proper return has dimension zero, so PCF at the root suffices.
-/

@[expose] public section

namespace Pcf

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

noncomputable section

set_option linter.style.haveILetI false

/-- A finite dominant `k`-endomorphism of a zero-dimensional integral variety
is PCF all the way down under the paper's all-subvariety definition. -/
theorem isPCFAllSubvarieties_of_topologicalKrullDim_zero_of_comp_eq
    (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hX : topologicalKrullDim X ≤ (0 : WithBot ℕ∞)) (hfs : f ≫ s = s) :
    IsPCFAllSubvarieties k s f := by
  have hpcf : IsSeparableNormalizedPCF k s f :=
    isSeparableNormalizedPCF_of_topologicalKrullDim_zero k s f hX
      (isGenericallySeparable_of_topologicalKrullDim_zero_of_comp_eq k s f hX hfs)
  have hnone : IsEmpty (ProperIntegralSubvarietyPoint X) :=
    ⟨fun C => C.2 (eq_genericPoint_of_topologicalKrullDim_le_zero hX C.1)⟩
  exact (isPCFAllSubvarieties_iff k s f).2
    ⟨hpcf, fun C _ _ _ _ => (hnone.false C).elim⟩

/-- `paper-p.tex`, after `def:pcfawd`: in dimension at most one, the actual
all-subvariety recursive property is equivalent to separable normalized PCF
for a finite dominant `k`-endomorphism. -/
theorem isPCFAllSubvarieties_iff_of_topologicalKrullDim_le_one
    (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hX : topologicalKrullDim X ≤ (1 : WithBot ℕ∞)) (hfs : f ≫ s = s) :
    IsPCFAllSubvarieties k s f ↔ IsSeparableNormalizedPCF k s f := by
  rw [isPCFAllSubvarieties_iff]
  refine ⟨And.left, fun hpcf => ⟨hpcf, fun C r p _ hperiodic => ?_⟩⟩
  have hne : schemePointIterate f r C.1 ≠ genericPoint X :=
    properIntegralSubvarietyPoint_iterate f C r
  exact isPCFAllSubvarieties_of_topologicalKrullDim_zero_of_comp_eq k _ _
    (topologicalKrullDim_pointClosure_le_zero hX _ hne)
    (eventuallyPeriodicPointReturn_comp_eq s f hfs r p C.1 hperiodic)

#print axioms isPCFAllSubvarieties_of_topologicalKrullDim_zero_of_comp_eq
#print axioms isPCFAllSubvarieties_iff_of_topologicalKrullDim_le_one

end

end Pcf
