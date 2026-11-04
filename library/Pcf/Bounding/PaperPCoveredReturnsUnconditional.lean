/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Bounding.PaperPCoveredReturns
public import Pcf.Bounding.TheoremACharP

/-!
# Returns of covered maps, unconditionally (`paper-p.tex`, Proposition `prop:covered-returns`)

`Pcf.paperP_covered_returns` takes the finite-semiconjugacy PCF transfer
(`lem:pcf-transfer-charp`) and the all-codimension normalized-return PCF statement
(`thm:allcodim-normal`) as hypotheses. Both are proved theorems of this library; this file
discharges them.
-/

@[expose] public section

universe u

namespace Pcf

open AlgebraicGeometry CategoryTheory TopologicalSpace

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

/-- **Returns of covered maps.** Let `k` be a field of characteristic `p > 0`, `X` a variety over
`k`, and `f` a finite surjective self-map of `X` such that some iterate of `f` is covered by a
separable PCF self-map `h` of a normal variety with monodromy not divisible by `p`. Then `f` is
separable and PCF, and some iterate of every return `f^q|_{f^r(C)}` is again covered by such a map.

`paper-p.tex` correspondence: Proposition 9.2 (`prop:covered-returns`). -/
theorem paperP_covered_returns_unconditional
    (p : ℕ) (hp : p.Prime) (k : Type u) [Field k] [CharP k p]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hcov : IsCoveredByPrimeToPPCF p k s f) :
    IsSeparableNormalizedPCF k s f ∧
      ∀ (C : ProperIntegralSubvarietyPoint X) (r q : ℕ) (_ : 1 ≤ q)
        (hper : schemePointIterate f (r + q) C.1 = schemePointIterate f r C.1),
        IsCoveredByPrimeToPPCF p k
          ((pointClosureIdealSheaf (schemePointIterate f r C.1)).subschemeι ≫ s)
          (eventuallyPeriodicPointReturn f r q C.1 hper) :=
  paperP_covered_returns p hp k (finiteSemiconjugacyPCFTransfer k)
    (allCodimNormalizedReturnPCF_of_affineCore p hp k
      (allCodimAffineCore_of_good p k (allCodimBadFinite p hp k)
        (allCodimEtaleOfGood p hp k)))
    s f hcov

#print axioms paperP_covered_returns_unconditional

end Pcf
