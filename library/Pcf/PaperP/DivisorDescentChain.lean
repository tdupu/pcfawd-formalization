/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Unnormalized.SchemeNormalUnnormalized
public import Pcf.Bounding.InvariantDivisorGeometry

/-!
# Explicit divisor descent chains

The unlabelled definition immediately before `cor:chains-unnormalized` in
`latex/paper-p.tex` specifies a finite chain of actual reduced integral
effective divisor restrictions. The older `IsSchemeUnnormalizedPCFAlongNormalDivisorChains`
quantifies recursively over choices; this module bundles those choices as
data, without a normality requirement on intermediate divisors.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Pcf.PaperP

set_option linter.style.haveILetI false

/-- An explicit chain of `n` divisor descent steps from a finite dominant
self-map `f` of a variety `X` over `k`. A step chooses `p > 0`, an invariant
integral effective divisor `B` for `f^p`, and continues on the actual reduced
point closure with the induced restricted return map. The zero-step
constructor is internal to the recursive representation; the manuscript's
chains have positive length. -/
inductive SchemeDivisorDescentChain (k : Type u) [Field k] :
    (n : ℕ) → (X : Scheme.{u}) →
    (s : X ⟶ Spec (.of k)) → (f : X ⟶ X) → Type (u + 2) where
  | nil (X : Scheme.{u}) (s : X ⟶ Spec (.of k)) (f : X ⟶ X) :
      SchemeDivisorDescentChain k 0 X s f
  | cons {n : ℕ} {X : Scheme.{u}} [IsIntegral X]
      [IsLocallyNoetherian X] [NoetherianSpace X]
      (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
      (f : X ⟶ X) [IsFinite f] [IsDominant f]
      (p : ℕ) (hp : 0 < p) (B : SchemeDivisorPoint X)
      (hB : (End.of f ^ p).asHom B.1 = B.1)
      (tail : SchemeDivisorDescentChain k n
        (pointClosureIdealSheaf B.1).subscheme
        ((pointClosureIdealSheaf B.1).subschemeι ≫ s)
        (pointClosureReturnMap (End.of f ^ p).asHom B.1 hB)) :
      SchemeDivisorDescentChain k (n + 1) X s f

namespace SchemeDivisorDescentChain


/-- The one-step chain associated to an invariant integral effective divisor.
This verifies that the bundled object contains the manuscript's elementary
restriction step, including its reduced scheme structure. -/
noncomputable def one (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (p : ℕ) (hp : 0 < p) (B : SchemeDivisorPoint X)
    (hB : (End.of f ^ p).asHom B.1 = B.1) :
    SchemeDivisorDescentChain k 1 X s f :=
  .cons s f p hp B hB (.nil _ _ _)

/-- On a normal ambient scheme, the chain step uses the same reduced
restriction map as the existing invariant-divisor descent theorem. -/
theorem stepMap_eq_invariantClosureMap
    {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (B : SchemeDivisorPoint X) (hB : f B.1 = B.1) :
    pointClosureReturnMap f B.1 hB = B.invariantClosureMap f hB := rfl

/-- All maps after the root, including the final possibly nonnormal divisor
return, satisfy both divisorial PCF conditions. -/
def AllStepsPCF (k : Type u) [Field k] :
    {n : ℕ} → {X : Scheme.{u}} → {s : X ⟶ Spec (.of k)} →
    {f : X ⟶ X} → SchemeDivisorDescentChain k n X s f → Prop
  | _, _, _, _, .nil _ _ _ => True
  | _, _, _, _, @SchemeDivisorDescentChain.cons _ _ _ _ _ _ _ s _ f _ _ p _ B hB tail =>
      let sB := (pointClosureIdealSheaf B.1).subschemeι ≫ s
      let g := pointClosureReturnMap (End.of f ^ p).asHom B.1 hB
      IsSchemeUnnormalizedPCF true k sB g ∧
        IsSchemeUnnormalizedPCF false k sB g ∧
        AllStepsPCF k tail

/-- Every intermediate divisor is normal; the final divisor may be
nonnormal, as in `cor:chains-unnormalized`. -/
def IntermediateNormal (k : Type u) [Field k] :
    {n : ℕ} → {X : Scheme.{u}} → {s : X ⟶ Spec (.of k)} →
    {f : X ⟶ X} → SchemeDivisorDescentChain k n X s f → Prop
  | _, _, _, _, .nil _ _ _ => True
  | _, _, _, _, @SchemeDivisorDescentChain.cons _ _ n _ _ _ _ s _ f _ _ _p _ B _hB tail =>
      (n = 0 ∨ IsNormalScheme (pointClosureIdealSheaf B.1).subscheme) ∧
        IntermediateNormal k tail

end SchemeDivisorDescentChain

/-- The explicit chain form of `cor:chains-unnormalized`. Starting from
normalized weighted PCF on a normal characteristic-zero variety, every
positive-length chain with normal intermediate divisors has both divisorial
PCF conditions at each restricted return. The final divisor need not be
normal. -/
theorem schemeDivisorDescentChain_allStepsPCF
    (k : Type u) [Field k] [CharZero k]
    (n : ℕ) {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hpcf : (letI : IsFinite (Palomar.normalizationMap X) :=
      schemeGlobalNormalizationMap_isFinite X k s
      (weightedPostcriticalPointSet f).Finite))
    (chain : SchemeDivisorDescentChain k n X s f)
    (hnormal : chain.IntermediateNormal k) :
    chain.AllStepsPCF k := by
  induction n generalizing X s f with
  | zero =>
      cases chain
      trivial
  | succ n ih =>
      cases chain with
      | cons s f p hp B hB tail =>
          let D := (pointClosureIdealSheaf B.1).subscheme
          let sD := (pointClosureIdealSheaf B.1).subschemeι ≫ s
          let g := pointClosureReturnMap (End.of f ^ p).asHom B.1 hB
          letI : IsFinite (Palomar.normalizationMap X) :=
            schemeGlobalNormalizationMap_isFinite X k s
          have hpcfF : (weightedPostcriticalPointSet (End.of f ^ p).asHom).Finite := by
            rw [weightedPostcriticalPointSet_pow_eq f p hp]
            exact hpcf
          have hchild : IsSchemeUnnormalizedPCF true k sD g ∧
              IsSchemeUnnormalizedPCF false k sD g :=
            paperP_normalInvariantDivisor_isSchemeUnnormalizedPCF
              k s (End.of f ^ p).asHom hpcfF B hB
          refine ⟨hchild.1, hchild.2, ?_⟩
          by_cases hn : n = 0
          · subst n
            cases tail
            trivial
          · letI : IsNormalScheme D := hnormal.1.resolve_left hn
            have hpcfD : (letI : IsFinite (Palomar.normalizationMap D) :=
                schemeGlobalNormalizationMap_isFinite D k sD
                (weightedPostcriticalPointSet g).Finite) :=
              weightedPostcriticalPointSet_finite_of_schemeUnnormalizedPCF_one
                k sD g hchild.1
            exact ih sD g hpcfD tail hnormal.2

end Pcf.PaperP
