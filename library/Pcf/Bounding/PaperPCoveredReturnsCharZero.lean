/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Bounding.PaperPCoveredReturns
public import Pcf.Bounding.PaperPMonodromyDefinition
public import Pcf.Bounding.TheoremACharZero
public import Pcf.Bounding.AllSubvarietyFiniteCoverInductionCharZero

/-!
# Returns of covered maps in characteristic zero (`paper-p.tex`, `prop:covered-returns`, `p = 0`)

The case `p = 0` of the proposition.  The monodromy clause is
`IsPaperPMonodromyNotDivisibleBy 0`, true by convention
(`isPaperPMonodromyNotDivisibleBy_zero`); `IsPrimeToPMonodromyMap 0` is not used because it
degenerates.  The two geometric inputs are the proved theorems
`finiteSemiconjugacyPCFTransfer` and `allCodimNormalizedReturnPCFCharZero`.
-/

@[expose] public section

namespace Pcf

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

/-- Characteristic-zero form of `IsCoveredByPrimeToPPCF`: some iterate `f^c` is covered by a
finite surjective `π : Y ⟶ X`, `π h = f^c π`, with `h` a separable PCF self-map of a normal
variety whose monodromy is "not divisible by `0`" (automatic). -/
def IsCoveredByCharZeroPCF
    (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] : Prop :=
  ∃ (c : ℕ) (_ : 0 < c) (Y : Scheme.{u}) (_ : IsIntegral Y)
    (_ : IsLocallyNoetherian Y) (_ : NoetherianSpace Y) (_ : IsNormalScheme Y)
    (h : Y ⟶ Y) (_ : IsFinite h) (_ : IsDominant h)
    (π : Y ⟶ X) (_ : IsFinite π) (_ : IsDominant π),
    h ≫ π = π ≫ (End.of f ^ c).asHom ∧
      IsSeparableNormalizedPCF k (π ≫ s) h ∧ IsPaperPMonodromyNotDivisibleBy 0 h

/-- `paper-p.tex`, Proposition `prop:covered-returns` at `p = 0`, with the two geometric inputs
as hypotheses. -/
theorem paperP_covered_returns_charZero
    (k : Type u) [Field k] [CharZero k]
    (htransfer : FiniteSemiconjugacyPCFTransfer k)
    (hcodim : AllCodimNormalizedReturnPCFCharZero k)
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hcov : IsCoveredByCharZeroPCF k s f) :
    IsSeparableNormalizedPCF k s f ∧
      ∀ (C : ProperIntegralSubvarietyPoint X) (r q : ℕ) (_ : 1 ≤ q)
        (hper : schemePointIterate f (r + q) C.1 = schemePointIterate f r C.1),
        IsCoveredByCharZeroPCF k
          ((pointClosureIdealSheaf (schemePointIterate f r C.1)).subschemeι ≫ s)
          (eventuallyPeriodicPointReturn f r q C.1 hper) := by
  obtain ⟨c, hc, Y, _, _, _, _, g, _, _, π, _, _, hcomm, hpcf, _⟩ := hcov
  letI : IsFinite (End.of f ^ c).asHom := isFinite_end_pow f c
  letI : IsDominant (End.of f ^ c).asHom := isDominant_end_pow f c
  refine ⟨?_, ?_⟩
  · have h1 : IsSeparableNormalizedPCF k s (End.of f ^ c).asHom :=
      htransfer s (End.of f ^ c).asHom g π hcomm hpcf
    exact (isSeparableNormalizedPCF_pow_iff k s f c hc).1 h1
  · intro C r q hq hper
    let F : X ⟶ X := (End.of f ^ c).asHom
    let B := schemePointIterate f r C.1
    have hB : schemePointIterate F q B = B :=
      schemePointIterate_periodic_for_ambient_pow f r q c C.1 hper
    obtain ⟨y, hπy, c1, hc1, hy, hx', ρ, hρfin, hρdom, hcommρ⟩ :=
      exists_periodic_pointClosure_cover F g π hcomm B q hB
    let w := eventuallyPeriodicPointReturn f r q C.1 hper
    let A := (pointClosureIdealSheaf y).subscheme
    let sB : (pointClosureIdealSheaf B).subscheme ⟶ Spec (.of k) :=
      (pointClosureIdealSheaf B).subschemeι ≫ s
    let a : A ⟶ Spec (.of k) := ρ ≫ sB
    letI : IsFinite ρ := hρfin
    letI : IsDominant ρ := hρdom
    letI : LocallyOfFiniteType a := by infer_instance
    let ν := Palomar.normalizationMap A
    letI : IsFinite ν := schemeGlobalNormalizationMap_isFinite A k a
    let qY := pointClosureReturnMap (End.of g ^ (q * c1)).asHom y hy
    let H := schemeGlobalNormalizationLift qY
    let πB : Palomar.normalization A ⟶ (pointClosureIdealSheaf B).subscheme := ν ≫ ρ
    have hnorm : H ≫ ν = ν ≫ qY := schemeGlobalNormalizationLift_comp qY
    have hexp : (End.of F ^ (q * c1)).asHom = (End.of f ^ (q * (c * c1))).asHom := by
      change ((End.of f ^ c) ^ (q * c1)).asHom = _
      rw [← pow_mul]; congr 2; ring
    have hw : (End.of w ^ (c * c1)).asHom =
        pointClosureReturnMap (End.of F ^ (q * c1)).asHom B hx' := by
      rw [eventuallyPeriodicPointReturn_pow]
      unfold eventuallyPeriodicPointReturn
      exact (pointClosureReturnMap_congr hexp.symm B _ _)
    have hcommρ' : qY ≫ ρ = ρ ≫ (End.of w ^ (c * c1)).asHom := by
      rw [hw]; exact hcommρ
    have hcommB : H ≫ πB = πB ≫ (End.of w ^ (c * c1)).asHom := by
      calc
        H ≫ πB = (H ≫ ν) ≫ ρ := by simp only [πB, Category.assoc]
        _ = (ν ≫ qY) ≫ ρ := by rw [hnorm]
        _ = ν ≫ (qY ≫ ρ) := by rw [Category.assoc]
        _ = ν ≫ (ρ ≫ (End.of w ^ (c * c1)).asHom) := by rw [hcommρ']
        _ = πB ≫ (End.of w ^ (c * c1)).asHom := by simp only [πB, Category.assoc]
    have hpcfB : IsSeparableNormalizedPCF k (πB ≫ sB) H := by
      have h := hcodim (π ≫ s) g hpcf y (q * c1)
        (Nat.mul_pos hq hc1) hy a
      simpa only [πB, a, H, ν, Category.assoc] using h
    exact ⟨c * c1, Nat.mul_pos hc hc1, Palomar.normalization A, inferInstance,
      inferInstance, inferInstance, inferInstance, H, inferInstance, inferInstance,
      πB, inferInstance, inferInstance, hcommB, hpcfB, isPaperPMonodromyNotDivisibleBy_zero H⟩


/-- **Returns of covered maps, characteristic zero** (`paper-p.tex`, Proposition
`prop:covered-returns`, `p = 0`), unconditional. -/
theorem paperP_covered_returns_charZero_unconditional
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hcov : IsCoveredByCharZeroPCF k s f) :
    IsSeparableNormalizedPCF k s f ∧
      ∀ (C : ProperIntegralSubvarietyPoint X) (r q : ℕ) (_ : 1 ≤ q)
        (hper : schemePointIterate f (r + q) C.1 = schemePointIterate f r C.1),
        IsCoveredByCharZeroPCF k
          ((pointClosureIdealSheaf (schemePointIterate f r C.1)).subschemeι ≫ s)
          (eventuallyPeriodicPointReturn f r q C.1 hper) :=
  paperP_covered_returns_charZero k (finiteSemiconjugacyPCFTransfer k)
    (allCodimNormalizedReturnPCFCharZero k) s f hcov

#print axioms paperP_covered_returns_charZero
#print axioms paperP_covered_returns_charZero_unconditional

end Pcf
