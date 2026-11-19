/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Two-torsion of an elliptic curve

For `paper-p.tex`, Example `ex:periodic-curve-no-divisor`, the torsion count
`|X[m]| = m⁶` on `X = E × S` needs `|E[m]| = m²`. This module proves the
first case `m = 2`: a Weierstrass curve with nonzero discriminant over an
algebraically closed field of characteristic different from two has exactly
`4 = 2²` points `P` with `2 • P = 0` in Mathlib's affine point group.

The count for `m = 2^r` with `r > 1`, and the `m⁴` count on `S`, remain open.
The bridge from Mathlib's Weierstrass point group to the group-scheme points
used in `AbelianProductTorsion` is also not constructed here.
-/

@[expose] public section

open Polynomial

namespace Pcf.PaperP.EllipticTwoTorsion

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

/-- On a nonzero `2`-torsion point the `Y`-coordinate is determined by `X`. -/
theorem y_eq_of_add_self (h2 : (2 : F) ≠ 0) {x y : F} (h : W.Nonsingular x y)
    (hP : Point.some x y h + Point.some x y h = 0) :
    y = (-W.a₁ * x - W.a₃) / 2 := by
  have hy : y = W.negY x y := by
    by_contra hne
    rw [Point.add_self_of_Y_ne hne] at hP
    exact Point.some_ne_zero _ hP
  rw [negY] at hy
  field_simp
  linear_combination hy

omit [DecidableEq F] in
/-- Points with the same coordinates are equal. -/
theorem some_eq_of_y_eq {x y y' : F} {h : W.Nonsingular x y} {h' : W.Nonsingular x y'}
    (hy : y = y') : Point.some x y h = Point.some x y' h' := by
  subst hy; rfl

/-- The finite set of `X`-coordinates of nonzero `2`-torsion points. -/
noncomputable def rootSet : Finset F :=
  W.twoTorsionPolynomial.toPoly.roots.toFinset

theorem mem_rootSet_iff (h2 : (2 : F) ≠ 0) (x : F) :
    x ∈ (rootSet W) ↔ W.twoTorsionPolynomial.toPoly.IsRoot x := by
  have h4 : W.twoTorsionPolynomial.a ≠ 0 := by
    change (4 : F) ≠ 0
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  rw [rootSet, Multiset.mem_toFinset, mem_roots (Cubic.ne_zero_of_a_ne_zero h4)]

/-- Nonzero `2`-torsion points correspond to roots of the two-torsion
polynomial; together with `0` this is an equivalence onto `Option`. -/
noncomputable def twoTorsionEquiv (h2 : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0) :
    {P : W.Point // P + P = 0} ≃ Option (rootSet W) where
  toFun P := match P with
    | ⟨0, _⟩ => none
    | ⟨Point.some x y h, hP⟩ => some ⟨x, (mem_rootSet_iff W h2 x).mpr
        (Point.isRoot_twoTorsionPolynomial_of_add_self (W := W) h hP)⟩
  invFun o := match o with
    | none => ⟨0, add_zero 0⟩
    | some ⟨x, hx⟩ =>
      have e := (Point.isRoot_twoTorsionPolynomial_iff (W := W) ⟨h2⟩ hΔ x).mp
        ((mem_rootSet_iff W h2 x).mp hx)
      ⟨Point.some x e.choose e.choose_spec.choose, e.choose_spec.choose_spec⟩
  left_inv P := by
    rcases P with ⟨_ | ⟨x, y, h⟩, hP⟩
    · rfl
    · apply Subtype.ext
      dsimp only
      generalize_proofs h₁ h₂ h₃
      have hc := h₁.choose_spec.choose_spec
      exact some_eq_of_y_eq W (y_eq_of_add_self W h2 _ hc |>.trans
        (y_eq_of_add_self W h2 h hP).symm)
  right_inv o := by
    rcases o with _ | ⟨x, hx⟩
    · rfl
    · rfl

/-- Over an algebraically closed field the two-torsion polynomial has three
distinct roots. -/
theorem card_rootSet [IsAlgClosed F] (h2 : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0) :
    (rootSet W).card = 3 := by
  have h4 : W.twoTorsionPolynomial.a ≠ 0 := by
    change (4 : F) ≠ 0
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hd : W.twoTorsionPolynomial.discr ≠ 0 := by
    rw [WeierstrassCurve.twoTorsionPolynomial_discr]
    refine mul_ne_zero ?_ hΔ
    rw [show (16 : F) = 2 ^ 4 by norm_num]
    exact pow_ne_zero 4 h2
  have hs : (W.twoTorsionPolynomial.toPoly.map (RingHom.id F)).Splits :=
    IsAlgClosed.splits _
  have := Cubic.card_roots_of_discr_ne_zero h4 hs hd
  simpa [rootSet, Cubic.roots, Cubic.map_toPoly] using this

/-- `|E[2]| = 2²` for an elliptic curve over an algebraically closed field of
characteristic different from two. -/
theorem card_two_torsion [IsAlgClosed F] (h2 : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0) :
    Nat.card {P : W.Point // 2 • P = 0} = 2 ^ 2 := by
  have hset : {P : W.Point // 2 • P = 0} ≃ {P : W.Point // P + P = 0} :=
    Equiv.subtypeEquivRight fun P => by rw [two_nsmul]
  rw [Nat.card_congr (hset.trans (twoTorsionEquiv W h2 hΔ)), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_coe, card_rootSet W h2 hΔ]
  norm_num

end Pcf.PaperP.EllipticTwoTorsion
