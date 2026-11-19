/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.EllipticTorsionTower

/-!
# Every point of an elliptic curve over an algebraically closed field is a double

For `paper-p.tex`, Example `ex:periodic-curve-no-divisor`, the torsion count
`|E[m]| = m²` for `m = 2^r` was proved in `EllipticTorsionTower` assuming that
doubling is surjective on points. This module proves that surjectivity for
Mathlib's affine point group of a Weierstrass curve with `Δ ≠ 0` over an
algebraically closed field with `2 ≠ 0`, and removes the hypothesis.

Proof: for `Q = (x₀, y₀)` the quartic `Φ₂(X) - x₀ Ψ₂²(X)` has a root `x`. Since
`Φ₂` and `Ψ₂²` have no common root on the curve, `Ψ₂²(x) ≠ 0`; a square root
`s` of `Ψ₂²(x)` gives `y = (s - a₁x - a₃)/2` on the curve with `2P ≠ 0`, and the
duplication formula gives `x(2P) = x₀`. Then `2P = ±Q`.

The bridge from Mathlib's Weierstrass point group to the group-scheme points
used in `AbelianDivisorContainment` is not constructed here, so the hypothesis
`h2` of that theorem is not discharged.
-/

@[expose] public section

open Polynomial

namespace Pcf.PaperP.EllipticDivisible

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
  (W : WeierstrassCurve.Affine F)

/-- Some point `P` has `x(2P) = x₀` and `2P ≠ 0`. -/
theorem exists_double_X (h2 : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0) (x₀ : F) :
    ∃ x y, W.Nonsingular x y ∧ y ≠ W.negY x y ∧
      W.addX x x (W.slope x x y y) = x₀ := by
  set p : F[X] := X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈ -
    C x₀ * (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆) with hp
  have hdeg : p.natDegree = 4 := by rw [hp]; compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega)), hdeg]; decide)
  have hx' : x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x₀ * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
    have := hx; simp only [hp, IsRoot.def, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
      eval_add] at this
    linear_combination this
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) (n := 2) (by norm_num)
  set y := (s - W.a₁ * x - W.a₃) / 2 with hy
  have h2y : 2 * y + W.a₁ * x + W.a₃ = s := by rw [hy]; field_simp; ring
  have heq : W.Equation x y := by
    rw [equation_iff]
    have : (2 * y + W.a₁ * x + W.a₃) ^ 2 =
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by rw [h2y, hs]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at this
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    apply mul_left_cancel₀ h4
    linear_combination this
  have hns : W.Nonsingular x y := (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq
  have hden : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := by
    intro h0
    rcases den_duplication_ne_zero_or_num_duplication_ne_zero hns with h | h
    · exact h h0
    · exact h (by rw [hx', h0, mul_zero])
  have hne : y ≠ W.negY x y := (den_duplication_eq_zero_iff heq).not.mp hden
  refine ⟨x, y, hns, hne, ?_⟩
  rw [addX_self_of_Y_ne heq hne, hx', mul_div_cancel_right₀ _ hden]

/-- Every point of `W` is a double. -/
theorem exists_two_nsmul_eq (h2 : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0) (Q : W.Point) :
    ∃ P : W.Point, 2 • P = Q := by
  rcases Q with _ | ⟨x₀, y₀, h₀⟩
  · exact ⟨0, by rw [smul_zero]; rfl⟩
  obtain ⟨x, y, hns, hne, hX⟩ := exists_double_X W h2 hΔ x₀
  have hdbl : 2 • Point.some x y hns =
      Point.some _ _ (nonsingular_add hns hns fun hxy => hne hxy.right) := by
    rw [two_nsmul]; exact Point.add_self_of_Y_ne hne
  rcases (Point.X_eq_iff (h₁ := nonsingular_add hns hns fun hxy => hne hxy.right)
      (h₂ := h₀)).mp hX with h | h
  · exact ⟨_, hdbl.trans h⟩
  · exact ⟨-Point.some x y hns, by rw [smul_neg, hdbl, h, neg_neg]⟩

/-- `|E[2^r]| = (2^r)²` for a Weierstrass curve with `Δ ≠ 0` over an algebraically
closed field with `2 ≠ 0`, with no divisibility hypothesis. -/
theorem card_two_pow_torsion (h2 : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0) (r : ℕ) :
    Nat.card {P : W.Point // (2 ^ r) • P = 0} = (2 ^ r) ^ 2 :=
  EllipticTorsionTower.card_two_pow_torsion W h2 hΔ (exists_two_nsmul_eq W h2 hΔ) r

end Pcf.PaperP.EllipticDivisible
