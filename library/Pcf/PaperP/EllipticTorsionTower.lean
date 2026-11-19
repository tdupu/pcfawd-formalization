/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.EllipticTwoTorsion
public import Pcf.PaperP.DivisibleTorsionTower

/-!
# `2^r`-torsion of an elliptic curve

For `paper-p.tex`, Example `ex:periodic-curve-no-divisor`, the count
`|E[m]| = m²` for `m = 2^r`. Combining `EllipticTwoTorsion.card_two_torsion`
with `DivisibleTorsionTower.card_pow_of_card_two_eq_four` gives this count
for Mathlib's Weierstrass point group, provided doubling is surjective on
points. That surjectivity (divisibility of `E(k)` over an algebraically
closed field) is an explicit hypothesis here.
-/

@[expose] public section

namespace Pcf.PaperP.EllipticTorsionTower

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
  (W : WeierstrassCurve.Affine F)

/-- `|E[2^r]| = (2^r)²` for a Weierstrass curve with `Δ ≠ 0` over an
algebraically closed field with `2 ≠ 0`, given that every point is a double. -/
theorem card_two_pow_torsion (h2 : (2 : F) ≠ 0) (hΔ : W.Δ ≠ 0)
    (hdiv : ∀ Q : W.Point, ∃ P, 2 • P = Q) (r : ℕ) :
    Nat.card {P : W.Point // (2 ^ r) • P = 0} = (2 ^ r) ^ 2 := by
  have e : ∀ n : ℕ, {P : W.Point // n • P = 0} ≃
      (powMonoidHom (α := Multiplicative W.Point) n).ker := fun n =>
    { toFun P := ⟨Multiplicative.ofAdd P.1, by
        simp [MonoidHom.mem_ker, ← ofAdd_nsmul, P.2]⟩
      invFun Q := ⟨Multiplicative.toAdd Q.1, by
        have := Q.2
        rw [MonoidHom.mem_ker, powMonoidHom_apply] at this
        simpa [← toAdd_pow] using congrArg Multiplicative.toAdd this⟩
      left_inv P := rfl
      right_inv Q := rfl }
  rw [Nat.card_congr (e _)]
  refine DivisibleTorsionTower.card_pow_of_card_two_eq_four ?_ r ?_
  · intro g
    obtain ⟨P, hP⟩ := hdiv (Multiplicative.toAdd g)
    exact ⟨Multiplicative.ofAdd P, by rw [← ofAdd_nsmul, hP]; rfl⟩
  · rw [← Nat.card_congr (e 2)]
    exact EllipticTwoTorsion.card_two_torsion W h2 hΔ

end Pcf.PaperP.EllipticTorsionTower
