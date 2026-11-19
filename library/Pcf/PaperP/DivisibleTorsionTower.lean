/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Torsion counts along the `2`-power tower

For `paper-p.tex`, Example `ex:periodic-curve-no-divisor`, the proof uses
`|E[m]| = m²` and `|S[m]| = m⁴` for `m = 2^r`. In a commutative group in which
every element has a square root (as for the points of an abelian variety over
an algebraically closed field), squaring maps `G[2^(r+1)]` onto `G[2^r]` with
kernel `G[2]`, so `|G[2^r]| = |G[2]|^r`. Hence `|E[2]| = 4` gives
`|E[2^r]| = (2^r)²`, and `|S[2]| = 16` would give `|S[2^r]| = (2^r)⁴`.

The divisibility hypothesis and the base count are explicit inputs here.
-/

@[expose] public section

namespace Pcf.PaperP.DivisibleTorsionTower

variable {G : Type*} [CommGroup G]

/-- Squaring as a map `G[2^(r+1)] → G[2^r]`. -/
def squareHom (r : ℕ) :
    (powMonoidHom (α := G) (2 ^ (r + 1))).ker →* (powMonoidHom (α := G) (2 ^ r)).ker where
  toFun x := ⟨x.1 ^ 2, by
    have hx := x.2
    simp only [MonoidHom.mem_ker, powMonoidHom_apply] at hx ⊢
    rw [← pow_mul, mul_comm, ← pow_succ]
    exact hx⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_pow]

theorem squareHom_surjective (hdiv : ∀ g : G, ∃ h, h ^ 2 = g) (r : ℕ) :
    Function.Surjective (squareHom (G := G) r) := by
  rintro ⟨y, hy⟩
  obtain ⟨h, rfl⟩ := hdiv y
  refine ⟨⟨h, ?_⟩, rfl⟩
  simp only [MonoidHom.mem_ker, powMonoidHom_apply] at hy ⊢
  rw [pow_succ, mul_comm, pow_mul]
  exact hy

/-- The kernel of squaring on `G[2^(r+1)]` is `G[2]`. -/
def kerSquareHomEquiv (r : ℕ) :
    (squareHom (G := G) r).ker ≃ (powMonoidHom (α := G) 2).ker where
  toFun x := ⟨x.1.1, by
    have hx := x.2
    rw [MonoidHom.mem_ker] at hx
    simpa [squareHom, Subtype.ext_iff] using hx⟩
  invFun y := ⟨⟨y.1, by
      have hy := y.2
      simp only [MonoidHom.mem_ker, powMonoidHom_apply] at hy ⊢
      rw [pow_succ, pow_mul, ← pow_mul, mul_comm, pow_mul, hy, one_pow]⟩, by
    have hy := y.2
    simp only [MonoidHom.mem_ker, powMonoidHom_apply] at hy
    rw [MonoidHom.mem_ker]
    ext
    simpa [squareHom] using hy⟩
  left_inv x := rfl
  right_inv y := rfl

/-- `|G[2^(r+1)]| = |G[2]| · |G[2^r]|` in a `2`-divisible commutative group. -/
theorem card_succ (hdiv : ∀ g : G, ∃ h, h ^ 2 = g) (r : ℕ) :
    Nat.card (powMonoidHom (α := G) (2 ^ (r + 1))).ker =
      Nat.card (powMonoidHom (α := G) 2).ker *
        Nat.card (powMonoidHom (α := G) (2 ^ r)).ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (squareHom (G := G) r).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      (squareHom_surjective hdiv r)).toEquiv,
    Nat.card_congr (kerSquareHomEquiv r), mul_comm]

/-- `|G[2^r]| = |G[2]|^r` in a `2`-divisible commutative group. -/
theorem card_pow (hdiv : ∀ g : G, ∃ h, h ^ 2 = g) (r : ℕ) :
    Nat.card (powMonoidHom (α := G) (2 ^ r)).ker =
      Nat.card (powMonoidHom (α := G) 2).ker ^ r := by
  induction r with
  | zero =>
    simp only [pow_zero]
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨1⟩⟩
    have ha := a.2; have hb := b.2
    simp only [MonoidHom.mem_ker, powMonoidHom_apply, pow_one] at ha hb
    rw [ha, hb]
  | succ r ih => rw [card_succ hdiv, ih, pow_succ, mul_comm]

/-- Elliptic factor: `|G[2]| = 2²` gives `|G[2^r]| = (2^r)²`. -/
theorem card_pow_of_card_two_eq_four (hdiv : ∀ g : G, ∃ h, h ^ 2 = g) (r : ℕ)
    (h2 : Nat.card (powMonoidHom (α := G) 2).ker = 2 ^ 2) :
    Nat.card (powMonoidHom (α := G) (2 ^ r)).ker = (2 ^ r) ^ 2 := by
  rw [card_pow hdiv, h2, ← pow_mul, ← pow_mul, mul_comm]

/-- Surface factor: `|G[2]| = 2⁴` gives `|G[2^r]| = (2^r)⁴`. -/
theorem card_pow_of_card_two_eq_sixteen (hdiv : ∀ g : G, ∃ h, h ^ 2 = g) (r : ℕ)
    (h2 : Nat.card (powMonoidHom (α := G) 2).ker = 2 ^ 4) :
    Nat.card (powMonoidHom (α := G) (2 ^ r)).ker = (2 ^ r) ^ 4 := by
  rw [card_pow hdiv, h2, ← pow_mul, ← pow_mul, mul_comm]

end Pcf.PaperP.DivisibleTorsionTower
