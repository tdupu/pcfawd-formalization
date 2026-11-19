/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The torsion-growth inference in the periodic-divisor example

The source proof of `ex:periodic-curve-no-divisor` first calculates
`|Stab(D) ∩ X[m^j]| = m^(4j)`. If the connected stabilizer has dimension `d`,
its own torsion count is `m^(2dj)`, and the component group contributes a
uniformly bounded factor. The theorem below proves only the arithmetic
inference `d = 2` from those bounds. The geometric bounds are separate open
obligations; they are not axioms in this file.
-/

@[expose] public section

namespace Pcf.PaperP.PeriodicDivisor

/-- If an `m⁶`-sheeted cover splits into equally sized `m⁴`-sheeted
translates, there are `m²` distinct translates. -/
theorem card_translates_of_degrees (m n : ℕ) (hm : 0 < m)
    (hdegree : n * m ^ 4 = m ^ 6) : n = m ^ 2 := by
  have hpow : m ^ 6 = m ^ 2 * m ^ 4 := by
    rw [show (6 : ℕ) = 2 + 4 by decide, pow_add]
  rw [hpow] at hdegree
  exact mul_right_cancel₀ (pow_ne_zero 4 (Nat.ne_of_gt hm)) hdegree

/-- The numerical orbit-stabilizer step in the source proof: an `m⁶`-element
torsion group with `m²` translates has an `m⁴`-element stabilizer. -/
theorem card_stabilizer_of_card_orbit
    {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω]
    (D : Ω)
    (m : ℕ) (hm : 0 < m)
    (hG : Fintype.card G = m ^ 6)
    (hOrbit : Nat.card (MulAction.orbit G D) = m ^ 2) :
    Nat.card (MulAction.stabilizer G D) = m ^ 4 := by
  classical
  haveI : Finite (MulAction.orbit G D) :=
    (Finite.finite_mulAction_orbit (M := G) D).to_subtype
  letI : Fintype (MulAction.orbit G D) := Fintype.ofFinite _
  letI : Fintype (MulAction.stabilizer G D) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card] at hOrbit
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G D
  rw [hG, hOrbit, show (6 : ℕ) = 2 + 4 by decide, pow_add] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.ne_of_gt hm)) h

/-- A uniform component-group bound and the connected torsion lower bound
force the connected stabilizer dimension to be two. -/
theorem dimension_two_of_torsion_growth (m C d : ℕ) (hm : 1 < m)
    (hupper : ∀ j : ℕ, 0 < j → m ^ (4 * j) ≤ C * m ^ (2 * d * j))
    (hlower : ∀ j : ℕ, 0 < j → m ^ (2 * d * j) ≤ m ^ (4 * j)) :
    d = 2 := by
  have hdle : d ≤ 2 := by
    have h := hlower 1 (by omega)
    have h' : 2 * d * 1 ≤ 4 * 1 :=
      (pow_le_pow_iff_right₀ hm).mp h
    omega
  by_contra hne
  have hd : d ≤ 1 := by omega
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C hm
  let n := j + 1
  have hn : 0 < n := by omega
  have hjn : C < m ^ n :=
    hj.trans (pow_lt_pow_right₀ hm (Nat.lt_succ_self j))
  have hj2 : C < m ^ (2 * n) :=
    hjn.trans_le (pow_le_pow_right₀ hm.le (by omega))
  have hexp : 2 * d * n ≤ 2 * n := by
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hd)
  have hpow : m ^ (2 * d * n) ≤ m ^ (2 * n) :=
    pow_le_pow_right₀ hm.le hexp
  have hbound := (hupper n hn).trans (Nat.mul_le_mul_left C hpow)
  have hsplit : m ^ (4 * n) = m ^ (2 * n) * m ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at hbound
  have hmc : m ^ (2 * n) ≤ C :=
    Nat.le_of_mul_le_mul_right hbound (pow_pos (by omega : 0 < m) _)
  exact (not_lt_of_ge hmc) hj2

end Pcf.PaperP.PeriodicDivisor
