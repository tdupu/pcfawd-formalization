/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.PinchedGroebnerLeading
public import Pcf.Examples.PaperP.PinchedGroebnerPairs
public import Mathlib.RingTheory.MvPolynomial.Groebner

/-!
# Degree-bounded critical-pair reductions for the pinched ring

All ten `dp` critical-pair identities are identified with Mathlib's
`sPolynomial` and each reduction summand is proved strictly smaller than
the least common leading exponent. The resulting Gröbner-basis theorem is
proved in `PinchedGroebnerDescent`.
-/

@[expose] public section

namespace Pcf.Examples.PaperP.PinchedGroebnerReduction

open MvPolynomial Finsupp
open scoped MonomialOrder
open Pcf.Examples.PaperP.PinchedDegreeReverseLex
open Pcf.Examples.PaperP.PinchedGroebnerLeading
open Pcf.Examples.PaperP.PinchedGroebnerPairs
open Pcf.Examples.PaperP.PinchedPresentation

universe u
variable (k : Type u) [Field k] [CharZero k]

private abbrev Gen := MvPolynomial (Fin 4) k

theorem dp_sPolynomial_01 :
    dp.sPolynomial (rel k 0) (rel k 1) =
      (b k)^2 * rel k 0 - c k * rel k 1 := by
  have h1 : (single (1 : Fin 4) 3 -
      (single (1 : Fin 4) 1 + single 2 1) : Exp) = single 1 2 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : ((single (1 : Fin 4) 1 + single 2 1) -
      single 1 3 : Exp) = single 2 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_zero, dp_degree_rel_one,
    dp_leadingCoeff_rel_zero, dp_leadingCoeff_rel_one, h1, h2,
    ← MvPolynomial.X_pow_eq_monomial, pow_one, b, c]

/-- A standard reduction of the `(K₀,K₁)` S-polynomial under `dp`. -/
theorem dp_sPolynomial_01_standard :
    dp.sPolynomial (rel k 0) (rel k 1) =
      4 * b k * rel k 0 - d k * rel k 2 ∧
    dp.degree (4 * b k * rel k 0) ≺[dp]
      (dp.degree (rel k 0) ⊔ dp.degree (rel k 1)) ∧
    dp.degree (d k * rel k 2) ≺[dp]
      (dp.degree (rel k 0) ⊔ dp.degree (rel k 1)) := by
  have hrel0 : rel k 0 ≠ 0 := by
    intro h
    have hc := dp_leadingCoeff_rel_zero k
    rw [h, MonomialOrder.leadingCoeff_zero] at hc
    exact one_ne_zero hc.symm
  have hrel2 : rel k 2 ≠ 0 := by
    intro h
    have hc := dp_leadingCoeff_rel_two k
    rw [h, MonomialOrder.leadingCoeff_zero] at hc
    exact one_ne_zero hc.symm
  have hq0 : dp.degree (4 * b k * rel k 0) =
      single (1 : Fin 4) 1 + (single 1 1 + single 2 1) := by
    rw [MonomialOrder.degree_mul (mul_ne_zero (by norm_num) (X_ne_zero _)) hrel0]
    rw [MonomialOrder.degree_mul (by norm_num) (X_ne_zero _)]
    rw [show (4 : MvPolynomial (Fin 4) k) = C (4 : k) by rfl]
    simp [MonomialOrder.degree_C, MonomialOrder.degree_X, dp_degree_rel_zero]
  have hq2 : dp.degree (d k * rel k 2) =
      single (3 : Fin 4) 1 + (single 0 1 + single 1 2) := by
    rw [MonomialOrder.degree_mul (X_ne_zero _) hrel2]
    simp [MonomialOrder.degree_X, dp_degree_rel_two]
  have hL : dp.degree (rel k 0) ⊔ dp.degree (rel k 1) =
      (single (1 : Fin 4) 3 + single 2 1 : Exp) := by
    rw [dp_degree_rel_zero, dp_degree_rel_one]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [dp_sPolynomial_01]
    exact dp_pair_01 k
  · rw [hq0, hL, dp_lt_iff]
    left
    simp [map_add]
  · rw [hq2, hL, dp_lt_iff]
    right
    constructor
    · simp [map_add]
    · refine ⟨3, ?_, ?_⟩
      · intro j hj
        have := j.isLt
        omega
      · simp

theorem dp_sPolynomial_02 :
    dp.sPolynomial (rel k 0) (rel k 2) =
      (a k * b k) * rel k 0 - c k * rel k 2 := by
  have h1 : ((single (0 : Fin 4) 1 + single 1 2) -
      (single 1 1 + single 2 1) : Exp) = single 0 1 + single 1 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : ((single (1 : Fin 4) 1 + single 2 1) -
      (single 0 1 + single 1 2) : Exp) = single 2 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_zero, dp_degree_rel_two,
    dp_leadingCoeff_rel_zero, dp_leadingCoeff_rel_two, h1, h2,
    MvPolynomial.monomial_single_add, ← MvPolynomial.X_pow_eq_monomial,
    pow_one, a, b, c]

/-- A standard reduction of the `(K₀,K₂)` S-polynomial under `dp`. -/
theorem dp_sPolynomial_02_standard :
    dp.sPolynomial (rel k 0) (rel k 2) =
      b k * rel k 0 - d k * rel k 3 ∧
    dp.degree (b k * rel k 0) ≺[dp]
      (dp.degree (rel k 0) ⊔ dp.degree (rel k 2)) ∧
    dp.degree (d k * rel k 3) ≺[dp]
      (dp.degree (rel k 0) ⊔ dp.degree (rel k 2)) := by
  have hrel0 : rel k 0 ≠ 0 := by
    intro h
    have hc := dp_leadingCoeff_rel_zero k
    rw [h, MonomialOrder.leadingCoeff_zero] at hc
    exact one_ne_zero hc.symm
  have hrel3 : rel k 3 ≠ 0 := by
    intro h
    have hc := dp_leadingCoeff_rel_three k
    rw [h, MonomialOrder.leadingCoeff_zero] at hc
    exact one_ne_zero hc.symm
  have hq0 : dp.degree (b k * rel k 0) =
      single (1 : Fin 4) 1 + (single 1 1 + single 2 1) := by
    rw [MonomialOrder.degree_mul (X_ne_zero _) hrel0]
    simp [MonomialOrder.degree_X, dp_degree_rel_zero]
  have hq3 : dp.degree (d k * rel k 3) =
      single (3 : Fin 4) 1 + (single 0 2 + single 1 1) := by
    rw [MonomialOrder.degree_mul (X_ne_zero _) hrel3]
    simp [MonomialOrder.degree_X, dp_degree_rel_three]
  have hL : dp.degree (rel k 0) ⊔ dp.degree (rel k 2) =
      (single (0 : Fin 4) 1 + single 1 2 + single 2 1 : Exp) := by
    rw [dp_degree_rel_zero, dp_degree_rel_two]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [dp_sPolynomial_02]
    exact dp_pair_02 k
  · rw [hq0, hL, dp_lt_iff]
    left
    simp [map_add]
  · rw [hq3, hL, dp_lt_iff]
    right
    constructor
    · simp [map_add]
    · refine ⟨3, ?_, ?_⟩
      · intro j hj
        have := j.isLt
        omega
      · simp

theorem dp_sPolynomial_03 :
    dp.sPolynomial (rel k 0) (rel k 3) =
      (a k)^2 * rel k 0 - c k * rel k 3 := by
  have h1 : ((single (0 : Fin 4) 2 + single 1 1) -
      (single 1 1 + single 2 1) : Exp) = single 0 2 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : ((single (1 : Fin 4) 1 + single 2 1) -
      (single 0 2 + single 1 1) : Exp) = single 2 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_zero, dp_degree_rel_three,
    dp_leadingCoeff_rel_zero, dp_leadingCoeff_rel_three, h1, h2,
    ← MvPolynomial.X_pow_eq_monomial, pow_one, a, c]

/-- A standard reduction of the `(K₀,K₃)` S-polynomial under `dp`. -/
theorem dp_sPolynomial_03_standard :
    dp.sPolynomial (rel k 0) (rel k 3) =
      (2 * a k - 1) * rel k 0 - rel k 4 ∧
    dp.degree ((2 * a k - 1) * rel k 0) ≺[dp]
      (dp.degree (rel k 0) ⊔ dp.degree (rel k 3)) ∧
    dp.degree (rel k 4) ≺[dp]
      (dp.degree (rel k 0) ⊔ dp.degree (rel k 3)) := by
  have hcoef : ((2 : MvPolynomial (Fin 4) k) * a k - 1).totalDegree ≤ 1 := by
    have hm := totalDegree_mul (2 : MvPolynomial (Fin 4) k) (a k)
    have hs := totalDegree_sub ((2 : MvPolynomial (Fin 4) k) * a k) 1
    change ((2 : MvPolynomial (Fin 4) k) * X 0 - 1).totalDegree ≤ 1
    simp only [a, totalDegree_X, totalDegree_one] at hm hs
    have h2 : ((2 : MvPolynomial (Fin 4) k)).totalDegree = 0 := by
      rw [show (2 : MvPolynomial (Fin 4) k) = C (2 : k) by rfl]
      simp
    omega
  have hrel0td : (rel k 0).totalDegree = 2 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_zero]
    simp [map_add]
  have hq0td : (((2 : MvPolynomial (Fin 4) k) * a k - 1) *
      rel k 0).totalDegree ≤ 3 := by
    have hm := totalDegree_mul ((2 : MvPolynomial (Fin 4) k) * a k - 1) (rel k 0)
    omega
  have hL : dp.degree (rel k 0) ⊔ dp.degree (rel k 3) =
      (single (0 : Fin 4) 2 + single 1 1 + single 2 1 : Exp) := by
    rw [dp_degree_rel_zero, dp_degree_rel_three]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [dp_sPolynomial_03]
    exact dp_pair_03 k
  · rw [hL, dp_lt_iff]
    left
    rw [dp_degree_totalDegree]
    have hd : (single (0 : Fin 4) 2 + single 1 1 + single 2 1 : Exp).degree = 4 := by
      simp [map_add]
    omega
  · rw [dp_degree_rel_four, hL, dp_lt_iff]
    right
    constructor
    · simp [map_add]
    · refine ⟨3, ?_, ?_⟩
      · intro j hj
        have := j.isLt
        omega
      · simp

omit [CharZero k] in
private theorem dp_lt_degree_four_of_totalDegree_le_three
    {f : MvPolynomial (Fin 4) k} {e : Exp}
    (hf : f.totalDegree ≤ 3) (he : e.degree = 4) : dp.degree f ≺[dp] e := by
  rw [dp_lt_iff]
  left
  rw [dp_degree_totalDegree]
  omega

omit [CharZero k] in
theorem dp_sPolynomial_12 :
    dp.sPolynomial (rel k 1) (rel k 2) =
      a k * rel k 1 - b k * rel k 2 := by
  have h1 : ((single (0 : Fin 4) 1 + single 1 2) -
      single 1 3 : Exp) = single 0 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : (single (1 : Fin 4) 3 -
      (single 0 1 + single 1 2) : Exp) = single 1 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_one, dp_degree_rel_two,
    dp_leadingCoeff_rel_one, dp_leadingCoeff_rel_two, h1, h2,
    ← MvPolynomial.X_pow_eq_monomial, pow_one, a, b]

theorem dp_sPolynomial_12_standard :
    dp.sPolynomial (rel k 1) (rel k 2) =
      d k * rel k 0 + rel k 1 - 4 * rel k 2 ∧
    dp.degree (d k * rel k 0) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 2)) ∧
    dp.degree (rel k 1) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 2)) ∧
    dp.degree (4 * rel k 2) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 2)) := by
  have hL : dp.degree (rel k 1) ⊔ dp.degree (rel k 2) =
      (single (0 : Fin 4) 1 + single 1 3 : Exp) := by
    rw [dp_degree_rel_one, dp_degree_rel_two]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  have hLdegree : (single (0 : Fin 4) 1 + single 1 3 : Exp).degree = 4 := by
    simp [map_add]
  have hrel0td : (rel k 0).totalDegree = 2 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_zero]
    simp [map_add]
  have hrel1td : (rel k 1).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_one]
    simp
  have hrel2td : (rel k 2).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_two]
    simp [map_add]
  have hd0 : (d k * rel k 0).totalDegree ≤ 3 := by
    have hm := totalDegree_mul (d k) (rel k 0)
    change (X 3 * rel k 0).totalDegree ≤ 3
    simp only [d, totalDegree_X] at hm
    omega
  have h4rel2 : ((4 : MvPolynomial (Fin 4) k) * rel k 2).totalDegree ≤ 3 := by
    have hm := totalDegree_mul (4 : MvPolynomial (Fin 4) k) (rel k 2)
    have hc : ((4 : MvPolynomial (Fin 4) k)).totalDegree = 0 := by
      rw [show (4 : MvPolynomial (Fin 4) k) = C (4 : k) by rfl]
      simp
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dp_sPolynomial_12]
    exact pair_12 k
  · rw [hL]
    exact dp_lt_degree_four_of_totalDegree_le_three k hd0 hLdegree
  · rw [hL]
    exact dp_lt_degree_four_of_totalDegree_le_three k hrel1td.le hLdegree
  · rw [hL]
    exact dp_lt_degree_four_of_totalDegree_le_three k h4rel2 hLdegree

omit [CharZero k] in
theorem dp_sPolynomial_23 :
    dp.sPolynomial (rel k 2) (rel k 3) =
      a k * rel k 2 - b k * rel k 3 := by
  have h1 : ((single (0 : Fin 4) 2 + single 1 1) -
      (single 0 1 + single 1 2) : Exp) = single 0 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : ((single (0 : Fin 4) 1 + single 1 2) -
      (single 0 2 + single 1 1) : Exp) = single 1 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_two, dp_degree_rel_three,
    dp_leadingCoeff_rel_two, dp_leadingCoeff_rel_three, h1, h2,
    ← MvPolynomial.X_pow_eq_monomial, pow_one, a, b]

theorem dp_sPolynomial_23_standard :
    dp.sPolynomial (rel k 2) (rel k 3) =
      c k * rel k 0 + rel k 2 - 4 * rel k 3 ∧
    dp.degree (c k * rel k 0) ≺[dp]
      (dp.degree (rel k 2) ⊔ dp.degree (rel k 3)) ∧
    dp.degree (rel k 2) ≺[dp]
      (dp.degree (rel k 2) ⊔ dp.degree (rel k 3)) ∧
    dp.degree (4 * rel k 3) ≺[dp]
      (dp.degree (rel k 2) ⊔ dp.degree (rel k 3)) := by
  have hL : dp.degree (rel k 2) ⊔ dp.degree (rel k 3) =
      (single (0 : Fin 4) 2 + single 1 2 : Exp) := by
    rw [dp_degree_rel_two, dp_degree_rel_three]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  have hLdegree : (single (0 : Fin 4) 2 + single 1 2 : Exp).degree = 4 := by
    simp [map_add]
  have hrel0td : (rel k 0).totalDegree = 2 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_zero]
    simp [map_add]
  have hrel2td : (rel k 2).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_two]
    simp [map_add]
  have hrel3td : (rel k 3).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_three]
    simp [map_add]
  have hc0 : (c k * rel k 0).totalDegree ≤ 3 := by
    have hm := totalDegree_mul (c k) (rel k 0)
    change (X 2 * rel k 0).totalDegree ≤ 3
    simp only [c, totalDegree_X] at hm
    omega
  have h4rel3 : ((4 : MvPolynomial (Fin 4) k) * rel k 3).totalDegree ≤ 3 := by
    have hm := totalDegree_mul (4 : MvPolynomial (Fin 4) k) (rel k 3)
    have hc : ((4 : MvPolynomial (Fin 4) k)).totalDegree = 0 := by
      rw [show (4 : MvPolynomial (Fin 4) k) = C (4 : k) by rfl]
      simp
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dp_sPolynomial_23]
    exact pair_23 k
  · rw [hL]
    exact dp_lt_degree_four_of_totalDegree_le_three k hc0 hLdegree
  · rw [hL]
    exact dp_lt_degree_four_of_totalDegree_le_three k hrel2td.le hLdegree
  · rw [hL]
    exact dp_lt_degree_four_of_totalDegree_le_three k h4rel3 hLdegree

omit [CharZero k] in
private theorem dp_lt_of_totalDegree_lt_exp {f : MvPolynomial (Fin 4) k} {e : Exp}
    (h : f.totalDegree < e.degree) : dp.degree f ≺[dp] e := by
  rw [dp_lt_iff]
  left
  rwa [dp_degree_totalDegree]

omit [CharZero k] in
theorem dp_sPolynomial_34 :
    dp.sPolynomial (rel k 3) (rel k 4) =
      (a k * d k) * rel k 3 - b k * rel k 4 := by
  have h1 : ((single (0 : Fin 4) 3 + single 3 1) -
      (single 0 2 + single 1 1) : Exp) = single 0 1 + single 3 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : ((single (0 : Fin 4) 2 + single 1 1) -
      (single 0 3 + single 3 1) : Exp) = single 1 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_three, dp_degree_rel_four,
    dp_leadingCoeff_rel_three, dp_leadingCoeff_rel_four, h1, h2,
    MvPolynomial.monomial_single_add, ← MvPolynomial.X_pow_eq_monomial,
    pow_one, a, b, d]

theorem dp_sPolynomial_34_standard :
    dp.sPolynomial (rel k 3) (rel k 4) =
      (-4 * (a k)^2 + 8 * a k + (c k)^2 - 4) * rel k 0 +
      d k * rel k 3 - 4 * rel k 4 ∧
    dp.degree ((-4 * (a k)^2 + 8 * a k + (c k)^2 - 4) * rel k 0) ≺[dp]
      (dp.degree (rel k 3) ⊔ dp.degree (rel k 4)) ∧
    dp.degree (d k * rel k 3) ≺[dp]
      (dp.degree (rel k 3) ⊔ dp.degree (rel k 4)) ∧
    dp.degree (4 * rel k 4) ≺[dp]
      (dp.degree (rel k 3) ⊔ dp.degree (rel k 4)) := by
  let q : MvPolynomial (Fin 4) k := -4 * (a k)^2 + 8 * a k + (c k)^2 - 4
  have hconst4 : ((-4 : MvPolynomial (Fin 4) k)).totalDegree = 0 := by
    have h4 : (4 : MvPolynomial (Fin 4) k) = C (4 : k) := by rfl
    have hn : (-4 : MvPolynomial (Fin 4) k) = C (-4 : k) := by rw [h4, map_neg]
    simp [hn]
  have hconst8 : ((8 : MvPolynomial (Fin 4) k)).totalDegree = 0 := by
    rw [show (8 : MvPolynomial (Fin 4) k) = C (8 : k) by rfl]
    simp
  have h1 : ((-4 : MvPolynomial (Fin 4) k) * (a k)^2).totalDegree ≤ 2 := by
    have hm := totalDegree_mul (-4 : MvPolynomial (Fin 4) k) ((a k)^2)
    simp only [a, totalDegree_X_pow, hconst4] at hm
    omega
  have h2 : ((8 : MvPolynomial (Fin 4) k) * a k).totalDegree ≤ 1 := by
    have hm := totalDegree_mul (8 : MvPolynomial (Fin 4) k) (a k)
    simp only [a, totalDegree_X, hconst8] at hm
    omega
  have hq : q.totalDegree ≤ 2 := by
    have ha1 := totalDegree_add
      ((-4 : MvPolynomial (Fin 4) k) * (a k)^2) (8 * a k)
    have ha2 := totalDegree_add
      ((-4 : MvPolynomial (Fin 4) k) * (a k)^2 + 8 * a k) ((c k)^2)
    have hs := totalDegree_sub
      ((-4 : MvPolynomial (Fin 4) k) * (a k)^2 + 8 * a k + (c k)^2) 4
    dsimp [q, c]
    simp only [c, totalDegree_X_pow] at ha2 hs
    have hc4 : ((4 : MvPolynomial (Fin 4) k)).totalDegree = 0 := by
      rw [show (4 : MvPolynomial (Fin 4) k) = C (4 : k) by rfl]
      simp
    omega
  have hrel0td : (rel k 0).totalDegree = 2 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_zero]
    simp [map_add]
  have hrel3td : (rel k 3).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_three]
    simp [map_add]
  have hrel4td : (rel k 4).totalDegree = 4 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_four]
    simp [map_add]
  have hq0 : (q * rel k 0).totalDegree ≤ 4 := by
    have hm := totalDegree_mul q (rel k 0)
    omega
  have hd3 : (d k * rel k 3).totalDegree ≤ 4 := by
    have hm := totalDegree_mul (d k) (rel k 3)
    change (X 3 * rel k 3).totalDegree ≤ 4
    simp only [d, totalDegree_X] at hm
    omega
  have h4rel4 : ((4 : MvPolynomial (Fin 4) k) * rel k 4).totalDegree ≤ 4 := by
    have hm := totalDegree_mul (4 : MvPolynomial (Fin 4) k) (rel k 4)
    have hc : ((4 : MvPolynomial (Fin 4) k)).totalDegree = 0 := by
      rw [show (4 : MvPolynomial (Fin 4) k) = C (4 : k) by rfl]
      simp
    omega
  have hL : dp.degree (rel k 3) ⊔ dp.degree (rel k 4) =
      (single (0 : Fin 4) 3 + single 1 1 + single 3 1 : Exp) := by
    rw [dp_degree_rel_three, dp_degree_rel_four]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  have hLd : (single (0 : Fin 4) 3 + single 1 1 + single 3 1 : Exp).degree = 5 := by
    simp [map_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dp_sPolynomial_34]
    exact dp_pair_34 k
  · rw [hL]
    exact dp_lt_of_totalDegree_lt_exp k (by dsimp [q] at hq0; omega)
  · rw [hL]
    exact dp_lt_of_totalDegree_lt_exp k (by omega)
  · rw [hL]
    exact dp_lt_of_totalDegree_lt_exp k (by omega)

omit [CharZero k] in
theorem dp_sPolynomial_13 : dp.sPolynomial (rel k 1) (rel k 3) =
    (a k)^2 * rel k 1 - (b k)^2 * rel k 3 := by
  have h1 : ((single (0 : Fin 4) 2 + single 1 1) - single 1 3 : Exp) =
      single 0 2 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : (single (1 : Fin 4) 3 -
      (single 0 2 + single 1 1) : Exp) = single 1 2 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_one, dp_degree_rel_three,
    dp_leadingCoeff_rel_one, dp_leadingCoeff_rel_three, h1, h2,
    ← MvPolynomial.X_pow_eq_monomial, a, b]

theorem dp_sPolynomial_13_standard :
    dp.sPolynomial (rel k 1) (rel k 3) =
      (a k * d k + b k * c k + 4 * c k - d k) * rel k 0 +
      (2 * a k - 1) * rel k 1 + (8 - 8 * a k) * rel k 2 - 16 * rel k 3 ∧
    dp.degree ((a k * d k + b k * c k + 4 * c k - d k) * rel k 0) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 3)) ∧
    dp.degree ((2 * a k - 1) * rel k 1) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 3)) ∧
    dp.degree ((8 - 8 * a k) * rel k 2) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 3)) ∧
    dp.degree (16 * rel k 3) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 3)) := by
  let q0 : Gen k := a k * d k + b k * c k + 4 * c k - d k
  let q1 : Gen k := 2 * a k - 1
  let q2 : Gen k := 8 - 8 * a k
  have hC4 : ((4 : Gen k)).totalDegree = 0 := by
    rw [show (4 : Gen k) = C (4 : k) by rfl]
    simp
  have hC8 : ((8 : Gen k)).totalDegree = 0 := by
    rw [show (8 : Gen k) = C (8 : k) by rfl]
    simp
  have hC2 : ((2 : Gen k)).totalDegree = 0 := by
    rw [show (2 : Gen k) = C (2 : k) by rfl]
    simp
  have hC16 : ((16 : Gen k)).totalDegree = 0 := by
    rw [show (16 : Gen k) = C (16 : k) by rfl]
    simp
  have hq0 : q0.totalDegree ≤ 2 := by
    have had := totalDegree_mul (a k) (d k)
    have hbc := totalDegree_mul (b k) (c k)
    have h4c := totalDegree_mul (4 : Gen k) (c k)
    have ha1 := totalDegree_add (a k * d k) (b k * c k)
    have ha2 := totalDegree_add (a k * d k + b k * c k) (4 * c k)
    have hs := totalDegree_sub (a k * d k + b k * c k + 4 * c k) (d k)
    dsimp [q0, a, b, c, d]
    simp only [a, b, c, d, totalDegree_X] at had hbc h4c ha1 ha2 hs
    omega
  have hq1 : q1.totalDegree ≤ 1 := by
    have hm := totalDegree_mul (2 : Gen k) (a k)
    have hs := totalDegree_sub ((2 : Gen k) * a k) 1
    change ((2 : Gen k) * X 0 - 1).totalDegree ≤ 1
    simp only [a, totalDegree_X, totalDegree_one] at hm hs
    omega
  have hq2 : q2.totalDegree ≤ 1 := by
    have hm := totalDegree_mul (8 : Gen k) (a k)
    have hs := totalDegree_sub (8 : Gen k) ((8 : Gen k) * a k)
    change ((8 : Gen k) - (8 : Gen k) * X 0).totalDegree ≤ 1
    simp only [a, totalDegree_X] at hm hs
    omega
  have hrel0 : (rel k 0).totalDegree = 2 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_zero]
    simp [map_add]
  have hrel1 : (rel k 1).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_one]
    simp
  have hrel2 : (rel k 2).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_two]
    simp [map_add]
  have hrel3 : (rel k 3).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_three]
    simp [map_add]
  have hb0 : (q0 * rel k 0).totalDegree ≤ 4 := by
    have hm := totalDegree_mul q0 (rel k 0)
    omega
  have hb1 : (q1 * rel k 1).totalDegree ≤ 4 := by
    have hm := totalDegree_mul q1 (rel k 1)
    omega
  have hb2 : (q2 * rel k 2).totalDegree ≤ 4 := by
    have hm := totalDegree_mul q2 (rel k 2)
    omega
  have hb3 : ((16 : Gen k) * rel k 3).totalDegree ≤ 4 := by
    have hm := totalDegree_mul (16 : Gen k) (rel k 3)
    omega
  have hL : dp.degree (rel k 1) ⊔ dp.degree (rel k 3) =
      (single (0 : Fin 4) 2 + single 1 3 : Exp) := by
    rw [dp_degree_rel_one, dp_degree_rel_three]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  have hLd : (single (0 : Fin 4) 2 + single 1 3 : Exp).degree = 5 := by
    simp [map_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dp_sPolynomial_13]
    exact pair_13 k
  · rw [hL]
    exact dp_lt_of_totalDegree_lt_exp k (by dsimp [q0] at hb0; omega)
  · rw [hL]
    exact dp_lt_of_totalDegree_lt_exp k (by dsimp [q1] at hb1; omega)
  · rw [hL]
    exact dp_lt_of_totalDegree_lt_exp k (by dsimp [q2] at hb2; omega)
  · rw [hL]
    exact dp_lt_of_totalDegree_lt_exp k (by omega)

theorem dp_sPolynomial_04 : dp.sPolynomial (rel k 0) (rel k 4) =
    ((a k)^3 * d k) * rel k 0 - (b k * c k) * rel k 4 := by
  have h1 : ((single (0 : Fin 4) 3 + single 3 1) -
      (single 1 1 + single 2 1) : Exp) = single 0 3 + single 3 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : ((single (1 : Fin 4) 1 + single 2 1) -
      (single 0 3 + single 3 1) : Exp) = single 1 1 + single 2 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_zero, dp_degree_rel_four,
    dp_leadingCoeff_rel_zero, dp_leadingCoeff_rel_four, h1, h2,
    MvPolynomial.monomial_single_add, ← MvPolynomial.X_pow_eq_monomial,
    pow_one, a, b, c, d]

omit [CharZero k] in
private theorem q4_degree :
    dp.degree (-(X 0 * X 3) - 4 * X 2 + X 3 : Gen k) =
      (single (0 : Fin 4) 1 + single 3 1 : Exp) := by
  let p : Gen k := -(X 0 * X 3)
  let q : Gen k := -(4 * X 2) + X 3
  have hq4 : ((4 : Gen k) * X 2).totalDegree ≤ 1 := by
    have hm := totalDegree_mul (4 : Gen k) (X 2)
    simpa [show (4 : Gen k) = C (4 : k) by rfl] using hm
  have hq : q.totalDegree ≤ 1 := by
    have ha := totalDegree_add (-(4 * X 2 : Gen k)) (X 3)
    dsimp [q]
    simp only [totalDegree_neg, totalDegree_X] at ha
    omega
  have hp : p.totalDegree = 2 := by
    simp [p, totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _)]
  have hlt : dp.degree q ≺[dp] dp.degree p :=
    dp_degree_lt_of_totalDegree_lt k (by omega)
  have heq : (-(X 0 * X 3) - 4 * X 2 + X 3 : Gen k) = p + q := by
    simp [p,q]; ring
  rw [heq, MonomialOrder.degree_add_of_lt hlt]
  simp [p, MonomialOrder.degree_neg,
    MonomialOrder.degree_mul (X_ne_zero _) (X_ne_zero _), MonomialOrder.degree_X]

omit [CharZero k] in
private theorem nat_monom_bound (n e : ℕ) (i j : Fin 4) :
    ((n : Gen k) * X i ^ e * X j).totalDegree ≤ e + 1 := by
  have hconst : ((n : Gen k)).totalDegree = 0 := by
    simpa using (totalDegree_C (n : k) : (C (n : k) : Gen k).totalDegree = 0)
  have h1 := totalDegree_mul (n : Gen k) (X i ^ e)
  have h2 := totalDegree_mul ((n : Gen k) * X i ^ e) (X j)
  simp only [hconst, totalDegree_X_pow, totalDegree_X] at h1 h2
  omega

omit [CharZero k] in
theorem dp_pair_04_coeff_totalDegree :
    (-(4 * X 0 ^ 2 * X 2) + 3 * X 0 ^ 2 * X 3 + 8 * X 0 * X 2 -
      3 * X 0 * X 3 + X 2 ^ 3 - 4 * X 2 + X 3 :
      MvPolynomial (Fin 4) k).totalDegree ≤ 3 := by
  have h1 : ((4 : Gen k) * X 0 ^ 2 * X 2).totalDegree ≤ 3 := by
    simpa using nat_monom_bound k 4 2 0 2
  have h2 : ((3 : Gen k) * X 0 ^ 2 * X 3).totalDegree ≤ 3 := by
    simpa using nat_monom_bound k 3 2 0 3
  have h3 : ((8 : Gen k) * X 0 * X 2).totalDegree ≤ 2 := by
    simpa using nat_monom_bound k 8 1 0 2
  have h4 : ((3 : Gen k) * X 0 * X 3).totalDegree ≤ 2 := by
    simpa using nat_monom_bound k 3 1 0 3
  have h6 : ((4 : Gen k) * X 2).totalDegree ≤ 1 := by
    have hm := totalDegree_mul (4 : Gen k) (X 2)
    simpa [show (4 : Gen k) = C (4 : k) by rfl] using hm
  have ha1 := totalDegree_add (-(4 * X 0 ^ 2 * X 2 : Gen k)) (3 * X 0 ^ 2 * X 3)
  have ha2 := totalDegree_add
    (-(4 * X 0 ^ 2 * X 2 : Gen k) + 3 * X 0 ^ 2 * X 3) (8 * X 0 * X 2)
  have hs1 := totalDegree_sub
    (-(4 * X 0 ^ 2 * X 2 : Gen k) + 3 * X 0 ^ 2 * X 3 + 8 * X 0 * X 2)
    (3 * X 0 * X 3)
  have ha3 := totalDegree_add
    (-(4 * X 0 ^ 2 * X 2 : Gen k) + 3 * X 0 ^ 2 * X 3 + 8 * X 0 * X 2 -
      3 * X 0 * X 3) (X 2 ^ 3)
  have hs2 := totalDegree_sub
    (-(4 * X 0 ^ 2 * X 2 : Gen k) + 3 * X 0 ^ 2 * X 3 + 8 * X 0 * X 2 -
      3 * X 0 * X 3 + X 2 ^ 3) (4 * X 2)
  have ha4 := totalDegree_add
    (-(4 * X 0 ^ 2 * X 2 : Gen k) + 3 * X 0 ^ 2 * X 3 + 8 * X 0 * X 2 -
      3 * X 0 * X 3 + X 2 ^ 3 - 4 * X 2) (X 3)
  simp only [totalDegree_neg, totalDegree_X_pow, totalDegree_X] at ha1 ha3 ha4
  omega

theorem dp_sPolynomial_04_standard :
    dp.sPolynomial (rel k 0) (rel k 4) =
      (-4 * (a k)^2 * c k + 3 * (a k)^2 * d k + 8 * a k * c k -
        3 * a k * d k + (c k)^3 - 4 * c k + d k) * rel k 0 +
      (-(a k * d k) - 4 * c k + d k) * rel k 4 ∧
    dp.degree ((-4 * (a k)^2 * c k + 3 * (a k)^2 * d k + 8 * a k * c k -
        3 * a k * d k + (c k)^3 - 4 * c k + d k) * rel k 0) ≺[dp]
      (dp.degree (rel k 0) ⊔ dp.degree (rel k 4)) ∧
    dp.degree ((-(a k * d k) - 4 * c k + d k) * rel k 4) ≺[dp]
      (dp.degree (rel k 0) ⊔ dp.degree (rel k 4)) := by
  let q0 : Gen k := -(4 * X 0 ^ 2 * X 2) + 3 * X 0 ^ 2 * X 3 +
    8 * X 0 * X 2 - 3 * X 0 * X 3 + X 2 ^ 3 - 4 * X 2 + X 3
  let q4 : Gen k := -(X 0 * X 3) - 4 * X 2 + X 3
  have hq0 : q0.totalDegree ≤ 3 := dp_pair_04_coeff_totalDegree k
  have hq4deg : dp.degree q4 = single (0 : Fin 4) 1 + single 3 1 := q4_degree k
  have hq4nz : q4 ≠ 0 := by
    intro h
    rw [h, MonomialOrder.degree_zero] at hq4deg
    have he := congrArg (fun e : Exp => e 0) hq4deg
    norm_num at he
  have hrel4nz : rel k 4 ≠ 0 := by
    intro h
    have hc := dp_leadingCoeff_rel_four k
    rw [h, MonomialOrder.leadingCoeff_zero] at hc
    exact one_ne_zero hc.symm
  have hrel0td : (rel k 0).totalDegree = 2 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_zero]
    simp [map_add]
  have hq0prod : (q0 * rel k 0).totalDegree ≤ 5 := by
    have hm := totalDegree_mul q0 (rel k 0)
    omega
  have hq4prod : dp.degree (q4 * rel k 4) =
      (single (0 : Fin 4) 1 + single 3 1) +
        (single 0 3 + single 3 1) := by
    rw [MonomialOrder.degree_mul hq4nz hrel4nz,
      hq4deg, dp_degree_rel_four]
  have hL : dp.degree (rel k 0) ⊔ dp.degree (rel k 4) =
      (single (0 : Fin 4) 3 + single 1 1 + single 2 1 + single 3 1 : Exp) := by
    rw [dp_degree_rel_zero, dp_degree_rel_four]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  have hq0eq :
      -4 * (a k)^2 * c k + 3 * (a k)^2 * d k + 8 * a k * c k -
        3 * a k * d k + (c k)^3 - 4 * c k + d k = q0 := by
    dsimp [q0, a, c, d]
    ring
  have hq4eq : -(a k * d k) - 4 * c k + d k = q4 := by
    dsimp [q4, a, c, d]
  refine ⟨?_, ?_, ?_⟩
  · rw [dp_sPolynomial_04]
    exact dp_pair_04 k
  · rw [hq0eq, hL, dp_lt_iff]
    left
    rw [dp_degree_totalDegree]
    have hLd : (single (0 : Fin 4) 3 + single 1 1 + single 2 1 +
      single 3 1 : Exp).degree = 6 := by simp [map_add]
    omega
  · rw [hq4eq, hq4prod, hL, dp_lt_iff]
    right
    constructor
    · simp [map_add]
    · refine ⟨3, ?_, ?_⟩
      · intro j hj
        have := j.isLt
        omega
      · simp

omit [CharZero k] in
theorem dp_sPolynomial_24 : dp.sPolynomial (rel k 2) (rel k 4) =
    ((a k)^2 * d k) * rel k 2 - (b k)^2 * rel k 4 := by
  have h1 : ((single (0 : Fin 4) 3 + single 3 1) -
      (single 0 1 + single 1 2) : Exp) = single 0 2 + single 3 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : ((single (0 : Fin 4) 1 + single 1 2) -
      (single 0 3 + single 3 1) : Exp) = single 1 2 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_two, dp_degree_rel_four,
    dp_leadingCoeff_rel_two, dp_leadingCoeff_rel_four, h1, h2,
    MvPolynomial.monomial_single_add, ← MvPolynomial.X_pow_eq_monomial,
    pow_one, a, b, d]

omit [CharZero k] in
private theorem q24_totalDegree :
    (-(4 * X 0 ^ 2 * X 1) - 16 * X 0 ^ 2 + 8 * X 0 * X 1 +
      X 0 * X 2 * X 3 + 32 * X 0 + X 1 * X 2 ^ 2 - 4 * X 1 +
      4 * X 2 ^ 2 - X 2 * X 3 - 16 : Gen k).totalDegree ≤ 3 := by
  have h1 : ((4 : Gen k) * X 0 ^ 2 * X 1).totalDegree ≤ 3 := by
    simpa using nat_monom_bound k 4 2 0 1
  have h2 : ((16 : Gen k) * X 0 ^ 2).totalDegree ≤ 2 := by
    have hm := totalDegree_mul (16 : Gen k) (X 0 ^ 2)
    simpa [show (16 : Gen k) = C (16 : k) by rfl] using hm
  have h3 : ((8 : Gen k) * X 0 * X 1).totalDegree ≤ 2 := by
    simpa using nat_monom_bound k 8 1 0 1
  have h4 : ((X 0 * X 2 * X 3 : Gen k)).totalDegree ≤ 3 := by
    have hm1 := totalDegree_mul (X 0 : Gen k) (X 2)
    have hm2 := totalDegree_mul (X 0 * X 2 : Gen k) (X 3)
    simp only [totalDegree_X] at hm1 hm2
    omega
  have h5 : ((32 : Gen k) * X 0).totalDegree ≤ 1 := by
    have hm := totalDegree_mul (32 : Gen k) (X 0)
    simpa [show (32 : Gen k) = C (32 : k) by rfl] using hm
  have h6 : ((X 1 * X 2 ^ 2 : Gen k)).totalDegree ≤ 3 := by
    have hm := totalDegree_mul (X 1 : Gen k) (X 2 ^ 2)
    simpa using hm
  have h7 : ((4 : Gen k) * X 1).totalDegree ≤ 1 := by
    have hm := totalDegree_mul (4 : Gen k) (X 1)
    simpa [show (4 : Gen k) = C (4 : k) by rfl] using hm
  have h8 : ((4 : Gen k) * X 2 ^ 2).totalDegree ≤ 2 := by
    have hm := totalDegree_mul (4 : Gen k) (X 2 ^ 2)
    simpa [show (4 : Gen k) = C (4 : k) by rfl] using hm
  have h9 : ((X 2 * X 3 : Gen k)).totalDegree ≤ 2 := by
    simpa using totalDegree_mul (X 2 : Gen k) (X 3)
  have h10 : ((16 : Gen k)).totalDegree = 0 := by
    rw [show (16 : Gen k) = C (16 : k) by rfl]
    simp
  have hs1 := totalDegree_sub (-(4 * X 0 ^ 2 * X 1 : Gen k)) (16 * X 0 ^ 2)
  have ha1 := totalDegree_add
    (-(4 * X 0 ^ 2 * X 1 : Gen k) - 16 * X 0 ^ 2) (8 * X 0 * X 1)
  have ha2 := totalDegree_add
    (-(4 * X 0 ^ 2 * X 1 : Gen k) - 16 * X 0 ^ 2 + 8 * X 0 * X 1)
    (X 0 * X 2 * X 3)
  have ha3 := totalDegree_add
    (-(4 * X 0 ^ 2 * X 1 : Gen k) - 16 * X 0 ^ 2 + 8 * X 0 * X 1 +
      X 0 * X 2 * X 3) (32 * X 0)
  have ha4 := totalDegree_add
    (-(4 * X 0 ^ 2 * X 1 : Gen k) - 16 * X 0 ^ 2 + 8 * X 0 * X 1 +
      X 0 * X 2 * X 3 + 32 * X 0) (X 1 * X 2 ^ 2)
  have hs2 := totalDegree_sub
    (-(4 * X 0 ^ 2 * X 1 : Gen k) - 16 * X 0 ^ 2 + 8 * X 0 * X 1 +
      X 0 * X 2 * X 3 + 32 * X 0 + X 1 * X 2 ^ 2) (4 * X 1)
  have ha5 := totalDegree_add
    (-(4 * X 0 ^ 2 * X 1 : Gen k) - 16 * X 0 ^ 2 + 8 * X 0 * X 1 +
      X 0 * X 2 * X 3 + 32 * X 0 + X 1 * X 2 ^ 2 - 4 * X 1) (4 * X 2 ^ 2)
  have hs3 := totalDegree_sub
    (-(4 * X 0 ^ 2 * X 1 : Gen k) - 16 * X 0 ^ 2 + 8 * X 0 * X 1 +
      X 0 * X 2 * X 3 + 32 * X 0 + X 1 * X 2 ^ 2 - 4 * X 1 +
      4 * X 2 ^ 2) (X 2 * X 3)
  have hs4 := totalDegree_sub
    (-(4 * X 0 ^ 2 * X 1 : Gen k) - 16 * X 0 ^ 2 + 8 * X 0 * X 1 +
      X 0 * X 2 * X 3 + 32 * X 0 + X 1 * X 2 ^ 2 - 4 * X 1 +
      4 * X 2 ^ 2 - X 2 * X 3) 16
  simp only [totalDegree_neg] at hs1
  omega

theorem dp_sPolynomial_24_standard :
    dp.sPolynomial (rel k 2) (rel k 4) =
      (-4 * (a k)^2 * b k - 16 * (a k)^2 + 8 * a k * b k +
        a k * c k * d k + 32 * a k + b k * (c k)^2 -
        4 * b k + 4 * (c k)^2 - c k * d k - 16) * rel k 0 +
      (2 * a k * d k - d k) * rel k 2 +
      (-8 * a k * d k + 8 * d k) * rel k 3 - 16 * rel k 4 ∧
    dp.degree ((-4 * (a k)^2 * b k - 16 * (a k)^2 + 8 * a k * b k +
        a k * c k * d k + 32 * a k + b k * (c k)^2 -
        4 * b k + 4 * (c k)^2 - c k * d k - 16) * rel k 0) ≺[dp]
      (dp.degree (rel k 2) ⊔ dp.degree (rel k 4)) ∧
    dp.degree ((2 * a k * d k - d k) * rel k 2) ≺[dp]
      (dp.degree (rel k 2) ⊔ dp.degree (rel k 4)) ∧
    dp.degree ((-8 * a k * d k + 8 * d k) * rel k 3) ≺[dp]
      (dp.degree (rel k 2) ⊔ dp.degree (rel k 4)) ∧
    dp.degree (16 * rel k 4) ≺[dp]
      (dp.degree (rel k 2) ⊔ dp.degree (rel k 4)) := by
  let q0 : Gen k := -(4 * X 0 ^ 2 * X 1) - 16 * X 0 ^ 2 +
    8 * X 0 * X 1 + X 0 * X 2 * X 3 + 32 * X 0 + X 1 * X 2 ^ 2 -
    4 * X 1 + 4 * X 2 ^ 2 - X 2 * X 3 - 16
  let q2 : Gen k := 2 * X 0 * X 3 - X 3
  let q3 : Gen k := -(8 * X 0 * X 3) + 8 * X 3
  have hq0 : q0.totalDegree ≤ 3 := q24_totalDegree k
  have hq2 : q2.totalDegree ≤ 2 := by
    have h1 : ((2 : Gen k) * X 0 * X 3).totalDegree ≤ 2 := by
      simpa only [pow_one, Nat.cast_ofNat] using nat_monom_bound k 2 1 0 3
    have hs := totalDegree_sub (2 * X 0 * X 3 : Gen k) (X 3)
    dsimp [q2]
    simp only [totalDegree_X] at hs
    omega
  have hq3 : q3.totalDegree ≤ 2 := by
    have h1 : ((8 : Gen k) * X 0 * X 3).totalDegree ≤ 2 := by
      simpa only [pow_one, Nat.cast_ofNat] using nat_monom_bound k 8 1 0 3
    have h2 := totalDegree_mul (8 : Gen k) (X 3)
    have ha := totalDegree_add (-(8 * X 0 * X 3 : Gen k)) (8 * X 3)
    dsimp [q3]
    simp only [totalDegree_neg, totalDegree_X] at h2 ha
    have hc8 : ((8 : Gen k)).totalDegree = 0 := by
      rw [show (8 : Gen k) = C (8 : k) by rfl]
      simp
    omega
  have hrel0 : (rel k 0).totalDegree = 2 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_zero]
    simp [map_add]
  have hrel2 : (rel k 2).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_two]
    simp [map_add]
  have hrel3 : (rel k 3).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_three]
    simp [map_add]
  have hrel4 : (rel k 4).totalDegree = 4 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_four]
    simp [map_add]
  have hb0 : (q0 * rel k 0).totalDegree ≤ 5 := by
    have hm := totalDegree_mul q0 (rel k 0)
    omega
  have hb2 : (q2 * rel k 2).totalDegree ≤ 5 := by
    have hm := totalDegree_mul q2 (rel k 2)
    omega
  have hb3 : (q3 * rel k 3).totalDegree ≤ 5 := by
    have hm := totalDegree_mul q3 (rel k 3)
    omega
  have hb4 : ((16 : Gen k) * rel k 4).totalDegree ≤ 4 := by
    have hm := totalDegree_mul (16 : Gen k) (rel k 4)
    have hc16 : ((16 : Gen k)).totalDegree = 0 := by
      rw [show (16 : Gen k) = C (16 : k) by rfl]
      simp
    omega
  have hL : dp.degree (rel k 2) ⊔ dp.degree (rel k 4) =
      (single (0 : Fin 4) 3 + single 1 2 + single 3 1 : Exp) := by
    rw [dp_degree_rel_two, dp_degree_rel_four]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  have hLd : (single (0 : Fin 4) 3 + single 1 2 + single 3 1 : Exp).degree = 6 := by
    simp [map_add]
  have hq0eq :
      -4 * (a k)^2 * b k - 16 * (a k)^2 + 8 * a k * b k +
        a k * c k * d k + 32 * a k + b k * (c k)^2 -
        4 * b k + 4 * (c k)^2 - c k * d k - 16 = q0 := by
    dsimp [q0, a, b, c, d]
    ring
  have hq2eq : 2 * a k * d k - d k = q2 := by
    dsimp [q2, a, d]
  have hq3eq : -8 * a k * d k + 8 * d k = q3 := by
    dsimp [q3, a, d]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dp_sPolynomial_24]
    exact dp_pair_24 k
  · rw [hq0eq, hL]
    exact dp_lt_of_totalDegree_lt_exp k (by omega)
  · rw [hq2eq, hL]
    exact dp_lt_of_totalDegree_lt_exp k (by omega)
  · rw [hq3eq, hL]
    exact dp_lt_of_totalDegree_lt_exp k (by omega)
  · rw [hL]
    exact dp_lt_of_totalDegree_lt_exp k (by omega)

omit [CharZero k] in
theorem dp_sPolynomial_14 : dp.sPolynomial (rel k 1) (rel k 4) =
    ((a k)^3 * d k) * rel k 1 - (b k)^3 * rel k 4 := by
  have h1 : ((single (0 : Fin 4) 3 + single 3 1) -
      single 1 3 : Exp) = single 0 3 + single 3 1 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  have h2 : (single (1 : Fin 4) 3 -
      (single 0 3 + single 3 1) : Exp) = single 1 3 := by
    ext i
    fin_cases i <;> norm_num [Finsupp.sub_apply, Finsupp.add_apply]
  simp only [MonomialOrder.sPolynomial, dp_degree_rel_one, dp_degree_rel_four,
    dp_leadingCoeff_rel_one, dp_leadingCoeff_rel_four, h1, h2,
    MvPolynomial.monomial_single_add, ← MvPolynomial.X_pow_eq_monomial,
    pow_one, a, b, d]

private noncomputable def tailOne : Gen k := rel k 1 - (b k)^3
private noncomputable def tailFour : Gen k := rel k 4 - (a k)^3 * d k

omit [CharZero k] in
private theorem tailOne_eq : tailOne k =
    -8 * (b k)^2 - (d k)^2 + 16 * b k := by
  simp [tailOne, rel, b, d]
  ring

omit [CharZero k] in
private theorem tailFour_eq : tailFour k =
    4 * (a k)^2 * c k - (c k)^3 - 3 * (a k)^2 * d k -
      8 * a k * c k + 3 * a k * d k + 4 * c k - d k := by
  simp [tailFour, rel, a, c, d]
  ring

omit [CharZero k] in
private theorem tailOne_totalDegree : (tailOne k).totalDegree ≤ 2 := by
  rw [tailOne_eq]
  have h8 : ((-8 : Gen k) * (b k)^2).totalDegree ≤ 2 := by
    have hm := totalDegree_mul (-8 : Gen k) ((b k)^2)
    have hc : ((-8 : Gen k)).totalDegree = 0 := by
      have h8c : (8 : Gen k) = C (8 : k) := by rfl
      have hn : (-8 : Gen k) = C (-8 : k) := by rw [h8c, map_neg]
      simp [hn]
    change ((-8 : Gen k) * X 1 ^ 2).totalDegree ≤ 2
    simp only [b, totalDegree_X_pow] at hm
    omega
  have h16 : ((16 : Gen k) * b k).totalDegree ≤ 1 := by
    have hm := totalDegree_mul (16 : Gen k) (b k)
    simpa [b, show (16 : Gen k) = C (16 : k) by rfl] using hm
  have hs := totalDegree_sub ((-8 : Gen k) * (b k)^2) ((d k)^2)
  have ha := totalDegree_add ((-8 : Gen k) * (b k)^2 - (d k)^2) (16 * b k)
  simp only [b, d] at h8 h16 hs ha ⊢
  simp only [totalDegree_X_pow] at hs
  omega

omit [CharZero k] in
private theorem tailFour_totalDegree : (tailFour k).totalDegree ≤ 3 := by
  let q : Gen k := -(4 * X 0 ^ 2 * X 2) + 3 * X 0 ^ 2 * X 3 +
    8 * X 0 * X 2 - 3 * X 0 * X 3 + X 2 ^ 3 - 4 * X 2 + X 3
  have hq : q.totalDegree ≤ 3 :=
    Pcf.Examples.PaperP.PinchedGroebnerReduction.dp_pair_04_coeff_totalDegree k
  have heq : tailFour k = -q := by
    rw [tailFour_eq]
    dsimp [q, a, c, d]
    ring
  rw [heq, totalDegree_neg]
  exact hq

omit [CharZero k] in
private theorem dp_sPolynomial_14_tail : dp.sPolynomial (rel k 1) (rel k 4) =
    tailOne k * rel k 4 - tailFour k * rel k 1 := by
  rw [dp_sPolynomial_14]
  simp [tailOne, tailFour]
  ring

theorem dp_sPolynomial_14_standard :
    dp.sPolynomial (rel k 1) (rel k 4) =
      (rel k 1 - (b k)^3) * rel k 4 -
        (rel k 4 - (a k)^3 * d k) * rel k 1 ∧
    dp.degree ((rel k 1 - (b k)^3) * rel k 4) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 4)) ∧
    dp.degree ((rel k 4 - (a k)^3 * d k) * rel k 1) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 4)) := by
  have hrel1 : (rel k 1).totalDegree = 3 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_one]
    simp
  have hrel4 : (rel k 4).totalDegree = 4 := by
    rw [← dp_degree_totalDegree k, dp_degree_rel_four]
    simp [map_add]
  have hprod1 : (tailOne k * rel k 4).totalDegree ≤ 6 := by
    have hm := totalDegree_mul (tailOne k) (rel k 4)
    have ht := tailOne_totalDegree k
    omega
  have hprod4 : (tailFour k * rel k 1).totalDegree ≤ 6 := by
    have hm := totalDegree_mul (tailFour k) (rel k 1)
    have ht := tailFour_totalDegree k
    omega
  have hL : dp.degree (rel k 1) ⊔ dp.degree (rel k 4) =
      (single (0 : Fin 4) 3 + single 1 3 + single 3 1 : Exp) := by
    rw [dp_degree_rel_one, dp_degree_rel_four]
    ext i
    fin_cases i <;> norm_num [Finsupp.sup_apply, Finsupp.add_apply]
  have hLd : (single (0 : Fin 4) 3 + single 1 3 + single 3 1 : Exp).degree = 7 := by
    simp [map_add]
  refine ⟨?_, ?_, ?_⟩
  · exact dp_sPolynomial_14_tail k
  · change dp.degree (tailOne k * rel k 4) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 4))
    rw [hL, dp_lt_iff]
    left
    rw [dp_degree_totalDegree]
    omega
  · change dp.degree (tailFour k * rel k 1) ≺[dp]
      (dp.degree (rel k 1) ⊔ dp.degree (rel k 4))
    rw [hL, dp_lt_iff]
    left
    rw [dp_degree_totalDegree]
    omega

#print axioms dp_sPolynomial_01_standard
#print axioms dp_sPolynomial_02_standard
#print axioms dp_sPolynomial_03_standard
#print axioms dp_sPolynomial_04_standard
#print axioms dp_sPolynomial_12_standard
#print axioms dp_sPolynomial_13_standard
#print axioms dp_sPolynomial_14_standard
#print axioms dp_sPolynomial_23_standard
#print axioms dp_sPolynomial_24_standard
#print axioms dp_sPolynomial_34_standard

end Pcf.Examples.PaperP.PinchedGroebnerReduction
