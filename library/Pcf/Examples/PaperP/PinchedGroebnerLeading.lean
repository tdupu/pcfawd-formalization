/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.PinchedDegreeReverseLex
public import Pcf.Examples.PaperP.PinchedPresentation
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Leading terms of the five pinched-ring relations

Under the degree reverse lexicographic order used by Singular, the
first relation `bc - ad - 4c + d` has leading term `bc`. The tie
between `bc` and `ad` is the only nontrivial comparison in this
calculation; the other terms have total degree one.
The second relation has a unique term of total degree three.
The same total-degree argument applies to the other three cubic or
quartic leading terms.
-/

@[expose] public section

namespace Pcf.Examples.PaperP.PinchedGroebnerLeading

open MvPolynomial Finsupp
open scoped MonomialOrder
open Pcf.Examples.PaperP.PinchedDegreeReverseLex
open Pcf.Examples.PaperP.PinchedPresentation

universe u
variable (k : Type u) [Field k]

/-- The exponent selected by `dp` has the polynomial's total degree. -/
theorem dp_degree_totalDegree (f : MvPolynomial (Fin 4) k) :
    (dp.degree f).degree = f.totalDegree := by
  by_cases hf : f = 0
  · simp [hf, MonomialOrder.degree_zero, MvPolynomial.totalDegree]
  have hs : f.support.Nonempty := (MvPolynomial.support_nonempty).mpr hf
  have hw : f.totalDegree ∈ (Finsupp.degree : Exp → ℕ) '' (f.support : Set Exp) := by
    change f.support.sup Finsupp.degree ∈ (Finsupp.degree : Exp → ℕ) ''
      (f.support : Set Exp)
    exact Finset.sup_mem_of_nonempty (f := (Finsupp.degree : Exp → ℕ)) hs
  obtain ⟨d, hd, hdeq⟩ := hw
  have hlow : (dp.degree f).degree ≤ f.totalDegree :=
    MvPolynomial.le_totalDegree (dp.degree_mem_support hf)
  have hhigh : f.totalDegree ≤ (dp.degree f).degree := by
    by_contra hn
    have hlt : dp.degree f ≺[dp] d :=
      (dp_lt_iff _ _).mpr (Or.inl (by omega))
    have hdle : d ≼[dp] dp.degree f := dp.le_degree hd
    exact (not_lt_of_ge hdle) hlt
  omega

theorem dp_degree_lt_of_totalDegree_lt {f g : MvPolynomial (Fin 4) k}
    (h : f.totalDegree < g.totalDegree) : dp.degree f ≺[dp] dp.degree g := by
  rw [dp_lt_iff]
  left
  rwa [dp_degree_totalDegree, dp_degree_totalDegree]

variable [CharZero k]

private theorem single_lt_bc (i : Fin 4) :
    (single i 1 : Exp) ≺[dp] (single (1 : Fin 4) 1 + single 2 1 : Exp) := by
  rw [dp_lt_iff]
  left
  simp [map_add]

/-- The leading exponent of `bc - ad - 4c + d` is that of `bc`. -/
theorem dp_degree_rel_zero : dp.degree (rel k 0) =
    (single (1 : Fin 4) 1 + single 2 1 : Exp) := by
  let bc : Exp := single 1 1 + single 2 1
  have hbc : dp.degree ((X 1 * X 2 : MvPolynomial (Fin 4) k)) = bc := by
    rw [MonomialOrder.degree_mul (X_ne_zero _) (X_ne_zero _)]
    rw [MonomialOrder.degree_X, MonomialOrder.degree_X]
  have had : dp.degree ((X 0 * X 3 : MvPolynomial (Fin 4) k)) =
      (single 0 1 + single 3 1 : Exp) := by
    rw [MonomialOrder.degree_mul (X_ne_zero _) (X_ne_zero _)]
    rw [MonomialOrder.degree_X, MonomialOrder.degree_X]
  have h4c : dp.degree (((4 : MvPolynomial (Fin 4) k) * X 2)) = single 2 1 := by
    rw [MonomialOrder.degree_mul (by norm_num) (X_ne_zero _)]
    rw [show (4 : MvPolynomial (Fin 4) k) = C (4 : k) by rfl]
    simp [MonomialOrder.degree_C, MonomialOrder.degree_X]
  have hfirst : dp.degree ((X 1 * X 2 - X 0 * X 3 : MvPolynomial (Fin 4) k)) = bc := by
    rw [MonomialOrder.degree_sub_of_lt (by rw [had, hbc]; exact dp_ad_lt_bc)]
    exact hbc
  have hsecond : dp.degree ((X 1 * X 2 - X 0 * X 3 - 4 * X 2 :
      MvPolynomial (Fin 4) k)) = bc := by
    rw [MonomialOrder.degree_sub_of_lt (by rw [h4c, hfirst]; exact single_lt_bc 2)]
    exact hfirst
  change dp.degree ((X 1 * X 2 - X 0 * X 3 - 4 * X 2 + X 3 :
    MvPolynomial (Fin 4) k)) = bc
  rw [MonomialOrder.degree_add_of_lt
    (by rw [MonomialOrder.degree_X, hsecond]; exact single_lt_bc 3)]
  exact hsecond

/-- The leading coefficient of the first relation is one. -/
theorem dp_leadingCoeff_rel_zero : dp.leadingCoeff (rel k 0) = 1 := by
  have h1 : dp.degree ((X 0 * X 3 : MvPolynomial (Fin 4) k)) ≺[dp]
      dp.degree ((X 1 * X 2 : MvPolynomial (Fin 4) k)) := by
    rw [MonomialOrder.degree_mul (X_ne_zero _) (X_ne_zero _),
      MonomialOrder.degree_mul (X_ne_zero _) (X_ne_zero _)]
    simp only [MonomialOrder.degree_X]
    exact dp_ad_lt_bc
  have h2 : dp.degree ((4 : MvPolynomial (Fin 4) k) * X 2) ≺[dp]
      dp.degree ((X 1 * X 2 - X 0 * X 3 : MvPolynomial (Fin 4) k)) := by
    rw [MonomialOrder.degree_sub_of_lt h1,
      MonomialOrder.degree_mul (by norm_num) (X_ne_zero _),
      MonomialOrder.degree_mul (X_ne_zero _) (X_ne_zero _)]
    rw [show (4 : MvPolynomial (Fin 4) k) = C (4 : k) by rfl]
    simp only [MonomialOrder.degree_C, MonomialOrder.degree_X, zero_add]
    exact single_lt_bc 2
  have h3 : dp.degree (X 3 : MvPolynomial (Fin 4) k) ≺[dp]
      dp.degree ((X 1 * X 2 - X 0 * X 3 - 4 * X 2 :
        MvPolynomial (Fin 4) k)) := by
    rw [MonomialOrder.degree_sub_of_lt h2,
      MonomialOrder.degree_sub_of_lt h1,
      MonomialOrder.degree_mul (X_ne_zero _) (X_ne_zero _)]
    simp only [MonomialOrder.degree_X]
    exact single_lt_bc 3
  change dp.leadingCoeff ((X 1 * X 2 - X 0 * X 3 - 4 * X 2 + X 3 :
    MvPolynomial (Fin 4) k)) = 1
  rw [MonomialOrder.leadingCoeff_add_of_lt h3,
    MonomialOrder.leadingCoeff_sub_of_lt h2,
    MonomialOrder.leadingCoeff_sub_of_lt h1]
  rw [MonomialOrder.leadingCoeff_mul]
  simp

/-- The first relation has leading term `bc` in `dp` order. -/
theorem dp_leadingTerm_rel_zero : dp.leadingTerm (rel k 0) =
    monomial (single (1 : Fin 4) 1 + single 2 1) (1 : k) := by
  simp [MonomialOrder.leadingTerm, dp_degree_rel_zero, dp_leadingCoeff_rel_zero]

omit [CharZero k] in
private theorem rel_one_degree_and_coeff :
    dp.degree (rel k 1) = single (1 : Fin 4) 3 ∧
      dp.leadingCoeff (rel k 1) = 1 := by
  let p : MvPolynomial (Fin 4) k := X 1 ^ 3
  let q : MvPolynomial (Fin 4) k := -8 * X 1 ^ 2 - X 3 ^ 2 + 16 * X 1
  have hq1 : ((-8 : MvPolynomial (Fin 4) k) * X 1 ^ 2).totalDegree ≤ 2 := by
    calc
      _ ≤ (-8 : MvPolynomial (Fin 4) k).totalDegree +
          (X 1 ^ 2 : MvPolynomial (Fin 4) k).totalDegree := totalDegree_mul _ _
      _ = 2 := by
        have h8 : (8 : MvPolynomial (Fin 4) k) = C (8 : k) := by rfl
        have hn : (-8 : MvPolynomial (Fin 4) k) = C (-8 : k) := by
          rw [h8, map_neg]
        simp [hn]
  have hq3 : ((16 : MvPolynomial (Fin 4) k) * X 1).totalDegree ≤ 1 := by
    calc
      _ ≤ (16 : MvPolynomial (Fin 4) k).totalDegree +
          (X 1 : MvPolynomial (Fin 4) k).totalDegree := totalDegree_mul _ _
      _ = 1 := by
        simp [show (16 : MvPolynomial (Fin 4) k) = C (16 : k) by rfl]
  have hq : q.totalDegree ≤ 2 := by
    have hs := totalDegree_sub ((-8 : MvPolynomial (Fin 4) k) * X 1 ^ 2) (X 3 ^ 2)
    have ha := totalDegree_add
      (((-8 : MvPolynomial (Fin 4) k) * X 1 ^ 2) - X 3 ^ 2) (16 * X 1)
    dsimp [q]
    simp only [totalDegree_X_pow] at hs
    omega
  have hp : p.totalDegree = 3 := by simp [p]
  have hlt : dp.degree q ≺[dp] dp.degree p :=
    dp_degree_lt_of_totalDegree_lt k (by omega)
  have heq : rel k 1 = p + q := by simp [rel, p, q]; ring
  constructor
  · rw [heq, MonomialOrder.degree_add_of_lt hlt]
    simp [p, MonomialOrder.degree_pow, MonomialOrder.degree_X]
  · rw [heq, MonomialOrder.leadingCoeff_add_of_lt hlt]
    simp [p, MonomialOrder.leadingCoeff_pow]

omit [CharZero k] in
/-- The second relation has leading monomial `b³` in `dp` order. -/
theorem dp_degree_rel_one : dp.degree (rel k 1) = single (1 : Fin 4) 3 :=
  (rel_one_degree_and_coeff k).1

omit [CharZero k] in
theorem dp_leadingCoeff_rel_one : dp.leadingCoeff (rel k 1) = 1 :=
  (rel_one_degree_and_coeff k).2

omit [CharZero k] in
theorem dp_leadingTerm_rel_one : dp.leadingTerm (rel k 1) =
    monomial (single (1 : Fin 4) 3) (1 : k) := by
  simp [MonomialOrder.leadingTerm, dp_degree_rel_one, dp_leadingCoeff_rel_one]

omit [CharZero k] in
private theorem rel_two_degree_and_coeff :
    dp.degree (rel k 2) = single (0 : Fin 4) 1 + single 1 2 ∧
      dp.leadingCoeff (rel k 2) = 1 := by
  let p : MvPolynomial (Fin 4) k := X 0 * X 1 ^ 2
  let q : MvPolynomial (Fin 4) k := -4 * X 0 * X 1 - X 1 ^ 2 - X 2 * X 3 + 4 * X 1
  have h4 : (-4 : MvPolynomial (Fin 4) k).totalDegree = 0 := by
    have hconst : (4 : MvPolynomial (Fin 4) k) = C (4 : k) := by rfl
    have hneg : (-4 : MvPolynomial (Fin 4) k) = C (-4 : k) := by rw [hconst, map_neg]
    simp [hneg]
  have hq1 : ((-4 : MvPolynomial (Fin 4) k) * X 0 * X 1).totalDegree ≤ 2 := by
    have h1 := totalDegree_mul (-4 : MvPolynomial (Fin 4) k) (X 0)
    have h2 := totalDegree_mul ((-4 : MvPolynomial (Fin 4) k) * X 0) (X 1)
    simp only [h4, totalDegree_X] at h1 h2
    omega
  have hq3 : ((X 2 * X 3 : MvPolynomial (Fin 4) k)).totalDegree ≤ 2 := by
    simpa using totalDegree_mul (X 2 : MvPolynomial (Fin 4) k) (X 3)
  have hq4 : ((4 : MvPolynomial (Fin 4) k) * X 1).totalDegree ≤ 1 := by
    have h1 := totalDegree_mul (4 : MvPolynomial (Fin 4) k) (X 1)
    simpa [show (4 : MvPolynomial (Fin 4) k) = C (4 : k) by rfl] using h1
  have hq : q.totalDegree ≤ 2 := by
    have hs1 := totalDegree_sub ((-4 : MvPolynomial (Fin 4) k) * X 0 * X 1) (X 1 ^ 2)
    have hs2 := totalDegree_sub
      (((-4 : MvPolynomial (Fin 4) k) * X 0 * X 1) - X 1 ^ 2) (X 2 * X 3)
    have ha := totalDegree_add
      ((((-4 : MvPolynomial (Fin 4) k) * X 0 * X 1) - X 1 ^ 2) - X 2 * X 3)
      (4 * X 1)
    dsimp [q]
    simp only [totalDegree_X_pow] at hs1
    omega
  have hp : p.totalDegree = 3 := by
    simp [p, totalDegree_mul_of_isDomain (X_ne_zero _) (pow_ne_zero _ (X_ne_zero _))]
  have hlt : dp.degree q ≺[dp] dp.degree p :=
    dp_degree_lt_of_totalDegree_lt k (by omega)
  have heq : rel k 2 = p + q := by simp [rel, p, q]; ring
  constructor
  · rw [heq, MonomialOrder.degree_add_of_lt hlt]
    simp [p, MonomialOrder.degree_mul (X_ne_zero _) (pow_ne_zero _ (X_ne_zero _)),
      MonomialOrder.degree_pow, MonomialOrder.degree_X]
  · rw [heq, MonomialOrder.leadingCoeff_add_of_lt hlt]
    simp [p, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_pow]

omit [CharZero k] in
theorem dp_degree_rel_two : dp.degree (rel k 2) =
    single (0 : Fin 4) 1 + single 1 2 := (rel_two_degree_and_coeff k).1

omit [CharZero k] in
theorem dp_leadingCoeff_rel_two : dp.leadingCoeff (rel k 2) = 1 :=
  (rel_two_degree_and_coeff k).2

omit [CharZero k] in
theorem dp_leadingTerm_rel_two : dp.leadingTerm (rel k 2) =
    monomial (single (0 : Fin 4) 1 + single 1 2) (1 : k) := by
  simp [MonomialOrder.leadingTerm, dp_degree_rel_two, dp_leadingCoeff_rel_two]

omit [CharZero k] in
private theorem rel_three_degree_and_coeff :
    dp.degree (rel k 3) = single (0 : Fin 4) 2 + single 1 1 ∧
      dp.leadingCoeff (rel k 3) = 1 := by
  let p : MvPolynomial (Fin 4) k := X 0 ^ 2 * X 1
  let q : MvPolynomial (Fin 4) k := -2 * X 0 * X 1 - X 2 ^ 2 + X 1
  have h2 : (-2 : MvPolynomial (Fin 4) k).totalDegree = 0 := by
    have hconst : (2 : MvPolynomial (Fin 4) k) = C (2 : k) := by rfl
    have hneg : (-2 : MvPolynomial (Fin 4) k) = C (-2 : k) := by rw [hconst, map_neg]
    simp [hneg]
  have hq1 : ((-2 : MvPolynomial (Fin 4) k) * X 0 * X 1).totalDegree ≤ 2 := by
    have h1 := totalDegree_mul (-2 : MvPolynomial (Fin 4) k) (X 0)
    have h2' := totalDegree_mul ((-2 : MvPolynomial (Fin 4) k) * X 0) (X 1)
    simp only [h2, totalDegree_X] at h1 h2'
    omega
  have hq : q.totalDegree ≤ 2 := by
    have hs := totalDegree_sub ((-2 : MvPolynomial (Fin 4) k) * X 0 * X 1) (X 2 ^ 2)
    have ha := totalDegree_add
      (((-2 : MvPolynomial (Fin 4) k) * X 0 * X 1) - X 2 ^ 2) (X 1)
    dsimp [q]
    simp only [totalDegree_X_pow, totalDegree_X] at hs ha
    omega
  have hp : p.totalDegree = 3 := by
    simp [p, totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _)) (X_ne_zero _)]
  have hlt : dp.degree q ≺[dp] dp.degree p :=
    dp_degree_lt_of_totalDegree_lt k (by omega)
  have heq : rel k 3 = p + q := by simp [rel, p, q]; ring
  constructor
  · rw [heq, MonomialOrder.degree_add_of_lt hlt]
    simp [p, MonomialOrder.degree_mul (pow_ne_zero _ (X_ne_zero _)) (X_ne_zero _),
      MonomialOrder.degree_pow, MonomialOrder.degree_X]
  · rw [heq, MonomialOrder.leadingCoeff_add_of_lt hlt]
    simp [p, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_pow]

omit [CharZero k] in
theorem dp_degree_rel_three : dp.degree (rel k 3) =
    single (0 : Fin 4) 2 + single 1 1 := (rel_three_degree_and_coeff k).1

omit [CharZero k] in
theorem dp_leadingCoeff_rel_three : dp.leadingCoeff (rel k 3) = 1 :=
  (rel_three_degree_and_coeff k).2

omit [CharZero k] in
theorem dp_leadingTerm_rel_three : dp.leadingTerm (rel k 3) =
    monomial (single (0 : Fin 4) 2 + single 1 1) (1 : k) := by
  simp [MonomialOrder.leadingTerm, dp_degree_rel_three, dp_leadingCoeff_rel_three]

omit [CharZero k] in
private theorem nat_monom_degree_bound (n e : ℕ) (i j : Fin 4) :
    ((n : MvPolynomial (Fin 4) k) * X i ^ e * X j).totalDegree ≤ e + 1 := by
  have hconst : ((n : MvPolynomial (Fin 4) k)).totalDegree = 0 := by
    simpa using (totalDegree_C (n : k) :
      (C (n : k) : MvPolynomial (Fin 4) k).totalDegree = 0)
  have h1 := totalDegree_mul (n : MvPolynomial (Fin 4) k) (X i ^ e)
  have h2 := totalDegree_mul ((n : MvPolynomial (Fin 4) k) * X i ^ e) (X j)
  simp only [hconst, totalDegree_X_pow, totalDegree_X] at h1 h2
  omega

omit [CharZero k] in
private theorem rel_four_degree_and_coeff :
    dp.degree (rel k 4) = single (0 : Fin 4) 3 + single 3 1 ∧
      dp.leadingCoeff (rel k 4) = 1 := by
  let p : MvPolynomial (Fin 4) k := X 0 ^ 3 * X 3
  let q : MvPolynomial (Fin 4) k :=
    4 * X 0 ^ 2 * X 2 - X 2 ^ 3 - 3 * X 0 ^ 2 * X 3 - 8 * X 0 * X 2 +
      3 * X 0 * X 3 + 4 * X 2 - X 3
  have h1 : ((4 : MvPolynomial (Fin 4) k) * X 0 ^ 2 * X 2).totalDegree ≤ 3 := by
    simpa using nat_monom_degree_bound k 4 2 0 2
  have h3 : ((3 : MvPolynomial (Fin 4) k) * X 0 ^ 2 * X 3).totalDegree ≤ 3 := by
    simpa using nat_monom_degree_bound k 3 2 0 3
  have h4 : ((8 : MvPolynomial (Fin 4) k) * X 0 * X 2).totalDegree ≤ 2 := by
    simpa using nat_monom_degree_bound k 8 1 0 2
  have h5 : ((3 : MvPolynomial (Fin 4) k) * X 0 * X 3).totalDegree ≤ 2 := by
    simpa using nat_monom_degree_bound k 3 1 0 3
  have h6 : ((4 : MvPolynomial (Fin 4) k) * X 2).totalDegree ≤ 1 := by
    have h := totalDegree_mul (4 : MvPolynomial (Fin 4) k) (X 2)
    simpa [show (4 : MvPolynomial (Fin 4) k) = C (4 : k) by rfl] using h
  have hq : q.totalDegree ≤ 3 := by
    have hs1 := totalDegree_sub
      ((4 : MvPolynomial (Fin 4) k) * X 0 ^ 2 * X 2) (X 2 ^ 3)
    have hs2 := totalDegree_sub
      (((4 : MvPolynomial (Fin 4) k) * X 0 ^ 2 * X 2) - X 2 ^ 3)
      (3 * X 0 ^ 2 * X 3)
    have hs3 := totalDegree_sub
      ((((4 : MvPolynomial (Fin 4) k) * X 0 ^ 2 * X 2) - X 2 ^ 3) -
        3 * X 0 ^ 2 * X 3) (8 * X 0 * X 2)
    have ha1 := totalDegree_add
      (((((4 : MvPolynomial (Fin 4) k) * X 0 ^ 2 * X 2) - X 2 ^ 3) -
        3 * X 0 ^ 2 * X 3) - 8 * X 0 * X 2) (3 * X 0 * X 3)
    have ha2 := totalDegree_add
      ((((((4 : MvPolynomial (Fin 4) k) * X 0 ^ 2 * X 2) - X 2 ^ 3) -
        3 * X 0 ^ 2 * X 3) - 8 * X 0 * X 2) + 3 * X 0 * X 3) (4 * X 2)
    have hs4 := totalDegree_sub
      (((((((4 : MvPolynomial (Fin 4) k) * X 0 ^ 2 * X 2) - X 2 ^ 3) -
        3 * X 0 ^ 2 * X 3) - 8 * X 0 * X 2) + 3 * X 0 * X 3) + 4 * X 2) (X 3)
    dsimp [q]
    simp only [totalDegree_X_pow, totalDegree_X] at hs1 hs4
    omega
  have hp : p.totalDegree = 4 := by
    simp [p, totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _)) (X_ne_zero _)]
  have hlt : dp.degree q ≺[dp] dp.degree p :=
    dp_degree_lt_of_totalDegree_lt k (by omega)
  have heq : rel k 4 = p + q := by simp [rel, p, q]; ring
  constructor
  · rw [heq, MonomialOrder.degree_add_of_lt hlt]
    simp [p, MonomialOrder.degree_mul (pow_ne_zero _ (X_ne_zero _)) (X_ne_zero _),
      MonomialOrder.degree_pow, MonomialOrder.degree_X]
  · rw [heq, MonomialOrder.leadingCoeff_add_of_lt hlt]
    simp [p, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_pow]

omit [CharZero k] in
theorem dp_degree_rel_four : dp.degree (rel k 4) =
    single (0 : Fin 4) 3 + single 3 1 := (rel_four_degree_and_coeff k).1

omit [CharZero k] in
theorem dp_leadingCoeff_rel_four : dp.leadingCoeff (rel k 4) = 1 :=
  (rel_four_degree_and_coeff k).2

omit [CharZero k] in
theorem dp_leadingTerm_rel_four : dp.leadingTerm (rel k 4) =
    monomial (single (0 : Fin 4) 3 + single 3 1) (1 : k) := by
  simp [MonomialOrder.leadingTerm, dp_degree_rel_four, dp_leadingCoeff_rel_four]

#print axioms dp_leadingTerm_rel_zero
#print axioms dp_leadingTerm_rel_one
#print axioms dp_leadingTerm_rel_two
#print axioms dp_leadingTerm_rel_three
#print axioms dp_leadingTerm_rel_four
#print axioms dp_degree_totalDegree

end Pcf.Examples.PaperP.PinchedGroebnerLeading
