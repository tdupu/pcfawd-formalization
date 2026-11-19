/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Algebra.Order.Monoid.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.WellFounded

/-!
# Degree reverse lexicographic order on four variables

This is the `dp` monomial order used by the Singular calculation in
`paper-p.tex`, Example `ex:pinched`. It compares total degree first;
among terms of equal degree, a smaller exponent in the last differing
variable gives the larger monomial. For four variables the complement
vector `degree x - x i`, read with reversed variable order, embeds this
order into Mathlib's graded lexicographic order. The embedding is
additive and injective, so the pulled-back order is a well-founded
monomial order.
-/

@[expose] public section

namespace Pcf.Examples.PaperP.PinchedDegreeReverseLex

open Finsupp
open scoped BigOperators
open scoped MonomialOrder

abbrev Exp := Fin 4 →₀ ℕ
abbrev RevExp := (Fin 4)ᵒᵈ →₀ ℕ

/-- Degree complements, indexed in reverse variable order. -/
noncomputable def compVec (x : Exp) : RevExp :=
  Finsupp.equivFunOnFinite.symm (fun i => x.degree - x (OrderDual.ofDual i))

noncomputable def key (x : Exp) : DegLex RevExp := toDegLex (compVec x)

theorem compVec_add (x y : Exp) : compVec (x + y) = compVec x + compVec y := by
  ext i
  simp [compVec, map_add]
  have hx := Finsupp.le_degree (OrderDual.ofDual i) x
  have hy := Finsupp.le_degree (OrderDual.ofDual i) y
  omega

theorem key_add (x y : Exp) : key (x + y) = key x + key y := by
  simp [key, compVec_add, toDegLex_add]

theorem compVec_degree (x : Exp) : (compVec x).degree = 3 * x.degree := by
  have hx : x.degree = x 0 + x 1 + x 2 + x 3 := by
    simpa [Fin.sum_univ_four] using Finsupp.degree_eq_sum x
  have hc : (compVec x).degree = ∑ i : Fin 4, (x.degree - x i) := by
    rw [Finsupp.degree_eq_sum]
    change (∑ i : Fin 4, compVec x i) = ∑ i : Fin 4, (x.degree - x i)
    rfl
  rw [hc, Fin.sum_univ_four]
  have h0 := Finsupp.le_degree (0 : Fin 4) x
  have h1 := Finsupp.le_degree (1 : Fin 4) x
  have h2 := Finsupp.le_degree (2 : Fin 4) x
  have h3 := Finsupp.le_degree (3 : Fin 4) x
  omega

theorem key_injective : Function.Injective key := by
  intro x y h
  have hc : compVec x = compVec y := by simpa [key] using congrArg ofDegLex h
  ext i
  have hi := congrArg (fun v : RevExp => v (OrderDual.toDual i)) hc
  simp [compVec] at hi
  have hd : x.degree = y.degree := by
    have := congrArg Finsupp.degree hc
    rw [compVec_degree, compVec_degree] at this
    omega
  have hx := Finsupp.le_degree i x
  have hy := Finsupp.le_degree i y
  omega

/-! The synonym carries the order transported from the graded lexicographic
order of the complemented exponents. -/

def Syn := Exp

noncomputable instance : AddCommMonoid Syn := inferInstanceAs (AddCommMonoid Exp)

noncomputable def synKey (x : Syn) : DegLex RevExp := key x

theorem synKey_add (x y : Syn) : synKey (x + y) = synKey x + synKey y :=
  key_add x y

theorem synKey_injective : Function.Injective synKey := key_injective

noncomputable instance : LinearOrder Syn := LinearOrder.lift' synKey synKey_injective

noncomputable instance : IsOrderedAddMonoid Syn :=
  Function.Injective.isOrderedAddMonoid synKey synKey_add (fun {_ _} => Iff.rfl)

noncomputable instance : WellFoundedLT Syn :=
  WellFounded.onFun (f := synKey) (wellFounded_lt :
    WellFounded ((· < ·) : DegLex RevExp → DegLex RevExp → Prop))

theorem eq_of_le_degree_eq {x y : Exp} (h : x ≤ y) (hd : x.degree = y.degree) : x = y := by
  have hsub : x + (y - x) = y := add_tsub_cancel_of_le h
  have hz : (y - x).degree = 0 := by
    have hdeg := congrArg Finsupp.degree hsub
    rw [map_add] at hdeg
    omega
  have hz' : y - x = 0 := (Finsupp.degree_eq_zero_iff (y - x)).mp hz
  simpa [hz'] using hsub

theorem key_mono : Monotone key := by
  intro x y h
  by_cases hxy : x = y
  · simp [hxy]
  have hdeg : x.degree < y.degree := by
    have hdle := Finsupp.degree_mono h
    exact lt_of_le_of_ne hdle (fun he => hxy (eq_of_le_degree_eq h he))
  change toDegLex (compVec x) ≤ toDegLex (compVec y)
  rw [Finsupp.DegLex.le_iff]
  left
  simp only [ofDegLex_toDegLex, compVec_degree]
  omega

/-- Singular's degree reverse lexicographic (`dp`) monomial order on
`a,b,c,d` in that variable order. -/
noncomputable def dp : MonomialOrder (Fin 4) where
  syn := Syn
  toSyn := { toEquiv := Equiv.refl _, map_add' := by intro x y; rfl }
  toSyn_monotone := by
    intro x y h
    exact key_mono h

private theorem compVec_lex_lt_iff (x y : Exp) (hd : x.degree = y.degree) :
    toLex (compVec x) < toLex (compVec y) ↔
      ∃ i : Fin 4, (∀ j : Fin 4, i < j → x j = y j) ∧ y i < x i := by
  rw [Finsupp.Lex.lt_iff]
  constructor
  · rintro ⟨i, hbefore, hlt⟩
    refine ⟨OrderDual.ofDual i, ?_, ?_⟩
    · intro j hij
      have hb := hbefore (OrderDual.toDual j) (by exact hij)
      simp [compVec] at hb
      have hx := Finsupp.le_degree j x
      have hy := Finsupp.le_degree j y
      omega
    · simp [compVec] at hlt
      have hx := Finsupp.le_degree (OrderDual.ofDual i) x
      have hy := Finsupp.le_degree (OrderDual.ofDual i) y
      omega
  · rintro ⟨i, hbefore, hlt⟩
    refine ⟨OrderDual.toDual i, ?_, ?_⟩
    · intro j hji
      have heq := hbefore (OrderDual.ofDual j) (by exact hji)
      simp [compVec, heq, hd]
    · simp [compVec]
      have hx := Finsupp.le_degree i x
      have hy := Finsupp.le_degree i y
      omega

/-- The concrete `dp` comparison rule: compare total degree, then at the
last variable where exponents differ, the smaller exponent wins. -/
theorem dp_lt_iff (x y : Exp) :
    x ≺[dp] y ↔ x.degree < y.degree ∨
      (x.degree = y.degree ∧
        ∃ i : Fin 4, (∀ j : Fin 4, i < j → x j = y j) ∧ y i < x i) := by
  change key x < key y ↔ _
  rw [Finsupp.DegLex.lt_iff]
  simp only [key, ofDegLex_toDegLex, compVec_degree]
  constructor
  · rintro (h | ⟨hd, hlex⟩)
    · exact Or.inl (by omega)
    · right
      have hd' : x.degree = y.degree := by omega
      exact ⟨hd', (compVec_lex_lt_iff x y hd').mp hlex⟩
  · rintro (h | ⟨hd, hlex⟩)
    · exact Or.inl (by omega)
    · right
      exact ⟨by omega, (compVec_lex_lt_iff x y hd).mpr hlex⟩

/-- The `dp` tie-breaker makes `bc` lead over `ad` in the first
pinched-ring relation. -/
theorem dp_ad_lt_bc :
    (single (0 : Fin 4) 1 + single 3 1 : Exp) ≺[dp]
      (single (1 : Fin 4) 1 + single 2 1 : Exp) := by
  rw [dp_lt_iff]
  right
  constructor
  · simp [map_add]
  · refine ⟨3, ?_, ?_⟩
    · intro j hj
      omega
    · simp

#print axioms dp
#print axioms dp_lt_iff
#print axioms dp_ad_lt_bc

end Pcf.Examples.PaperP.PinchedDegreeReverseLex
