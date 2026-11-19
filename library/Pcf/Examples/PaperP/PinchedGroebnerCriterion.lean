/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.PinchedGroebnerLeading
public import Mathlib.RingTheory.MvPolynomial.Groebner

/-!
# Gröbner-basis property and division for the pinched-ring calculation

This module states the leading-monomial divisibility property needed for the
Gröbner-basis claim in `paper-p.tex`, example `ex:pinched`. It proves that this
property is equivalent to a degree-bounded representation of every ideal
element, assuming the generators have invertible leading coefficients.
The implication from bounded critical-pair reductions to this property is
proved in `PinchedGroebnerDescent`.
-/

@[expose] public section

namespace Pcf.Examples.PaperP.PinchedGroebnerCriterion

open MvPolynomial Finsupp
open scoped MonomialOrder

universe u v w
variable {σ : Type u} {ι : Type v} {k : Type w} [Field k]

/-- Every nonzero ideal element has leading monomial divisible by a leading
monomial of a generator. The order on exponents is pointwise divisibility,
not the total monomial order. -/
def IsGroebnerBasis (m : MonomialOrder σ) (b : ι → MvPolynomial σ k) : Prop :=
  ∀ f ∈ Ideal.span (Set.range b), f ≠ 0 → ∃ i, m.degree (b i) ≤ m.degree f

/-- Mathlib's division remainder is zero on an ideal element when the basis
has the leading-monomial divisibility property. -/
theorem bounded_representation_of_isGroebnerBasis
    {m : MonomialOrder σ} {b : ι → MvPolynomial σ k}
    (hB : ∀ i, IsUnit (m.leadingCoeff (b i)))
    (hGB : IsGroebnerBasis m b)
    {f : MvPolynomial σ k} (hf : f ∈ Ideal.span (Set.range b)) :
    ∃ g : ι →₀ MvPolynomial σ k,
      f = Finsupp.linearCombination _ b g ∧
        ∀ i, m.degree (b i * g i) ≼[m] m.degree f := by
  obtain ⟨g, r, hfr, hdeg, hr⟩ := m.div hB f
  have hlin : Finsupp.linearCombination _ b g ∈ Ideal.span (Set.range b) := by
    apply (Finsupp.mem_ideal_span_range_iff_exists_finsupp).2
    refine ⟨g, ?_⟩
    rfl
  have hrmem : r ∈ Ideal.span (Set.range b) := by
    have hs := sub_mem hf hlin
    rwa [hfr, add_sub_cancel_left] at hs
  have hr0 : r = 0 := by
    by_contra h
    obtain ⟨i, hi⟩ := hGB r hrmem h
    exact hr (m.degree r) (m.degree_mem_support h) i hi
  exact ⟨g, by simpa [hr0] using hfr, hdeg⟩

/-- A bounded representation of every ideal element implies the
leading-monomial divisibility property. -/
theorem isGroebnerBasis_of_bounded_representation
    {m : MonomialOrder σ} {b : ι → MvPolynomial σ k}
    (hB : ∀ i, b i ≠ 0)
    (h : ∀ f ∈ Ideal.span (Set.range b),
      ∃ g : ι →₀ MvPolynomial σ k,
        f = Finsupp.linearCombination _ b g ∧
          ∀ i, m.degree (b i * g i) ≼[m] m.degree f) :
    IsGroebnerBasis m b := by
  intro f hf hf0
  obtain ⟨g, hfg, hdeg⟩ := h f hf
  have hg0 : g ≠ 0 := by
    intro hz
    exact hf0 (by simpa [hz] using hfg)
  have hs : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg0
  have hsum : m.toSyn (m.degree f) ≤
      g.support.sup (fun i => m.toSyn (m.degree (b i * g i))) := by
    rw [hfg, Finsupp.linearCombination_apply]
    simpa only [Finsupp.sum, smul_eq_mul, mul_comm] using
      (m.degree_sum_le (s := g.support) (f := fun i => b i * g i))
  have hsup : g.support.sup (fun i => m.toSyn (m.degree (b i * g i))) =
      m.toSyn (m.degree f) := by
    apply le_antisymm
    · exact Finset.sup_le (fun i hi => hdeg i)
    · exact hsum
  have hmax : g.support.sup (fun i => m.toSyn (m.degree (b i * g i))) ∈
      (fun i => m.toSyn (m.degree (b i * g i))) '' (g.support : Set ι) := by
    exact Finset.sup_mem_of_nonempty hs
  obtain ⟨i, hi, hieq⟩ := hmax
  have hprod : m.degree (b i * g i) = m.degree f := by
    apply m.toSyn.injective
    exact hieq.trans hsup
  have hbi : b i ≠ 0 := hB i
  have hgi : g i ≠ 0 := Finsupp.mem_support_iff.mp hi
  refine ⟨i, ?_⟩
  rw [m.degree_mul hbi hgi] at hprod
  rw [Finsupp.le_iff]
  intro j
  have hj := congrArg (fun e : σ →₀ ℕ => e j) hprod
  simp only [Finsupp.add_apply] at hj
  omega

/-- A representation of `f` whose terms all lie below a strict monomial
bound. This is the format needed for Buchberger's critical-pair argument. -/
def IsStandardBelow (m : MonomialOrder σ) (b : ι → MvPolynomial σ k)
    (f : MvPolynomial σ k) (d : σ →₀ ℕ) : Prop :=
  ∃ g : ι →₀ MvPolynomial σ k,
    f = Finsupp.linearCombination _ b g ∧
      ∀ i, m.degree (b i * g i) ≺[m] d

theorem isStandardBelow_single {m : MonomialOrder σ}
    {b : ι → MvPolynomial σ k} {i : ι} {q : MvPolynomial σ k}
    {d : σ →₀ ℕ} (h : m.degree (q * b i) ≺[m] d) :
    IsStandardBelow m b (q * b i) d := by
  refine ⟨Finsupp.single i q, ?_, ?_⟩
  · simp [Finsupp.linearCombination_single, smul_eq_mul]
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Finsupp.single_eq_same, mul_comm] using h
    · simp only [Finsupp.single_eq_of_ne hji, mul_zero, MonomialOrder.degree_zero]
      have hz : m.toSyn (0 : σ →₀ ℕ) ≤ m.toSyn (m.degree (q * b i)) := by
        rw [map_zero, ← m.bot_eq_zero]
        exact bot_le
      exact lt_of_le_of_lt hz h

theorem isStandardBelow_add {m : MonomialOrder σ}
    {b : ι → MvPolynomial σ k} {f₁ f₂ : MvPolynomial σ k}
    {d : σ →₀ ℕ} (h₁ : IsStandardBelow m b f₁ d)
    (h₂ : IsStandardBelow m b f₂ d) :
    IsStandardBelow m b (f₁ + f₂) d := by
  obtain ⟨g₁, h₁eq, h₁lt⟩ := h₁
  obtain ⟨g₂, h₂eq, h₂lt⟩ := h₂
  refine ⟨g₁ + g₂, ?_, ?_⟩
  · rw [h₁eq, h₂eq, map_add]
  · intro i
    simp only [Finsupp.coe_add, Pi.add_apply, mul_add]
    exact lt_of_le_of_lt m.degree_add_le
      (sup_lt_iff.mpr ⟨h₁lt i, h₂lt i⟩)

theorem isStandardBelow_neg {m : MonomialOrder σ}
    {b : ι → MvPolynomial σ k} {f : MvPolynomial σ k}
    {d : σ →₀ ℕ} (h : IsStandardBelow m b f d) :
    IsStandardBelow m b (-f) d := by
  obtain ⟨g, heq, hlt⟩ := h
  refine ⟨-g, ?_, ?_⟩
  · rw [heq, map_neg]
  · intro i
    simpa only [Finsupp.coe_neg, Pi.neg_apply, mul_neg, m.degree_neg] using hlt i

/-- A degree-bounded standard representation remains bounded after
multiplication by an arbitrary polynomial, with the expected shifted bound. -/
theorem isStandardBelow_mul {m : MonomialOrder σ}
    {b : ι → MvPolynomial σ k} {f q : MvPolynomial σ k}
    {d : σ →₀ ℕ} (h : IsStandardBelow m b f d) :
    IsStandardBelow m b (q * f) (m.degree q + d) := by
  obtain ⟨g, heq, hlt⟩ := h
  refine ⟨q • g, ?_, ?_⟩
  · rw [heq, map_smul, smul_eq_mul]
  · intro i
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hrewrite : b i * (q * g i) = q * (b i * g i) := by ring
    rw [hrewrite]
    have hle : m.degree (q * (b i * g i)) ≼[m]
        m.degree q + m.degree (b i * g i) := m.degree_mul_le
    apply lt_of_le_of_lt hle
    simpa only [map_add, add_comm] using
      (add_lt_add_left (hlt i) (m.toSyn (m.degree q)))

theorem isStandardBelow_zero {m : MonomialOrder σ}
    {b : ι → MvPolynomial σ k} {d : σ →₀ ℕ}
    (hd : (0 : σ →₀ ℕ) ≺[m] d) :
    IsStandardBelow m b 0 d := by
  refine ⟨0, by simp, ?_⟩
  intro i
  simpa [MonomialOrder.degree_zero] using hd

/-- A finite sum of standard representations below the same positive
bound remains a standard representation below that bound. -/
theorem isStandardBelow_sum {m : MonomialOrder σ}
    {b : ι → MvPolynomial σ k} {d : σ →₀ ℕ}
    {α : Type*} {s : Finset α} {f : α → MvPolynomial σ k}
    (hd : (0 : σ →₀ ℕ) ≺[m] d)
    (h : ∀ a ∈ s, IsStandardBelow m b (f a) d) :
    IsStandardBelow m b (∑ a ∈ s, f a) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isStandardBelow_zero (b := b) hd)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isStandardBelow_add (h a (by simp))
      (ih (fun x hx => h x (by simp [hx])))

/-- The polynomial represented by strictly lower terms also has degree
strictly below a positive monomial bound. -/
theorem degree_lt_of_isStandardBelow {m : MonomialOrder σ}
    {b : ι → MvPolynomial σ k} {f : MvPolynomial σ k}
    {d : σ →₀ ℕ} (hd : (0 : σ →₀ ℕ) ≺[m] d)
    (h : IsStandardBelow m b f d) : m.degree f ≺[m] d := by
  obtain ⟨g, heq, hlt⟩ := h
  have hbot : (⊥ : m.syn) < m.toSyn d := by
    simpa only [map_zero, m.bot_eq_zero] using hd
  rw [heq, Finsupp.linearCombination_apply]
  apply lt_of_le_of_lt (m.degree_sum_le)
  apply (Finset.sup_lt_iff hbot).2
  intro i hi
  simpa only [Finsupp.sum, smul_eq_mul, mul_comm] using hlt i

open Pcf.Examples.PaperP.PinchedDegreeReverseLex
open Pcf.Examples.PaperP.PinchedGroebnerLeading
open Pcf.Examples.PaperP.PinchedPresentation

variable (k : Type w) [Field k] [CharZero k]

/-- The five displayed relations are monic for Singular's `dp` order. -/
theorem dp_rel_monic (i : Fin 5) : dp.leadingCoeff (rel k i) = 1 := by
  fin_cases i
  · exact dp_leadingCoeff_rel_zero k
  · exact dp_leadingCoeff_rel_one k
  · exact dp_leadingCoeff_rel_two k
  · exact dp_leadingCoeff_rel_three k
  · exact dp_leadingCoeff_rel_four k

theorem dp_rel_ne_zero (i : Fin 5) : rel k i ≠ 0 := by
  intro hz
  have h := dp_rel_monic k i
  rw [hz, MonomialOrder.leadingCoeff_zero] at h
  exact one_ne_zero h.symm

/-- The manuscript's `dp` Gröbner-basis claim is equivalent to bounded
representations for every element of the displayed relation ideal. This
statement does not assert that either side holds. -/
theorem dp_rel_isGroebnerBasis_iff_bounded_representation :
    IsGroebnerBasis dp (rel k) ↔
      ∀ f ∈ relIdeal k,
        ∃ g : Fin 5 →₀ MvPolynomial (Fin 4) k,
          f = Finsupp.linearCombination _ (rel k) g ∧
            ∀ i, dp.degree (rel k i * g i) ≼[dp] dp.degree f := by
  constructor
  · intro h f hf
    exact bounded_representation_of_isGroebnerBasis
      (fun i => by rw [dp_rel_monic k i]; exact isUnit_one) h hf
  · intro h
    exact isGroebnerBasis_of_bounded_representation (dp_rel_ne_zero k)
      (fun f hf => h f hf)

#print axioms bounded_representation_of_isGroebnerBasis
#print axioms isGroebnerBasis_of_bounded_representation
#print axioms dp_rel_isGroebnerBasis_iff_bounded_representation

end Pcf.Examples.PaperP.PinchedGroebnerCriterion
