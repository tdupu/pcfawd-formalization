/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.PinchedGroebnerCertificates

/-!
# Monomial terms in pinched-ring ideal representations

These lemmas expand a finite linear combination of the five relations into
monomial multiples and control its largest term. They prepare the
well-founded descent needed for the `dp` Gröbner-basis claim in
`paper-p.tex`, example `ex:pinched`.
-/

@[expose] public section

namespace Pcf.Examples.PaperP.PinchedGroebnerDescent

open MvPolynomial Finsupp
open scoped MonomialOrder
open Pcf.Examples.PaperP.PinchedPresentation
open Pcf.Examples.PaperP.PinchedDegreeReverseLex
open Pcf.Examples.PaperP.PinchedGroebnerCriterion
open Pcf.Examples.PaperP.PinchedGroebnerCertificates

universe u
variable (k : Type u) [Field k] [CharZero k]

abbrev Gen := MvPolynomial (Fin 4) k

/-- The finite set of nonzero monomial coefficients in a representation. -/
noncomputable def terms (g : Fin 5 →₀ Gen k) : Finset (Σ _ : Fin 5, Exp) :=
  Finset.univ.sigma (fun i => (g i).support)

omit [CharZero k] in
theorem linearCombination_as_sum_terms (g : Fin 5 →₀ Gen k) :
    Finsupp.linearCombination (Gen k) (rel k) g =
      ∑ p ∈ terms k g,
        monomial p.2 ((g p.1).coeff p.2) * rel k p.1 := by
  classical
  simp only [terms, Finset.sum_sigma]
  rw [Finsupp.linearCombination_apply]
  rw [g.sum_fintype (fun i gi => gi • rel k i) (by simp)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_eq_mul, ← Finset.sum_mul]
  exact congrArg (fun p : Gen k => p * rel k i) (MvPolynomial.as_sum (g i))

omit [CharZero k] in
theorem coeff_ne_zero_of_mem_terms (g : Fin 5 →₀ Gen k)
    {p : Σ _ : Fin 5, Exp} (hp : p ∈ terms k g) :
    (g p.1).coeff p.2 ≠ 0 := by
  have hp2 : p.2 ∈ (g p.1).support := (Finset.mem_sigma.mp hp).2
  exact MvPolynomial.mem_support_iff.mp hp2

/-- A monomial term cannot exceed the degree of its full generator product. -/
theorem term_degree_le_product (g : Fin 5 →₀ Gen k)
    {p : Σ _ : Fin 5, Exp} (hp : p ∈ terms k g) :
    dp.degree (monomial p.2 ((g p.1).coeff p.2) * rel k p.1) ≼[dp]
      dp.degree (g p.1 * rel k p.1) := by
  classical
  have hc : (g p.1).coeff p.2 ≠ 0 := coeff_ne_zero_of_mem_terms k g hp
  have hg : g p.1 ≠ 0 := by
    intro hz
    simp [hz] at hc
  have hp2 : p.2 ∈ (g p.1).support := (Finset.mem_sigma.mp hp).2
  rw [MonomialOrder.degree_mul (by simp [hc]) (dp_rel_ne_zero k p.1),
    MonomialOrder.degree_mul hg (dp_rel_ne_zero k p.1)]
  simp only [MonomialOrder.degree_monomial, hc, ↓reduceIte]
  simpa only [map_add, add_comm] using
    (add_le_add_right (dp.le_degree hp2) (dp.toSyn (dp.degree (rel k p.1))))

/-- The largest `dp` degree among all monomial terms of a representation. -/
noncomputable def maxSyn (g : Fin 5 →₀ Gen k) : dp.syn :=
  (terms k g).sup (fun p => dp.toSyn
    (dp.degree (monomial p.2 ((g p.1).coeff p.2) * rel k p.1)))

omit [CharZero k] in
theorem term_degree_le_maxSyn (g : Fin 5 →₀ Gen k)
    {p : Σ _ : Fin 5, Exp} (hp : p ∈ terms k g) :
    dp.toSyn (dp.degree (monomial p.2 ((g p.1).coeff p.2) * rel k p.1)) ≤
      maxSyn k g := by
  change dp.toSyn (dp.degree (monomial p.2 ((g p.1).coeff p.2) * rel k p.1)) ≤
    (terms k g).sup (fun q => dp.toSyn
      (dp.degree (monomial q.2 ((g q.1).coeff q.2) * rel k q.1)))
  exact Finset.le_sup (α := dp.syn) (β := Σ _ : Fin 5, Exp)
    (s := terms k g)
    (f := fun q => dp.toSyn
      (dp.degree (monomial q.2 ((g q.1).coeff q.2) * rel k q.1))) hp

omit [CharZero k] in
theorem product_degree_le_maxSyn (g : Fin 5 →₀ Gen k) (i : Fin 5) :
    dp.toSyn (dp.degree (g i * rel k i)) ≤ maxSyn k g := by
  classical
  have heq : g i * rel k i =
      ∑ e ∈ (g i).support, monomial e ((g i).coeff e) * rel k i := by
    rw [← Finset.sum_mul]
    exact congrArg (fun p : Gen k => p * rel k i) (MvPolynomial.as_sum (g i))
  have hsum : dp.toSyn (dp.degree (g i * rel k i)) ≤
      (g i).support.sup (fun e => dp.toSyn
        (dp.degree (monomial e ((g i).coeff e) * rel k i))) := by
    conv_lhs => rw [heq]
    exact dp.degree_sum_le
  apply le_trans hsum
  apply Finset.sup_le
  intro e he
  have hmem : (⟨i, e⟩ : Σ _ : Fin 5, Exp) ∈ terms k g :=
    Finset.mem_sigma.mpr ⟨Finset.mem_univ i, he⟩
  exact term_degree_le_maxSyn k g (p := ⟨i, e⟩) hmem

/-- Strict bounds on all five generator products strictly bound every
monomial term, including the case of an empty representation. -/
theorem maxSyn_lt_of_all_products_lt (g : Fin 5 →₀ Gen k) (D : Exp)
    (hpos : (0 : Exp) ≺[dp] D)
    (h : ∀ i, dp.degree (g i * rel k i) ≺[dp] D) :
    maxSyn k g < dp.toSyn D := by
  have hbot : (⊥ : dp.syn) < dp.toSyn D := by
    simpa only [map_zero, dp.bot_eq_zero] using hpos
  apply (Finset.sup_lt_iff hbot).2
  intro p hp
  exact lt_of_le_of_lt (term_degree_le_product k g hp) (h p.1)

/-- If cancellation makes the represented polynomial smaller than the
largest monomial term, the critical-pair certificates produce a new
representation with strictly smaller largest term. -/
theorem improve_if_degree_lt_max (g : Fin 5 →₀ Gen k)
    (hsmall : dp.toSyn (dp.degree (Finsupp.linearCombination (Gen k) (rel k) g)) <
      maxSyn k g) :
    ∃ g' : Fin 5 →₀ Gen k,
      Finsupp.linearCombination (Gen k) (rel k) g =
        Finsupp.linearCombination (Gen k) (rel k) g' ∧
      maxSyn k g' < maxSyn k g := by
  classical
  let T := terms k g
  let d : Exp := dp.toSyn.symm (maxSyn k g)
  have hd : dp.toSyn d = maxSyn k g := dp.toSyn.apply_symm_apply _
  have hpos : (0 : Exp) ≺[dp] d := by
    have hz : dp.toSyn (0 : Exp) ≤
        dp.toSyn (dp.degree (Finsupp.linearCombination (Gen k) (rel k) g)) := by
      rw [map_zero, ← dp.bot_eq_zero]
      exact bot_le
    exact lt_of_le_of_lt hz (by simpa [hd] using hsmall)
  let term : (Σ _ : Fin 5, Exp) → Gen k :=
    fun p => monomial p.2 ((g p.1).coeff p.2) * rel k p.1
  let top := T.filter (fun p => dp.degree (term p) = d)
  let low := T.filter (fun p => dp.degree (term p) ≠ d)
  have hpart : (∑ p ∈ top, term p) + (∑ p ∈ low, term p) =
      Finsupp.linearCombination (Gen k) (rel k) g := by
    have hp := Finset.sum_filter_add_sum_filter_not T
      (fun p => dp.degree (term p) = d) term
    simpa [top, low, T, term, linearCombination_as_sum_terms] using hp
  have hlow : IsStandardBelow dp (rel k) (∑ p ∈ low, term p) d := by
    apply isStandardBelow_sum hpos
    intro p hp
    have hpT : p ∈ terms k g := (Finset.mem_filter.mp hp).1
    have hpne : dp.degree (term p) ≠ d := (Finset.mem_filter.mp hp).2
    have hle : dp.toSyn (dp.degree (term p)) ≤ dp.toSyn d := by
      simpa [term, hd] using (term_degree_le_maxSyn k g hpT)
    have hlt : dp.degree (term p) ≺[dp] d := by
      exact lt_of_le_of_ne hle (fun heq => hpne (dp.toSyn.injective heq))
    exact isStandardBelow_single hlt
  have htopdeg : dp.degree (∑ p ∈ top, term p) ≺[dp] d := by
    have heq : (∑ p ∈ top, term p) =
        Finsupp.linearCombination (Gen k) (rel k) g - (∑ p ∈ low, term p) := by
      exact (eq_sub_iff_add_eq).2 hpart
    rw [heq]
    have hlowdeg := degree_lt_of_isStandardBelow hpos hlow
    exact lt_of_le_of_lt dp.degree_sub_le (sup_lt_iff.mpr
      ⟨by simpa [hd] using hsmall, hlowdeg⟩)
  have htop : IsStandardBelow dp (rel k) (∑ p ∈ top, term p) d := by
    apply top_cancellation_standard k top Sigma.fst Sigma.snd
      (fun p => (g p.1).coeff p.2) d hpos
    · intro p hp
      exact coeff_ne_zero_of_mem_terms k g (Finset.mem_filter.mp hp).1
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · exact htopdeg
  have hall : IsStandardBelow dp (rel k)
      (Finsupp.linearCombination (Gen k) (rel k) g) d := by
    rw [← hpart]
    exact isStandardBelow_add htop hlow
  obtain ⟨g', heq, hlt⟩ := hall
  refine ⟨g', heq, ?_⟩
  rw [← hd]
  exact maxSyn_lt_of_all_products_lt k g' d hpos
    (fun i => by simpa only [mul_comm] using hlt i)

/-- Repeated top-degree cancellation gives a representation bounded by
the degree of the polynomial it represents. The induction is well founded
for the actual degree reverse lexicographic monomial order. -/
theorem bounded_representation_of_rep (g : Fin 5 →₀ Gen k) :
    ∃ g' : Fin 5 →₀ Gen k,
      Finsupp.linearCombination (Gen k) (rel k) g =
        Finsupp.linearCombination (Gen k) (rel k) g' ∧
      ∀ i, dp.degree (rel k i * g' i) ≼[dp]
        dp.degree (Finsupp.linearCombination (Gen k) (rel k) g) := by
  induction hd : maxSyn k g using WellFoundedLT.induction generalizing g with
  | ind D ih =>
    by_cases hsmall : dp.toSyn (dp.degree
        (Finsupp.linearCombination (Gen k) (rel k) g)) < maxSyn k g
    · obtain ⟨g', heq, hlt⟩ := improve_if_degree_lt_max k g hsmall
      have hltD : maxSyn k g' < D := by simpa [hd] using hlt
      obtain ⟨g'', heq', hbound⟩ := ih (maxSyn k g') hltD g' rfl
      refine ⟨g'', heq.trans heq', ?_⟩
      intro i
      simpa [← heq] using hbound i
    · refine ⟨g, rfl, ?_⟩
      intro i
      have hprod := product_degree_le_maxSyn k g i
      have hmax : maxSyn k g ≤ dp.toSyn
          (dp.degree (Finsupp.linearCombination (Gen k) (rel k) g)) :=
        le_of_not_gt hsmall
      simpa only [mul_comm] using hprod.trans hmax

/-- The five displayed relations in `paper-p.tex`, example `ex:pinched`,
form a Gröbner basis for Singular's degree reverse lexicographic order
`dp` on `a,b,c,d`. -/
theorem dp_rel_isGroebnerBasis : IsGroebnerBasis dp (rel k) := by
  apply (dp_rel_isGroebnerBasis_iff_bounded_representation k).2
  intro f hf
  change f ∈ Ideal.span (Set.range (rel k)) at hf
  obtain ⟨g, hg⟩ := (Finsupp.mem_ideal_span_range_iff_exists_finsupp).1 hf
  have hgf : Finsupp.linearCombination (Gen k) (rel k) g = f := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hg
  obtain ⟨g', heq, hbound⟩ := bounded_representation_of_rep k g
  refine ⟨g', hgf.symm.trans heq, ?_⟩
  simpa [hgf] using hbound

/-- The leading-monomial divisibility property holds for the actual
kernel of the presentation map onto the pinched coordinate ring. -/
theorem pinchedAlg_kernel_groebner :
    ∀ f ∈ RingHom.ker (genMapR k), f ≠ 0 →
      ∃ i : Fin 5, dp.degree (rel k i) ≤ dp.degree f := by
  intro f hf hne
  have hrel : f ∈ relIdeal k := by simpa only [ker_genMapR] using hf
  exact dp_rel_isGroebnerBasis k f hrel hne

#print axioms linearCombination_as_sum_terms
#print axioms term_degree_le_product
#print axioms product_degree_le_maxSyn
#print axioms maxSyn_lt_of_all_products_lt
#print axioms improve_if_degree_lt_max
#print axioms bounded_representation_of_rep
#print axioms dp_rel_isGroebnerBasis
#print axioms pinchedAlg_kernel_groebner

end Pcf.Examples.PaperP.PinchedGroebnerDescent
