/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.PinchedGroebnerReduction
public import Pcf.Examples.PaperP.PinchedGroebnerCriterion

/-!
# Finite standard representations of pinched-ring critical pairs

The pair reductions in `PinchedGroebnerReduction` are converted here to
finitely supported coefficient families. `PinchedGroebnerDescent` uses
these certificates to prove the Gröbner-basis claim in `paper-p.tex`,
example `ex:pinched`.
-/

@[expose] public section

namespace Pcf.Examples.PaperP.PinchedGroebnerCertificates

open MvPolynomial Finsupp
open scoped MonomialOrder
open Pcf.Examples.PaperP.PinchedDegreeReverseLex
open Pcf.Examples.PaperP.PinchedGroebnerLeading
open Pcf.Examples.PaperP.PinchedGroebnerReduction
open Pcf.Examples.PaperP.PinchedGroebnerCriterion
open Pcf.Examples.PaperP.PinchedGroebnerPairs
open Pcf.Examples.PaperP.PinchedPresentation

universe u
variable (k : Type u) [Field k] [CharZero k]

/-- The S-polynomial of two displayed relations has a finite representation
whose every term is strictly below the least common leading exponent. -/
def HasPairCertificate (i j : Fin 5) : Prop :=
  IsStandardBelow dp (rel k)
    (dp.sPolynomial (rel k i) (rel k j))
    (dp.degree (rel k i) ⊔ dp.degree (rel k j))

theorem pair_01_certificate : HasPairCertificate k 0 1 := by
  obtain ⟨heq, h0, h2⟩ := dp_sPolynomial_01_standard k
  rw [HasPairCertificate, heq, sub_eq_add_neg]
  exact isStandardBelow_add
    (isStandardBelow_single h0)
    (isStandardBelow_neg (isStandardBelow_single h2))

theorem pair_02_certificate : HasPairCertificate k 0 2 := by
  obtain ⟨heq, h0, h3⟩ := dp_sPolynomial_02_standard k
  rw [HasPairCertificate, heq, sub_eq_add_neg]
  exact isStandardBelow_add
    (isStandardBelow_single h0)
    (isStandardBelow_neg (isStandardBelow_single h3))

theorem pair_03_certificate : HasPairCertificate k 0 3 := by
  obtain ⟨heq, h0, h4⟩ := dp_sPolynomial_03_standard k
  rw [HasPairCertificate, heq, sub_eq_add_neg]
  have h4' : dp.degree ((1 : MvPolynomial (Fin 4) k) * rel k 4) ≺[dp]
      dp.degree (rel k 0) ⊔ dp.degree (rel k 3) := by
    simpa using h4
  exact isStandardBelow_add
    (isStandardBelow_single h0)
    (isStandardBelow_neg (by simpa using (isStandardBelow_single h4')))

theorem pair_04_certificate : HasPairCertificate k 0 4 := by
  obtain ⟨heq, h0, h4⟩ := dp_sPolynomial_04_standard k
  rw [HasPairCertificate, heq]
  exact isStandardBelow_add
    (isStandardBelow_single h0)
    (isStandardBelow_single h4)

theorem pair_12_certificate : HasPairCertificate k 1 2 := by
  obtain ⟨heq, h0, h1, h2⟩ := dp_sPolynomial_12_standard k
  rw [HasPairCertificate, heq, sub_eq_add_neg]
  have h1' : dp.degree ((1 : MvPolynomial (Fin 4) k) * rel k 1) ≺[dp]
      dp.degree (rel k 1) ⊔ dp.degree (rel k 2) := by
    simpa using h1
  exact isStandardBelow_add
    (isStandardBelow_add (isStandardBelow_single h0)
      (by simpa using (isStandardBelow_single h1')))
    (isStandardBelow_neg (isStandardBelow_single h2))

theorem pair_13_certificate : HasPairCertificate k 1 3 := by
  obtain ⟨heq, h0, h1, h2, h3⟩ := dp_sPolynomial_13_standard k
  rw [HasPairCertificate, heq, sub_eq_add_neg]
  exact isStandardBelow_add
    (isStandardBelow_add
      (isStandardBelow_add (isStandardBelow_single h0)
        (isStandardBelow_single h1))
      (isStandardBelow_single h2))
    (isStandardBelow_neg (isStandardBelow_single h3))

theorem pair_23_certificate : HasPairCertificate k 2 3 := by
  obtain ⟨heq, h0, h2, h3⟩ := dp_sPolynomial_23_standard k
  rw [HasPairCertificate, heq, sub_eq_add_neg]
  have h2' : dp.degree ((1 : MvPolynomial (Fin 4) k) * rel k 2) ≺[dp]
      dp.degree (rel k 2) ⊔ dp.degree (rel k 3) := by
    simpa using h2
  exact isStandardBelow_add
    (isStandardBelow_add (isStandardBelow_single h0)
      (by simpa using (isStandardBelow_single h2')))
    (isStandardBelow_neg (isStandardBelow_single h3))

theorem pair_24_certificate : HasPairCertificate k 2 4 := by
  obtain ⟨heq, h0, h2, h3, h4⟩ := dp_sPolynomial_24_standard k
  rw [HasPairCertificate, heq, sub_eq_add_neg]
  exact isStandardBelow_add
    (isStandardBelow_add
      (isStandardBelow_add (isStandardBelow_single h0)
        (isStandardBelow_single h2))
      (isStandardBelow_single h3))
    (isStandardBelow_neg (isStandardBelow_single h4))

theorem pair_34_certificate : HasPairCertificate k 3 4 := by
  obtain ⟨heq, h0, h3, h4⟩ := dp_sPolynomial_34_standard k
  rw [HasPairCertificate, heq, sub_eq_add_neg]
  exact isStandardBelow_add
    (isStandardBelow_add (isStandardBelow_single h0)
      (isStandardBelow_single h3))
    (isStandardBelow_neg (isStandardBelow_single h4))

theorem pair_14_certificate : HasPairCertificate k 1 4 := by
  obtain ⟨heq, h4, h1⟩ := dp_sPolynomial_14_standard k
  rw [HasPairCertificate, heq, sub_eq_add_neg]
  exact isStandardBelow_add
    (isStandardBelow_single h4)
    (isStandardBelow_neg (isStandardBelow_single h1))

private theorem zero_lt_rel_degree (i : Fin 5) :
    (0 : Exp) ≺[dp] dp.degree (rel k i) := by
  rw [dp_lt_iff]
  left
  fin_cases i <;> simp [dp_degree_rel_zero, dp_degree_rel_one,
    dp_degree_rel_two, dp_degree_rel_three, dp_degree_rel_four, map_add]

theorem pair_self_certificate (i : Fin 5) : HasPairCertificate k i i := by
  unfold HasPairCertificate
  simp only [MonomialOrder.sPolynomial_self, sup_idem]
  refine ⟨0, by simp, ?_⟩
  intro j
  simpa using zero_lt_rel_degree k i

omit [CharZero k] in
theorem pair_certificate_symm {i j : Fin 5}
    (h : HasPairCertificate k i j) : HasPairCertificate k j i := by
  unfold HasPairCertificate at h ⊢
  rw [dp.sPolynomial_antisymm, sup_comm]
  exact isStandardBelow_neg h

/-- Every ordered critical pair, including self-pairs, has a finite
degree-bounded standard representation. -/
theorem all_pair_certificates (i j : Fin 5) : HasPairCertificate k i j := by
  fin_cases i
  · fin_cases j
    · exact pair_self_certificate k 0
    · exact pair_01_certificate k
    · exact pair_02_certificate k
    · exact pair_03_certificate k
    · exact pair_04_certificate k
  · fin_cases j
    · exact pair_certificate_symm k (pair_01_certificate k)
    · exact pair_self_certificate k 1
    · exact pair_12_certificate k
    · exact pair_13_certificate k
    · exact pair_14_certificate k
  · fin_cases j
    · exact pair_certificate_symm k (pair_02_certificate k)
    · exact pair_certificate_symm k (pair_12_certificate k)
    · exact pair_self_certificate k 2
    · exact pair_23_certificate k
    · exact pair_24_certificate k
  · fin_cases j
    · exact pair_certificate_symm k (pair_03_certificate k)
    · exact pair_certificate_symm k (pair_13_certificate k)
    · exact pair_certificate_symm k (pair_23_certificate k)
    · exact pair_self_certificate k 3
    · exact pair_34_certificate k
  · fin_cases j
    · exact pair_certificate_symm k (pair_04_certificate k)
    · exact pair_certificate_symm k (pair_14_certificate k)
    · exact pair_certificate_symm k (pair_24_certificate k)
    · exact pair_certificate_symm k (pair_34_certificate k)
    · exact pair_self_certificate k 4

/-- Every multiple of an S-polynomial has a standard representation below
the degree of the multiplier plus the pair's least common leading exponent. -/
theorem all_pair_certificates_mul (q : MvPolynomial (Fin 4) k) (i j : Fin 5) :
    IsStandardBelow dp (rel k) (q * dp.sPolynomial (rel k i) (rel k j))
      (dp.degree q + (dp.degree (rel k i) ⊔ dp.degree (rel k j))) :=
  isStandardBelow_mul (all_pair_certificates k i j)

/-- The S-polynomial of two monomial multiples of displayed relations has
a standard representation strictly below their common leading-degree bound.
This is the form consumed by Mathlib's S-polynomial decomposition lemma. -/
theorem monomial_multiple_pair_certificate
    (i j : Fin 5) (e₁ e₂ : Exp) (c₁ c₂ : k)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    IsStandardBelow dp (rel k)
      (dp.sPolynomial ((monomial e₁ c₁) * rel k i)
        ((monomial e₂ c₂) * rel k j))
      (dp.degree (monomial e₁ c₁ * rel k i) ⊔
        dp.degree (monomial e₂ c₂ * rel k j)) := by
  classical
  let L := dp.degree (rel k i) ⊔ dp.degree (rel k j)
  let D := dp.degree (monomial e₁ c₁ * rel k i) ⊔
    dp.degree (monomial e₂ c₂ * rel k j)
  let q : MvPolynomial (Fin 4) k := monomial (D - L) (c₁ * c₂)
  have hL : L ≤ D := by
    have hi : dp.degree (rel k i) ≤ dp.degree (monomial e₁ c₁ * rel k i) := by
      rw [MonomialOrder.degree_mul (by simp [hc₁]) (dp_rel_ne_zero k i)]
      simp only [MonomialOrder.degree_monomial, hc₁, ↓reduceIte]
      exact self_le_add_left (dp.degree (rel k i)) e₁
    have hj : dp.degree (rel k j) ≤ dp.degree (monomial e₂ c₂ * rel k j) := by
      rw [MonomialOrder.degree_mul (by simp [hc₂]) (dp_rel_ne_zero k j)]
      simp only [MonomialOrder.degree_monomial, hc₂, ↓reduceIte]
      exact self_le_add_left (dp.degree (rel k j)) e₂
    exact sup_le (hi.trans le_sup_left) (hj.trans le_sup_right)
  have hq : dp.degree q + L = D := by
    have hc : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁ hc₂
    change dp.degree (monomial (D - L) (c₁ * c₂)) + L = D
    rw [MonomialOrder.degree_monomial]
    simp only [hc, ↓reduceIte]
    exact tsub_add_cancel_of_le hL
  have hs := all_pair_certificates_mul k q i j
  rw [hq] at hs
  rw [MonomialOrder.sPolynomial_monomial_mul']
  change IsStandardBelow dp (rel k) (q * dp.sPolynomial (rel k i) (rel k j)) D
  exact hs

/-- If equal-degree monomial multiples of the five relations cancel at
their top degree, their sum has a standard representation strictly below
that degree. This applies Mathlib's S-polynomial decomposition to the
fully checked pair certificates. -/
theorem top_cancellation_standard
    {α : Type*} (s : Finset α) (idx : α → Fin 5)
    (e : α → Exp) (c : α → k) (D : Exp)
    (hpos : (0 : Exp) ≺[dp] D)
    (hc : ∀ a ∈ s, c a ≠ 0)
    (hdeg : ∀ a ∈ s,
      dp.degree (monomial (e a) (c a) * rel k (idx a)) = D)
    (hsum : dp.degree (∑ a ∈ s, monomial (e a) (c a) * rel k (idx a)) ≺[dp] D) :
    IsStandardBelow dp (rel k)
      (∑ a ∈ s, monomial (e a) (c a) * rel k (idx a)) D := by
  classical
  let T : α → MvPolynomial (Fin 4) k :=
    fun a => monomial (e a) (c a) * rel k (idx a)
  obtain ⟨C, hdecomp⟩ := dp.sPolynomial_decomposition'
    (g := T) (B := s) (d := dp.toSyn D)
    (fun a ha => Or.inl (congrArg dp.toSyn (hdeg a ha))) hsum
  rw [show (∑ a ∈ s, monomial (e a) (c a) * rel k (idx a)) =
    ∑ a ∈ s, T a from rfl]
  rw [hdecomp]
  apply isStandardBelow_sum hpos
  intro a ha
  apply isStandardBelow_sum hpos
  intro b hb
  have hp := monomial_multiple_pair_certificate k (idx a) (idx b)
    (e a) (e b) (c a) (c b) (hc a ha) (hc b hb)
  change IsStandardBelow dp (rel k)
    (dp.sPolynomial (T a) (T b))
    (dp.degree (T a) ⊔ dp.degree (T b)) at hp
  rw [hdeg a ha, hdeg b hb, sup_idem] at hp
  have hm := isStandardBelow_mul
    (q := (MvPolynomial.C (C a b) : MvPolynomial (Fin 4) k)) hp
  simpa [smul_eq_C_mul, MonomialOrder.degree_C] using hm

#print axioms pair_01_certificate
#print axioms all_pair_certificates
#print axioms all_pair_certificates_mul
#print axioms monomial_multiple_pair_certificate
#print axioms top_cancellation_standard

end Pcf.Examples.PaperP.PinchedGroebnerCertificates
