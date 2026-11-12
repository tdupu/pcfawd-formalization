/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import Pcf.Palomar.Statement
public import Pcf.Bounding.SchemeExtraction
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Pcf.Bounding.PaperPDimensionFormula
public import Pcf.Bounding.GlobalNormalizationFinite
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# `lem:curve` (`latex/preimage-fields.tex`)
A curve through a closed point; used by `posDimNormalCore` in `Core.lean`.

Route (affine, avoiding systems of parameters): on an affine open `Spec A ∋ x` with `Z = V(I)`,
take a prime `q ⊊ 𝔪ₓ` maximal among those not containing `I`; Krull's principal ideal theorem
and prime avoidance give `ht(𝔪ₓ/q) = 1`, so `dim A/q = 1` (all maximal ideals of a finite-type
domain have the same height). The normalization `D` of `A/q` is a finite, hence Dedekind,
extension; for a maximal `𝔞 ⊆ D` over `𝔪ₓ` write `(t) = 𝔞𝔟`, `ID = 𝔞ᵏ𝔠` with `𝔟, 𝔠 ⊄ 𝔞`, and
invert `s ∈ 𝔟𝔠 ∖ 𝔞`: then `𝔞D_s = (t)` and `𝔞` is the only point of `D_s` over `Z`.
The normality of `X` is not used.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

section CurveAlgebra

open Ideal

/-- Two-step chain gives height at least two. -/
theorem two_le_height_of_chain {R : Type*} [CommRing R] [IsDomain R] {p m : Ideal R}
    [p.IsPrime] [m.IsPrime] (hp : p ≠ ⊥) (hpm : p < m) : 2 ≤ m.height := by
  have h1 : (⊥ : Ideal R).height + 1 ≤ p.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hp)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hpm
  rw [Ideal.height_bot, zero_add] at h1
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ p.height + 1 := by gcongr
    _ ≤ m.height := h2

/-- In a Noetherian domain, below a prime of height at least two (witnessed by a chain) and
avoiding a nonzero element, there is a nonzero prime strictly smaller. -/
theorem exists_prime_lt_notMem {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {p m : Ideal R} [p.IsPrime] [m.IsPrime] (hp : p ≠ ⊥) (hpm : p < m) {h : R} (h0 : h ≠ 0) :
    ∃ r : Ideal R, r.IsPrime ∧ r ≠ ⊥ ∧ r < m ∧ h ∉ r := by
  by_cases hhp : h ∉ p
  · exact ⟨p, inferInstance, hp, hpm, hhp⟩
  push Not at hhp
  have hm2 := two_le_height_of_chain hp hpm
  have hfin := (Ideal.span {h}).finite_minimalPrimes_of_isNoetherianRing
  -- `m` is not covered by the minimal primes of `(h)`
  have hnot : ¬ ((m : Set R) ⊆ ⋃ P ∈ (hfin.toFinset : Set (Ideal R)), (P : Set R)) := by
    intro hsub
    rw [Ideal.subset_union_prime ⊥ ⊥ (fun P hP _ _ => (hfin.mem_toFinset.mp hP).1.1)] at hsub
    obtain ⟨P, hP, hmP⟩ := hsub
    have hP' := hfin.mem_toFinset.mp hP
    have := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP'
    have := hP'.1.1
    have := (Ideal.height_mono hmP).trans (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
      _ P hP')
    have := hm2.trans this
    norm_num at this
  obtain ⟨f, hfm, hfP⟩ := Set.not_subset.mp hnot
  simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, SetLike.mem_coe,
    not_exists, exists_prop, not_and] at hfP
  have hspan : Ideal.span {h} ≤ m := (Ideal.span_singleton_le_iff_mem _).mpr (hpm.le hhp)
  obtain ⟨P₀, hP₀, -⟩ := Ideal.exists_minimalPrimes_le hspan
  have hf0 : f ≠ 0 := fun hf => hfP P₀ hP₀ (hf ▸ zero_mem _)
  obtain ⟨r, hr, hrm⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hfm)
  have hrP := hr.1.1
  have hfr : f ∈ r := (Ideal.span_singleton_le_iff_mem _).mp hr.1.2
  have hr1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ r hr
  have hr0 : r ≠ ⊥ := fun h' => hf0 (by simpa [h'] using hfr)
  refine ⟨r, hrP, hr0, lt_of_le_of_ne hrm ?_, ?_⟩
  · rintro rfl
    have := hm2.trans hr1
    norm_num at this
  · intro hhr
    obtain ⟨P, hP, hPr⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem _).mpr hhr)
    have := hP.1.1
    have hP0 : P ≠ ⊥ := fun h' => h0 (by
      have := (Ideal.span_singleton_le_iff_mem _).mp hP.1.2; simpa [h'] using this)
    rcases eq_or_lt_of_le hPr with hPr | hPr
    · exact hfP P hP (hPr ▸ hfr)
    · have := (two_le_height_of_chain hP0 hPr).trans hr1
      norm_num at this

/-- Principal-ideal shrinking in a Dedekind domain. -/
theorem dedekind_exists_away {D : Type*} [CommRing D] [IsDedekindDomain D] (a : Ideal D)
    [a.IsMaximal] (ha : a ≠ ⊥) (J : Ideal D) (hJ : J ≠ ⊥) :
    ∃ s t : D, s ∉ a ∧ t ∈ a ∧
      (∀ n : Ideal D, n.IsPrime → s ∉ n → J ≤ n → n = a) ∧
      a.map (algebraMap D (Localization.Away s)) =
        Ideal.span {algebraMap D (Localization.Away s) t} := by
  have hmax : a.IsMaximal := inferInstance
  have hne : ¬ a ≤ a * a := by
    intro hle
    have : a * a = a * ⊤ := by rw [Ideal.mul_top]; exact le_antisymm Ideal.mul_le_right hle
    exact hmax.ne_top (mul_left_cancel₀ ha this)
  obtain ⟨t, hta, ht2⟩ := IsConcreteLE.not_le_iff_exists.mp hne
  have hdvd : a ∣ Ideal.span {t} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hta)
  obtain ⟨b, hb⟩ := hdvd
  have hba : ¬ b ≤ a := by
    intro hle
    apply ht2
    have : Ideal.span {t} ≤ a * a := hb ▸ Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self t)
  have hirr : Irreducible a :=
    (Ideal.prime_of_isPrime ha (Ideal.IsMaximal.isPrime inferInstance)).irreducible
  obtain ⟨k, c, hca, hJc⟩ := WfDvdMonoid.max_power_factor hJ hirr
  have hca' : ¬ c ≤ a := fun h => hca (Ideal.dvd_iff_le.mpr h)
  have hP : a.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hbc : ¬ b * c ≤ a := by
    rw [hP.mul_le]; tauto
  obtain ⟨s, hs, hsa⟩ := IsConcreteLE.not_le_iff_exists.mp hbc
  refine ⟨s, t, hsa, hta, ?_, ?_⟩
  · intro n hn hsn hJn
    rw [hJc] at hJn
    rcases hn.mul_le.mp hJn with h | h
    · have hle : a ≤ n := Ideal.IsPrime.le_of_pow_le (P := n) h
      exact (hmax.eq_of_le hn.ne_top hle).symm
    · have hsc : s ∈ c := Ideal.mul_le_right (I := b) (J := c) hs
      exact absurd (h hsc) hsn
  · set φ := algebraMap D (Localization.Away s)
    have hbtop : b.map φ = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem φ (Ideal.mul_le_left (I := b) (J := c) hs))
      exact IsLocalization.Away.algebraMap_isUnit s
    have : (Ideal.span {t}).map φ = Ideal.span {φ t} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← this, hb, Ideal.map_mul, hbtop, Ideal.mul_top]


/-- A prime below `m`, not containing `I`, with one-dimensional quotient. -/
theorem exists_curve_prime (K : Type*) [Field K] (A : Type*) [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] (hm : m ≠ ⊥)
    (I : Ideal A) (hI : I ≠ ⊥) :
    ∃ q : Ideal A, q.IsPrime ∧ q < m ∧ ¬ I ≤ q ∧ ringKrullDim (A ⧸ q) = 1 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let S : Set (Ideal A) := {p | p.IsPrime ∧ p < m ∧ ¬ I ≤ p}
  have hbot : (⊥ : Ideal A) ∈ S :=
    ⟨Ideal.isPrime_bot, bot_lt_iff_ne_bot.mpr hm, fun h => hI (le_bot_iff.mp h)⟩
  obtain ⟨q, ⟨hq, hqm, hIq⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A) S ⟨⊥, hbot⟩
  refine ⟨q, hq, hqm, hIq, ?_⟩
  obtain ⟨i, hiI, hiq⟩ := IsConcreteLE.not_le_iff_exists.mp hIq
  let π := Ideal.Quotient.mk q
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π ≤ m := by rw [Ideal.mk_ker]; exact hqm.le
  let mb : Ideal (A ⧸ q) := m.map π
  have hmb : mb.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hπ hker
  have hcomap : mb.comap π = m := by
    rw [Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr hker
  have hmb0 : mb ≠ ⊥ := by
    intro h
    apply hqm.ne
    apply le_antisymm hqm.le
    intro x hx
    have : π x ∈ mb := Ideal.mem_map_of_mem π hx
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have hht : mb.height = 1 := by
    apply le_antisymm
    · rw [show ((1 : ℕ∞)) = ((1 : ℕ) : ℕ∞) by rfl, Ideal.height_le_iff]
      intro p hp hpm
      rw [Nat.cast_one, Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot]
      by_contra hp0
      have hi0 : π i ≠ 0 := by
        rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hiq
      obtain ⟨r, hr, hr0, hrm, hir⟩ := exists_prime_lt_notMem hp0 hpm hi0
      have hrS : r.comap π ∈ S := by
        refine ⟨Ideal.IsPrime.comap π, lt_of_le_of_ne ?_ ?_, fun h => hir (h hiI)⟩
        · rw [← hcomap]; exact Ideal.comap_mono hrm.le
        · intro h
          apply hrm.ne
          rw [← Ideal.map_comap_of_surjective π hπ r, h]
      apply hmax _ hrS
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        show π x ∈ r
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hx]; exact zero_mem _
      · intro h
        apply hr0
        rw [← Ideal.map_comap_of_surjective π hπ r, ← h]
        rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    · have := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hmb0)
      rwa [Ideal.height_bot, zero_add] at this
  obtain ⟨n, hn, hdim⟩ := Pcf.finiteType_domain_height_maximal K (A ⧸ q)
  rw [hdim]
  have := hn mb hmb
  rw [hht] at this
  exact_mod_cast this.symm


/-- A Dedekind domain of finite type over `A` with a nonzero maximal ideal over `m`. -/
theorem exists_dedekind_over (K : Type u) [Field K] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] (hm : m ≠ ⊥)
    (I : Ideal A) (hI : I ≠ ⊥) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDedekindDomain D) (g : A →+* D),
      g.FiniteType ∧ ∃ 𝔞 : Ideal D, 𝔞.IsMaximal ∧ 𝔞 ≠ ⊥ ∧ 𝔞.comap g = m ∧ I.map g ≠ ⊥ := by
  obtain ⟨q, hq, hqm, hIq, hdim⟩ := exists_curve_prime K A m hm I hI
  obtain ⟨i, hiI, hiq⟩ := IsConcreteLE.not_le_iff_exists.mp hIq
  let B := A ⧸ q
  let π : A →+* B := Ideal.Quotient.mk q
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K B := inferInstance
  have hker : RingHom.ker π ≤ m := by rw [Ideal.mk_ker]; exact hqm.le
  let mb : Ideal B := m.map π
  have hmb : mb.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hπ hker
  have hcomap : mb.comap π = m := by
    rw [Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr hker
  have hmb0 : mb ≠ ⊥ := by
    intro h
    apply hqm.ne
    apply le_antisymm hqm.le
    intro x hx
    have : π x ∈ mb := Ideal.mem_map_of_mem π hx
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have : Ring.DimensionLEOne B := by
    have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr (by rw [hdim]; rfl)
    exact ⟨fun hp hpr => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp this _ hp hpr⟩
  let L := FractionRing B
  let D := integralClosure B L
  have : Module.Finite B D := Pcf.finite_integralClosure_of_finiteType K B L
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : IsNoetherianRing D := IsNoetherianRing.of_finite B D
  have : IsIntegrallyClosed D := integralClosure.isIntegrallyClosedOfFiniteExtension L
  have : IsDedekindDomain D :=
    { (inferInstance : IsNoetherianRing D), (inferInstance : Ring.DimensionLEOne D),
      (inferInstance : IsIntegrallyClosed D) with }
  let ι : B →+* D := algebraMap B D
  have hι : Function.Injective ι := by
    intro x y hxy
    apply IsFractionRing.injective B L
    have := congrArg Subtype.val hxy
    exact this
  obtain ⟨𝔞, h𝔞, h𝔞mb⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := D) mb
    (by rw [(RingHom.injective_iff_ker_eq_bot ι).mp hι]; exact bot_le)
  have h𝔞0 : 𝔞 ≠ ⊥ := by
    rintro rfl
    apply hmb0
    rw [← h𝔞mb]
    exact (RingHom.injective_iff_ker_eq_bot ι).mp hι
  let J : Ideal D := I.map (ι.comp π)
  have hJ : J ≠ ⊥ := by
    intro h
    have : (ι.comp π) i ∈ J := Ideal.mem_map_of_mem _ hiI
    rw [h, Ideal.mem_bot] at this
    apply hiq
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hι (by simpa using this)
  refine ⟨D, inferInstance, inferInstance, ι.comp π, ?_, 𝔞, h𝔞, h𝔞0, ?_, hJ⟩
  · have h2 : π.FiniteType := RingHom.FiniteType.of_surjective π hπ
    have h3 : ι.FiniteType := (RingHom.finite_algebraMap.mpr inferInstance).finiteType
    exact h3.comp h2
  · rw [← Ideal.comap_comap]
    change (𝔞.under B).comap π = m
    rw [h𝔞mb, hcomap]

/-- Shrinking a Dedekind domain to the curve of `lem:curve`. -/
theorem exists_alg_curve_of_dedekind (K : Type u) [Field K] (A : Type u) [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) (I : Ideal A)
    (D : Type u) [CommRing D] [IsDedekindDomain D] (g : A →+* D) (hg : g.FiniteType)
    (𝔞 : Ideal D) [h𝔞 : 𝔞.IsMaximal] (h𝔞0 : 𝔞 ≠ ⊥) (h𝔞m : 𝔞.comap g = m)
    (hJ : I.map g ≠ ⊥) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra K C) (f : A →+* C),
      f.comp (algebraMap K A) = algebraMap K C ∧
      IsIntegrallyClosed C ∧ ringKrullDim C = 1 ∧ Algebra.FiniteType K C ∧
      ∃ (a : Ideal C) (t : C), a.IsMaximal ∧ a.comap f = m ∧
        (∀ v : Ideal C, v.IsPrime → v ≠ a → ¬ I ≤ v.comap f) ∧ a = Ideal.span {t} := by
  obtain ⟨s, t, hs𝔞, ht𝔞, hsJ, hspan⟩ := dedekind_exists_away 𝔞 h𝔞0 _ hJ
  have hs0 : s ∈ nonZeroDivisors D :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hs𝔞 (h ▸ zero_mem _))
  have hM : Submonoid.powers s ≤ nonZeroDivisors D := Submonoid.powers_le.mpr hs0
  have : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization hM
  have : IsDedekindDomain (Localization.Away s) :=
    IsLocalization.isDedekindDomain D hM (Localization.Away s)
  let f : A →+* Localization.Away s := (algebraMap D (Localization.Away s)).comp g
  have hdisj : Disjoint (Submonoid.powers s : Set D) 𝔞 :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime s).mpr hs𝔞
  let a : Ideal (Localization.Away s) := 𝔞.map (algebraMap D _)
  have ha : a.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ 𝔞 h𝔞.isPrime hdisj
  have hacomap : a.comap (algebraMap D (Localization.Away s)) = 𝔞 :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ h𝔞.isPrime hdisj
  have ha0 : a ≠ ⊥ := by
    intro h
    apply h𝔞0
    rw [← hacomap, h]
    exact (RingHom.injective_iff_ker_eq_bot _).mp
      (IsLocalization.injective (Localization.Away s) hM)
  have hamax : a.IsMaximal := ha.isMaximal ha0
  have hdimC : ringKrullDim (Localization.Away s) = 1 := by
    apply le_antisymm
    · exact Ring.krullDimLE_iff.mp inferInstance
    · have := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr ha0)
      rw [Ideal.height_bot, zero_add] at this
      calc (1 : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := rfl
        _ ≤ (a.height : WithBot ℕ∞) := by exact_mod_cast this
        _ ≤ ringKrullDim (Localization.Away s) := Ideal.height_le_ringKrullDim_of_isPrime
  have hft : (f.comp (algebraMap K A)).FiniteType := by
    have h1 : (algebraMap K A).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
    have h4 : (algebraMap D (Localization.Away s)).FiniteType :=
      RingHom.finiteType_algebraMap.mpr
        (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers s) _)
    exact (h4.comp hg).comp h1
  let alg : Algebra K (Localization.Away s) := (f.comp (algebraMap K A)).toAlgebra
  refine ⟨Localization.Away s, inferInstance, inferInstance, alg, f, rfl, inferInstance,
    hdimC, hft, a, algebraMap D _ t, hamax, ?_, ?_, hspan⟩
  · rw [← h𝔞m, ← hacomap, Ideal.comap_comap]
  · intro v hv hva hIv
    let n : Ideal D := v.comap (algebraMap D (Localization.Away s))
    have : n.IsPrime := Ideal.IsPrime.comap _
    have hsn : s ∉ n := by
      intro h
      apply hv.ne_top
      exact Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit s)
    have hJn : I.map g ≤ n := by
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]; exact hIv
    have := hsJ n inferInstance hsn hJn
    apply hva
    rw [← IsLocalization.map_under (Submonoid.powers s) (Localization.Away s) v]
    exact congrArg (Ideal.map (algebraMap D _)) this

/-- Algebraic core of `lem:curve`. -/
theorem exists_alg_curve (K : Type u) [Field K] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] (hm : m ≠ ⊥)
    (I : Ideal A) (hI : I ≠ ⊥) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra K C) (f : A →+* C),
      f.comp (algebraMap K A) = algebraMap K C ∧
      IsIntegrallyClosed C ∧ ringKrullDim C = 1 ∧ Algebra.FiniteType K C ∧
      ∃ (a : Ideal C) (t : C), a.IsMaximal ∧ a.comap f = m ∧
        (∀ v : Ideal C, v.IsPrime → v ≠ a → ¬ I ≤ v.comap f) ∧ a = Ideal.span {t} := by
  obtain ⟨D, _, _, g, hg, 𝔞, h𝔞, h𝔞0, h𝔞m, hJ⟩ := exists_dedekind_over K A m hm I hI
  exact exists_alg_curve_of_dedekind K A m I D g hg 𝔞 h𝔞0 h𝔞m hJ


end CurveAlgebra

variable {K : Type u} [Field K]

/-- **`lem:curve`**: for normal `X` of positive dimension, a closed `Z ⊊ X` and a closed point
`x`, there are an affine integral normal curve `V = Spec C` over `K`, a closed point `a`, a
`K`-morphism `j : V → X` and `t ∈ C` with `j(a) = x`, `j(V ∖ {a}) ⊆ X ∖ Z` and `(t) = 𝔪_a`. -/
theorem lem_curve {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [Pcf.IsNormalScheme X] [LocallyOfFiniteType (X ↘ Spec (.of K))] [Nontrivial X]
    (Z : Set X) (hZ : IsClosed Z) (hZX : Z ≠ Set.univ) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra K C),
      IsIntegrallyClosed C ∧ ringKrullDim C = 1 ∧ Algebra.FiniteType K C ∧
      ∃ (j : Spec (.of C) ⟶ X) (a : PrimeSpectrum C) (t : C),
        j ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K C)) ∧
        a.asIdeal.IsMaximal ∧ j a = x ∧ (∀ v : PrimeSpectrum C, v ≠ a → j v ∉ Z) ∧
        a.asIdeal = Ideal.span {t} := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let A := Γ(X, U)
  let φ : CommRingCat.of K ⟶ A := Spec.preimage (hU.fromSpec ≫ (X ↘ Spec (.of K)))
  let : Algebra K A := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap K A)) = hU.fromSpec ≫ (X ↘ Spec (.of K)) :=
    Spec.map_preimage _
  have : Algebra.FiniteType K A := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
      rw [hφ]; infer_instance
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
    exact RingHom.finiteType_algebraMap.mp this
  have hinj : Function.Injective hU.fromSpec := hU.fromSpec.isOpenEmbedding.injective
  let P := hU.primeIdealOf ⟨x, hxU⟩
  have hP : hU.fromSpec P = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hPmax : P.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have : hU.fromSpec ⁻¹' {x} = {P} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => hinj (h.trans hP.symm), fun h => h ▸ hP⟩
    have h := hx.preimage hU.fromSpec.continuous
    rw [this] at h
    exact h
  -- Points of `Z`: membership is containment of a fixed ideal.
  let I : Ideal A := PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' Z)
  have hmemZ : ∀ y : PrimeSpectrum A, hU.fromSpec y ∈ Z ↔ I ≤ y.asIdeal := by
    intro y
    have hcl : IsClosed (X := PrimeSpectrum A) (hU.fromSpec ⁻¹' Z) :=
      hZ.preimage hU.fromSpec.continuous
    have h := PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure (R := A) (hU.fromSpec ⁻¹' Z)
    rw [hcl.closure_eq] at h
    have key : y ∈ PrimeSpectrum.zeroLocus (R := A)
        (PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' Z) : Set A) ↔
        y ∈ (hU.fromSpec ⁻¹' Z : Set (PrimeSpectrum A)) := by rw [h]
    exact key.symm.trans (PrimeSpectrum.mem_zeroLocus _ _)
  have hUopen : IsOpen (U : Set X) := U.isOpen
  have hUdense : Dense (U : Set X) := hUopen.dense ⟨x, hxU⟩
  have hI : I ≠ ⊥ := by
    intro hI0
    apply hZX
    have hUZ : (U : Set X) ⊆ Z := by
      rw [← hU.range_fromSpec]
      rintro _ ⟨y, rfl⟩
      exact (hmemZ y).mpr (hI0 ▸ bot_le)
    exact Set.eq_univ_of_univ_subset (hUdense.closure_eq ▸ hZ.closure_subset_iff.mpr hUZ)
  have hm : P.asIdeal ≠ ⊥ := by
    intro h0
    -- then `A` is a field and `U = {x}` is open, so `X = {x}`
    have hall : ∀ y : PrimeSpectrum A, y = P := by
      intro y
      ext1
      rw [h0]
      have : (⊥ : Ideal A).IsMaximal := h0 ▸ hPmax
      exact (Ideal.IsMaximal.eq_of_le this y.2.ne_top bot_le).symm
    have hUx : (U : Set X) = {x} := by
      rw [← hU.range_fromSpec]
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, hy⟩ => hy ▸ (hall y).symm ▸ hP, fun h => ⟨P, hP.trans h.symm⟩⟩
    obtain ⟨y, z, hyz⟩ := exists_pair_ne X
    have huniv : ({x} : Set X) = Set.univ := by
      rw [← hUx, ← hUdense.closure_eq, hUx, hx.closure_eq]
    apply hyz
    have hy : y ∈ ({x} : Set X) := huniv ▸ Set.mem_univ y
    have hz : z ∈ ({x} : Set X) := huniv ▸ Set.mem_univ z
    rw [Set.mem_singleton_iff] at hy hz
    rw [hy, hz]
  obtain ⟨C, _, _, _, f, hfK, hC1, hC2, hC3, a, t, hamax, hacomap, havoid, hat⟩ :=
    exists_alg_curve K A P.asIdeal hm I hI
  refine ⟨C, inferInstance, inferInstance, inferInstance, hC1, hC2, hC3,
    Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec, ⟨a, hamax.isPrime⟩, t, ?_, hamax, ?_, ?_, hat⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hfK]
  · change hU.fromSpec (PrimeSpectrum.comap f ⟨a, hamax.isPrime⟩) = x
    have : PrimeSpectrum.comap f ⟨a, hamax.isPrime⟩ = P := PrimeSpectrum.ext hacomap
    rw [this, hP]
  · intro v hv hvZ
    change hU.fromSpec (PrimeSpectrum.comap f v) ∈ Z at hvZ
    rw [hmemZ] at hvZ
    exact havoid v.asIdeal v.2 (fun h => hv (PrimeSpectrum.ext h)) hvZ


end PreimageFields
