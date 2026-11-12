/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Spreading out finite étale algebras over a localization (Stacks `01ZO`, `07RP`, rings)

Let `A → B` be of finite presentation and `T ⊆ A` multiplicative. If `T⁻¹A → T⁻¹B` is integral
(resp. étale), then so is `A[1/(u w)] → B[1/(u w)]` for some `u ∈ T` and every `w`.

* `exists_isIntegral_away` — integrality (clearing denominators of the integral equations of
  finitely many generators).
* `exists_etale_away` — étaleness (the étale locus of `A → B` is open and contains every prime
  disjoint from `T`).
-/

@[expose] public section

universe u

open Polynomial

namespace PreimageFields

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (T : Submonoid A)
  {LA LB : Type u} [CommRing LA] [CommRing LB] [Algebra A LA] [Algebra B LB] [Algebra LA LB]
  [Algebra A LB] [IsScalarTower A LA LB] [IsScalarTower A B LB] [IsLocalization T LA]
  [IsLocalization (Algebra.algebraMapSubmonoid B T) LB]

omit [Algebra LA LB] [Algebra A LB] [IsScalarTower A LA LB] [IsScalarTower A B LB]
  [IsLocalization T LA] [IsLocalization (Algebra.algebraMapSubmonoid B T) LB] in
theorem isUnit_algebraMap_of_isLocalization {v : A} (Bu : Type u) [CommRing Bu] [Algebra B Bu]
    [Algebra A Bu] [IsScalarTower A B Bu]
    [IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers v)) Bu] :
    IsUnit (algebraMap A Bu v) := by
  rw [IsScalarTower.algebraMap_apply A B]
  exact IsLocalization.map_units _ (⟨_, v, Submonoid.mem_powers _, rfl⟩ :
    Algebra.algebraMapSubmonoid B (Submonoid.powers v))

/-- **Integrality spreads out.** -/
theorem exists_isIntegral_away [Algebra.FiniteType A B] [Algebra.IsIntegral LA LB] :
    ∃ u ∈ T, ∀ (w : A) (Au Bu : Type u) [CommRing Au] [CommRing Bu] [Algebra A Au]
      [IsLocalization.Away (u * w) Au] [Algebra B Bu]
      [IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers (u * w))) Bu]
      [Algebra Au Bu] [Algebra A Bu] [IsScalarTower A Au Bu] [IsScalarTower A B Bu],
      Algebra.IsIntegral Au Bu := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType A B).out
  -- for each generator `b`: `m • b` is a root of a monic `p` over `A` after multiplying by `t`
  have key (b : B) : ∃ (m t : T) (p : A[X]), p.Monic ∧
      algebraMap A B t * aeval (algebraMap A B m * b) p = 0 := by
    obtain ⟨m, p, hp, hpe⟩ := (Algebra.IsIntegral.isIntegral (R := LA)
      (algebraMap B LB b)).exists_multiple_integral_of_isLocalization T
    have e1 : (m • algebraMap B LB b : LB) = algebraMap B LB (algebraMap A B m * b) := by
      rw [Submonoid.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [e1, ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply,
      IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid B T)] at hpe
    obtain ⟨⟨_, t, ht, rfl⟩, he⟩ := hpe
    exact ⟨m, ⟨t, ht⟩, p, hp, he⟩
  choose m t p hp hpe using key
  let u : A := ∏ b ∈ s, ((m b : A) * (t b : A))
  have hu : u ∈ T := prod_mem fun b _ ↦ mul_mem (m b).2 (t b).2
  refine ⟨u, hu, fun w Au Bu _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  have hunit (a : A) (ha : a ∣ u) : IsUnit (algebraMap A Bu a) :=
    isUnit_of_dvd_unit (map_dvd _ (dvd_mul_of_dvd_left ha w))
      (isUnit_algebraMap_of_isLocalization (B := B) Bu)
  have hdvd (b : B) (hb : b ∈ s) : (m b : A) * (t b : A) ∣ u :=
    Finset.dvd_prod_of_mem _ hb
  -- each generator is integral over `A[1/u]`
  have hgen (b : B) (hb : b ∈ s) : IsIntegral Au (algebraMap B Bu b) := by
    have htu : IsUnit (algebraMap A Bu (t b)) := hunit _ (dvd_trans (dvd_mul_left _ _) (hdvd b hb))
    have hmu : IsUnit (algebraMap A Bu (m b)) := hunit _ (dvd_trans (dvd_mul_right _ _) (hdvd b hb))
    have h0 : aeval (algebraMap B Bu (algebraMap A B (m b) * b)) (p b) = 0 := by
      rw [Polynomial.aeval_algebraMap_apply]
      have := congrArg (algebraMap B Bu) (hpe b)
      rw [map_mul, map_zero, ← IsScalarTower.algebraMap_apply] at this
      exact (htu.mul_right_eq_zero).mp this
    have hint : IsIntegral A (algebraMap B Bu (algebraMap A B (m b) * b)) := ⟨p b, hp b, by
      rw [← Polynomial.aeval_def]; exact h0⟩
    have hint' : IsIntegral Au (algebraMap B Bu (algebraMap A B (m b) * b)) := hint.tower_top
    obtain ⟨v, hv⟩ := hmu.exists_left_inv
    have e : algebraMap B Bu b = v * algebraMap B Bu (algebraMap A B (m b) * b) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← mul_assoc, hv, one_mul]
    rw [e]
    refine IsIntegral.mul ?_ hint'
    -- `v` is the image of `1 / m b ∈ A[1/u]`
    have hmuA : IsUnit (algebraMap A Au (m b)) := by
      have h2 : (m b : A) ∣ u * w :=
        dvd_trans (dvd_trans (dvd_mul_right _ _) (hdvd b hb)) (dvd_mul_right _ _)
      exact isUnit_of_dvd_unit (map_dvd _ h2) (IsLocalization.Away.algebraMap_isUnit _)
    obtain ⟨v', hv'⟩ := hmuA.exists_left_inv
    have : v = algebraMap Au Bu v' := by
      have hmu' : algebraMap Au Bu (algebraMap A Au (m b)) = algebraMap A Bu (m b) :=
        (IsScalarTower.algebraMap_apply A Au Bu _).symm
      refine hmu.mul_left_injective ?_
      dsimp only
      rw [hv, ← hmu', ← map_mul, hv', map_one]
    rw [this]
    exact isIntegral_algebraMap
  -- hence every element is integral
  have hB (b : B) : IsIntegral Au (algebraMap B Bu b) := by
    have hb : b ∈ Algebra.adjoin A (s : Set B) := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact hgen x hx
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A Au Bu]
      exact isIntegral_algebraMap
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨⟨b, k⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Algebra.algebraMapSubmonoid B (Submonoid.powers (u * w))) z
  obtain ⟨a, ⟨n, rfl⟩, hak⟩ := k.2
  have hspec := IsLocalization.mk'_spec Bu b k
  have hk' : algebraMap B Bu (k : B) = algebraMap Au Bu (algebraMap A Au ((u * w) ^ n)) := by
    rw [← hak, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hk : IsUnit (algebraMap A Au ((u * w) ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (u * w)).pow n
  obtain ⟨v', hv'⟩ := hk.exists_left_inv
  have e : IsLocalization.mk' Bu b k = algebraMap B Bu b * algebraMap Au Bu v' :=
    calc IsLocalization.mk' Bu b k
        = IsLocalization.mk' Bu b k * algebraMap Au Bu (v' * algebraMap A Au ((u * w) ^ n)) := by
          rw [hv', map_one, mul_one]
      _ = (IsLocalization.mk' Bu b k * algebraMap B Bu k) * algebraMap Au Bu v' := by
          rw [map_mul, hk']; ring
      _ = algebraMap B Bu b * algebraMap Au Bu v' := by rw [hspec]
  change IsIntegral Au (IsLocalization.mk' Bu b k)
  rw [e]
  exact (hB b).mul isIntegral_algebraMap

omit [Algebra LA LB] [Algebra A LB] [IsScalarTower A LA LB] [IsScalarTower A B LB] in
/-- A prime of `B` disjoint from `T` is in the étale locus of `A → B` if `T⁻¹A → T⁻¹B` is
étale. -/
theorem mem_etaleLocus_of_disjoint [Algebra LA LB] [Algebra A LB] [IsScalarTower A LA LB]
    [IsScalarTower A B LB] [Algebra.Etale LA LB] (P : Ideal B) [P.IsPrime]
    (hP : Disjoint (P : Set B) (Algebra.algebraMapSubmonoid B T)) :
    Algebra.IsEtaleAt A P := by
  let S := Algebra.algebraMapSubmonoid B T
  let P' : Ideal LB := P.map (algebraMap B LB)
  have hP' : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S LB P ‹_› hP.symm
  have hcomap : P'.comap (algebraMap B LB) = P :=
    IsLocalization.under_map_of_isPrime_disjoint S LB ‹_› hP.symm
  have hall : Algebra.etaleLocus LA LB = Set.univ :=
    (Algebra.etaleLocus_eq_univ_iff).mpr inferInstance
  have h1 : Algebra.FormallyEtale LA (Localization.AtPrime P') := by
    have : (⟨P', hP'⟩ : PrimeSpectrum LB) ∈ Algebra.etaleLocus LA LB := hall ▸ trivial
    exact this
  have : Algebra.FormallyEtale A LA := Algebra.FormallyEtale.of_isLocalization T
  have : IsScalarTower A LA (Localization.AtPrime P') := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A LB (Localization.AtPrime P'),
      IsScalarTower.algebraMap_apply A LA LB,
      ← IsScalarTower.algebraMap_apply LA LB (Localization.AtPrime P')]
  have h2 : Algebra.FormallyEtale A (Localization.AtPrime P') :=
    Algebra.FormallyEtale.comp A LA _
  have hloc : IsLocalization.AtPrime (Localization.AtPrime P') (P'.comap (algebraMap B LB)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S
      (Localization.AtPrime P') P'
  have hpc : (P'.comap (algebraMap B LB)).primeCompl = P.primeCompl := by
    ext x
    simp [Ideal.primeCompl, hcomap]
  have hloc' : IsLocalization P.primeCompl (Localization.AtPrime P') := by
    change IsLocalization (P'.comap (algebraMap B LB)).primeCompl _ at hloc
    rw [hpc] at hloc
    exact hloc
  let e : Localization.AtPrime P ≃ₐ[B] Localization.AtPrime P' :=
    IsLocalization.algEquiv P.primeCompl _ _
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars A).symm

/-- **Étaleness spreads out.** -/
theorem exists_etale_away [Algebra.FinitePresentation A B] [Algebra.Etale LA LB] :
    ∃ u ∈ T, ∀ (w : A) (Au Bu : Type u) [CommRing Au] [CommRing Bu] [Algebra A Au]
      [IsLocalization.Away (u * w) Au] [Algebra B Bu]
      [IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers (u * w))) Bu]
      [Algebra Au Bu] [Algebra A Bu] [IsScalarTower A Au Bu] [IsScalarTower A B Bu],
      Algebra.Etale Au Bu := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (Algebra.isOpen_etaleLocus (R := A) (A := B)).isClosed_compl
  have hex : ∃ t ∈ T, algebraMap A B t ∈ I := by
    by_contra! H
    have hdisj : Disjoint (I : Set B) (Algebra.algebraMapSubmonoid B T) := by
      rw [Set.disjoint_left]
      rintro _ hx ⟨t, ht, rfl⟩
      exact H t ht hx
    obtain ⟨P, hP, hIP, hPd⟩ := Ideal.exists_le_prime_disjoint I _ hdisj
    have hmem : (⟨P, hP⟩ : PrimeSpectrum B) ∈ (Algebra.etaleLocus A B)ᶜ := by
      rw [hI]; exact hIP
    exact hmem (mem_etaleLocus_of_disjoint (LA := LA) (LB := LB) T P hPd)
  obtain ⟨t, ht, htI⟩ := hex
  refine ⟨t, ht, fun w Au Bu _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  let x := algebraMap A B (t * w)
  have hxI : x ∈ I := by
    change algebraMap A B (t * w) ∈ I
    rw [map_mul]
    exact I.mul_mem_right _ htI
  have hsub : ↑(PrimeSpectrum.basicOpen x) ⊆ Algebra.etaleLocus A B := by
    intro Q hQ
    by_contra hQ'
    have : Q ∈ PrimeSpectrum.zeroLocus (I : Set B) := hI ▸ hQ'
    exact hQ (this hxI)
  have hx : Algebra.Etale A (Localization.Away x) :=
    (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := A)).mp hsub
  have : IsLocalization.Away x Bu := by
    unfold IsLocalization.Away
    rw [← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  let e : Localization.Away x ≃ₐ[B] Bu := IsLocalization.algEquiv (Submonoid.powers x) _ _
  have : Algebra.Etale A Bu := Algebra.Etale.of_equiv (e.restrictScalars A)
  have : Algebra.Etale A Au := Algebra.Etale.of_isLocalizationAway (t * w)
  exact Algebra.Etale.of_restrictScalars A Au Bu

/-- **Finite étale algebras spread out** (Stacks `01ZO`, `07RP`, ring version). -/
theorem exists_finite_etale_away [Algebra.FinitePresentation A B] [Module.Finite LA LB]
    [Algebra.Etale LA LB] :
    ∃ u ∈ T, ∀ (w : A) (Au Bu : Type u) [CommRing Au] [CommRing Bu] [Algebra A Au]
      [IsLocalization.Away (u * w) Au] [Algebra B Bu]
      [IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers (u * w))) Bu]
      [Algebra Au Bu] [Algebra A Bu] [IsScalarTower A Au Bu] [IsScalarTower A B Bu],
      Module.Finite Au Bu ∧ Algebra.Etale Au Bu := by
  obtain ⟨u₁, h₁, H₁⟩ := exists_isIntegral_away (B := B) T (LA := LA) (LB := LB)
  obtain ⟨u₂, h₂, H₂⟩ := exists_etale_away (B := B) T (LA := LA) (LB := LB)
  refine ⟨u₁ * u₂, mul_mem h₁ h₂, fun w Au Bu _ _ _ hAu _ hBu _ _ _ _ ↦ ?_⟩
  have e1 : u₁ * u₂ * w = u₁ * (u₂ * w) := mul_assoc _ _ _
  have e2 : u₁ * u₂ * w = u₂ * (u₁ * w) := by ring
  have hint : Algebra.IsIntegral Au Bu := by
    have : IsLocalization.Away (u₁ * (u₂ * w)) Au := by rw [← e1]; exact hAu
    have : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers (u₁ * (u₂ * w))))
        Bu := by rw [← e1]; exact hBu
    exact H₁ (u₂ * w) Au Bu
  have het : Algebra.Etale Au Bu := by
    have : IsLocalization.Away (u₂ * (u₁ * w)) Au := by rw [← e2]; exact hAu
    have : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers (u₂ * (u₁ * w))))
        Bu := by rw [← e2]; exact hBu
    exact H₂ (u₁ * w) Au Bu
  have : IsLocalization.Away (algebraMap A B (u₁ * u₂ * w)) Bu := by
    unfold IsLocalization.Away
    rw [← Algebra.algebraMapSubmonoid_powers]
    exact hBu
  have : Algebra.FinitePresentation B Bu :=
    IsLocalization.Away.finitePresentation (algebraMap A B (u₁ * u₂ * w))
  have : Algebra.FiniteType A Bu :=
    Algebra.FiniteType.trans (R := A) (S := B) (A := Bu) inferInstance inferInstance
  have : Algebra.FiniteType Au Bu := Algebra.FiniteType.of_restrictScalars_finiteType A Au Bu
  exact ⟨Algebra.IsIntegral.finite, het⟩

end PreimageFields
