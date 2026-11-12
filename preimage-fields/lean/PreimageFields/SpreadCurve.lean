/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ArithModelCurve
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.FinitePresentation

/-!
# Enlarging `s` in a curve model (`latex/preimage-fields.tex` l.474–481)

A curve model `A ⊆ C` over `R[1/s]` gives, for every `r ≠ 0`, a curve model over `R[1/(s r)]`:
`A' = R[1/(s r)] · A ⊆ C`, which is the localization `A[1/r]`, so that
`A'/tA' = (A/tA)[1/r]` stays finite étale.

* `mem_awaySubalgebra_iff` — `R[1/s] = {a / sⁿ}`.
* `awaySubalgebra_le_mul` — `R[1/s] ⊆ R[1/(s r)]`.
* `CurveModel.exists_baseChange` — the enlarged curve model, containing `A`.
-/

@[expose] public section

universe u

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K] [IsDedekindDomain R]
  [IsFractionRing R K]

theorem mem_awaySubalgebra_iff {s : R} (hs : s ≠ 0) (x : K) :
    x ∈ awaySubalgebra K s hs ↔
      ∃ (a : R) (n : ℕ), x = algebraMap R K a * (algebraMap R K s ^ n)⁻¹ := by
  constructor
  · rintro ⟨a, b, ⟨n, rfl⟩, rfl⟩
    exact ⟨a, n, by rw [map_pow]⟩
  · rintro ⟨a, n, rfl⟩
    exact ⟨a, s ^ n, ⟨n, rfl⟩, by rw [map_pow]⟩

omit [IsDedekindDomain R] in
theorem algebraMap_ne_zero {r : R} (hr : r ≠ 0) : algebraMap R K r ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr

theorem awaySubalgebra_le_mul {s : R} (hs : s ≠ 0) (r : R) (hsr : s * r ≠ 0) :
    awaySubalgebra K s hs ≤ awaySubalgebra K (s * r) hsr := by
  intro x hx
  obtain ⟨a, n, rfl⟩ := (mem_awaySubalgebra_iff hs x).mp hx
  have hr : r ≠ 0 := right_ne_zero_of_mul hsr
  have hr0 := algebraMap_ne_zero (K := K) hr
  refine (mem_awaySubalgebra_iff hsr _).mpr ⟨a * r ^ n, n, ?_⟩
  have := pow_ne_zero n hr0
  rw [map_mul, map_mul, map_pow, mul_pow]
  field_simp

/-- `r` is invertible in `R[1/(s r)]`. -/
theorem isUnit_algebraMap_awaySubalgebra_mul {s : R} (r : R) (hsr : s * r ≠ 0) :
    IsUnit (algebraMap R (awaySubalgebra K (s * r) hsr) r) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := awaySubalgebra K (s * r) hsr) (s * r)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem awaySubalgebra_le_of_dvd {s s' : R} (hs : s ≠ 0) (hs' : s' ≠ 0) (h : s ∣ s') :
    awaySubalgebra K s hs ≤ awaySubalgebra K s' hs' := by
  obtain ⟨r, rfl⟩ := h
  exact awaySubalgebra_le_mul hs r hs'

/-- A nonzero `o ∈ R[1/s]` is invertible in `R[1/(s r)]` for some `r ≠ 0`. -/
theorem exists_inv_mem_awaySubalgebra {s : R} (hs : s ≠ 0) (o : K)
    (ho : o ∈ awaySubalgebra K s hs) (h0 : o ≠ 0) :
    ∃ (r : R) (hsr : s * r ≠ 0), o⁻¹ ∈ awaySubalgebra K (s * r) hsr := by
  obtain ⟨a, n, rfl⟩ := (mem_awaySubalgebra_iff hs o).mp ho
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h0
  have hsa : s * a ≠ 0 := mul_ne_zero hs ha
  have hs0 := algebraMap_ne_zero (K := K) hs
  have ha0 := algebraMap_ne_zero (K := K) ha
  refine ⟨a, hsa, (mem_awaySubalgebra_iff hsa _).mpr ⟨s ^ (n + 1), 1, ?_⟩⟩
  rw [map_pow, map_mul, pow_one, pow_succ]
  field_simp

/-- `R[1/(s r)]` is the localization of `R[1/s]` away from `r`. -/
theorem isLocalization_awaySubalgebra_mul {s : R} (hs : s ≠ 0) (r : R) (hsr : s * r ≠ 0) :
    letI := (Subalgebra.inclusion (awaySubalgebra_le_mul (K := K) hs r hsr)).toRingHom.toAlgebra
    IsLocalization (Submonoid.powers (algebraMap R (awaySubalgebra K s hs) r))
      (awaySubalgebra K (s * r) hsr) := by
  let _ := (Subalgebra.inclusion (awaySubalgebra_le_mul (K := K) hs r hsr)).toRingHom.toAlgebra
  have hr0 := algebraMap_ne_zero (K := K) (right_ne_zero_of_mul hsr)
  have hs0 := algebraMap_ne_zero (K := K) hs
  rw [isLocalization_iff]
  refine ⟨?_, fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, by
    rw [show x = y from Subtype.ext (congrArg Subtype.val hxy :)]⟩⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact IsUnit.pow n (isUnit_algebraMap_awaySubalgebra_mul r hsr)
  · obtain ⟨a, n, ha⟩ := (mem_awaySubalgebra_iff hsr _).mp z.2
    have hmem : (z : K) * algebraMap R K r ^ n ∈ awaySubalgebra K s hs :=
      (mem_awaySubalgebra_iff hs _).mpr ⟨a, n, by
        rw [ha, map_mul, mul_pow]; field_simp⟩
    refine ⟨(⟨_, hmem⟩, ⟨_, n, rfl⟩), Subtype.ext ?_⟩
    change (z : K) * algebraMap R K r ^ n = (z : K) * algebraMap R K r ^ n
    rfl

/-- **Localizing a finite étale quotient.** Let `O' = O[1/ρ]` and let `A → A'` be injective,
`O → O'`-compatible, with every element of `A'` a `ρ`-power multiple of the image of `A`.
If `A/xA` is finite étale over `O`, then `A'/xA'` is finite étale over `O'` (it is
`(A/xA)[1/ρ]`). -/
theorem finite_etale_quotient_of_away {O O' A A' : Type u} [CommRing O] [CommRing O']
    [CommRing A] [CommRing A'] [Algebra O O'] [Algebra O A] [Algebra O' A'] [Algebra A A']
    [Algebra O A'] [IsScalarTower O O' A'] [IsScalarTower O A A'] [IsNoetherianRing O']
    (ρ : O) [IsLocalization (Submonoid.powers ρ) O'] (x : A)
    (hinj : Function.Injective (algebraMap A A'))
    (hsurj : ∀ y : A', ∃ (n : ℕ) (a : A), algebraMap A A' a = algebraMap O A' (ρ ^ n) * y)
    [Module.Finite O (A ⧸ Ideal.span {x})] [Algebra.Etale O (A ⧸ Ideal.span {x})] :
    Module.Finite O' (A' ⧸ Ideal.span {algebraMap A A' x}) ∧
      Algebra.Etale O' (A' ⧸ Ideal.span {algebraMap A A' x}) := by
  set I := Ideal.span {x}
  set I' := Ideal.span {algebraMap A A' x}
  have hle : I ≤ I'.comap (algebraMap A A') := Ideal.span_le.mpr (by
    rintro _ rfl
    exact Ideal.subset_span (Set.mem_singleton _))
  let _ : Algebra (A ⧸ I) (A' ⧸ I') := Ideal.Quotient.algebraQuotientOfLEComap hle
  have : IsScalarTower O (A ⧸ I) (A' ⧸ I') := IsScalarTower.of_algebraMap_eq' (by
    ext o
    change Ideal.Quotient.mk I' (algebraMap O A' o) =
      Ideal.Quotient.mk I' (algebraMap A A' (algebraMap O A o))
    rw [← IsScalarTower.algebraMap_apply])
  have hρ : IsUnit (algebraMap O O' ρ) := IsLocalization.map_units O' ⟨ρ, Submonoid.mem_powers ρ⟩
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) (Submonoid.powers ρ))
      (A' ⧸ I') := by
    rw [isLocalization_iff]
    refine ⟨?_, fun z ↦ ?_, fun {a b} hab ↦ ?_⟩
    · rintro ⟨_, y, ⟨n, rfl⟩, rfl⟩
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply O O' (A' ⧸ I'),
        map_pow]
      exact (hρ.pow n).map (algebraMap O' (A' ⧸ I'))
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨n, a, ha⟩ := hsurj y
      refine ⟨(Ideal.Quotient.mk I a, ⟨algebraMap O (A ⧸ I) (ρ ^ n), _, ⟨n, rfl⟩, rfl⟩), ?_⟩
      rw [← IsScalarTower.algebraMap_apply]
      change _ = Ideal.Quotient.mk I' (algebraMap A A' a)
      rw [ha, map_mul, mul_comm, Ideal.Quotient.mk_algebraMap]
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk I' (algebraMap A A' a) =
        Ideal.Quotient.mk I' (algebraMap A A' b) at hab
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton', ← map_sub] at hab
      obtain ⟨y, hy⟩ := hab
      obtain ⟨n, c, hc⟩ := hsurj y
      refine ⟨⟨algebraMap O (A ⧸ I) (ρ ^ n), _, ⟨n, rfl⟩, rfl⟩, ?_⟩
      change algebraMap O (A ⧸ I) (ρ ^ n) * Ideal.Quotient.mk I a =
        algebraMap O (A ⧸ I) (ρ ^ n) * Ideal.Quotient.mk I b
      rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub,
        Ideal.mem_span_singleton']
      refine ⟨c, hinj ?_⟩
      rw [map_mul, hc, mul_assoc, hy, IsScalarTower.algebraMap_apply O A A', ← map_mul]
  have : IsLocalization (Submonoid.map (algebraMap O (A ⧸ I)) (Submonoid.powers ρ))
    (A' ⧸ I') := hloc
  have : Module.Finite O' (A' ⧸ I') :=
    Module.Finite.of_isLocalization O (A ⧸ I) (Submonoid.powers ρ)
  have : Algebra.FormallyEtale O' (A' ⧸ I') :=
    Algebra.FormallyEtale.localization_map (R := O) (S := A ⧸ I) (Submonoid.powers ρ)
  have : Algebra.FinitePresentation O' (A' ⧸ I') :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, ⟨inferInstance, inferInstance⟩⟩

section BaseChange

variable {C : Type u} [CommRing C] [Algebra K C] {t : C} {s : R} {hs : s ≠ 0}

/-- In `A' = R[1/(s r)] · A`, every element times a power of `r` lies in `A`. -/
theorem exists_pow_mul_mem_adjoin (A : Subalgebra (awaySubalgebra K s hs) C) (r : R)
    (hsr : s * r ≠ 0) (x : C)
    (hx : x ∈ Algebra.adjoin (awaySubalgebra K (s * r) hsr) (A : Set C)) :
    ∃ n : ℕ, algebraMap K C (algebraMap R K r) ^ n * x ∈ A := by
  have hρ : algebraMap K C (algebraMap R K r) ∈ A :=
    A.algebraMap_mem (algebraMap R (awaySubalgebra K s hs) r)
  have hr0 := algebraMap_ne_zero (K := K) (right_ne_zero_of_mul hsr)
  have hs0 := algebraMap_ne_zero (K := K) hs
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, by simpa using hx⟩
  | algebraMap o =>
    obtain ⟨a, n, ho⟩ := (mem_awaySubalgebra_iff hsr _).mp o.2
    have hmem : algebraMap R K r ^ n * (o : K) ∈ awaySubalgebra K s hs :=
      (mem_awaySubalgebra_iff hs _).mpr ⟨a, n, by rw [ho, map_mul, mul_pow]; field_simp⟩
    refine ⟨n, ?_⟩
    have := A.algebraMap_mem ⟨_, hmem⟩
    convert this using 1
    change _ = algebraMap K C (_ * _)
    rw [map_mul, map_pow]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : algebraMap K C (algebraMap R K r) ^ (n + m) * (x + y) =
        algebraMap K C (algebraMap R K r) ^ m * (algebraMap K C (algebraMap R K r) ^ n * x) +
        algebraMap K C (algebraMap R K r) ^ n * (algebraMap K C (algebraMap R K r) ^ m * y) := by
      ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hρ _) hn) (mul_mem (pow_mem hρ _) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : algebraMap K C (algebraMap R K r) ^ (n + m) * (x * y) =
        (algebraMap K C (algebraMap R K r) ^ n * x) *
        (algebraMap K C (algebraMap R K r) ^ m * y) := by
      ring
    rw [e]
    exact mul_mem hn hm

set_option hygiene false in
/-- `R[1/s]`. -/
local notation "𝒪" => awaySubalgebra K s hs

set_option hygiene false in
/-- `R[1/(s r)]`. -/
local notation "𝒪'" => awaySubalgebra K (s * r) hsr

/-- **Enlarging `s` in a curve model.** A curve model `A` over `R[1/s]` gives a curve model
`A' = R[1/(s r)] · A ⊇ A` over `R[1/(s r)]`; `A'/tA' = (A/tA)[1/r]` is finite étale over
`R[1/(s r)] = R[1/s][1/r]` (localization of a finite étale algebra). -/
theorem CurveModel.exists_baseChange (M : CurveModel 𝒪 C t) (r : R)
    (hsr : s * r ≠ 0) :
    ∃ M' : CurveModel (awaySubalgebra K (s * r) hsr) C t, ∀ c ∈ M.A, c ∈ M'.A := by
  classical
  have hfin := M.finite
  have het := M.etale
  have hOO' := awaySubalgebra_le_mul (K := K) hs r hsr
  set A' := Algebra.adjoin 𝒪' (M.A : Set C) with hA'
  have hAA' : ∀ c ∈ M.A, c ∈ A' := fun c hc ↦ Algebra.subset_adjoin hc
  have ht : t ∈ A' := hAA' t M.t_mem
  -- finite generation
  have hfg : A'.FG := by
    obtain ⟨G, hG⟩ := M.fg
    refine ⟨G, le_antisymm (Algebra.adjoin_le fun g hg ↦ hAA' g ?_) (Algebra.adjoin_le ?_)⟩
    · rw [← hG]; exact Algebra.subset_adjoin hg
    · intro c hc
      change c ∈ M.A at hc
      rw [← hG] at hc
      induction hc using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin hx
      | algebraMap o => exact (Algebra.adjoin 𝒪' (G : Set C)).algebraMap_mem ⟨o, hOO' o.2⟩
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
  -- `C` is the localization of `A'`
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid A' (nonZeroDivisors 𝒪')) C := by
    rw [isLocalization_iff]
    refine ⟨?_, fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, by rw [Subtype.ext hxy]⟩⟩
    · rintro ⟨_, o, ho, rfl⟩
      have h0 : (o : K) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero ho (Subtype.ext h0)
      exact h0.isUnit.map (algebraMap K C)
    · have := M.isLocalization
      obtain ⟨⟨a, ⟨_, o, ho, rfl⟩⟩, h⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid M.A (nonZeroDivisors 𝒪)) z
      have h0 : (o : K) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero ho (Subtype.ext h0)
      refine ⟨(⟨a, hAA' a a.2⟩, ⟨algebraMap 𝒪' A' ⟨o, hOO' o.2⟩, ⟨o, hOO' o.2⟩,
        mem_nonZeroDivisors_of_ne_zero fun h ↦ h0 (congrArg Subtype.val h), rfl⟩), h⟩
  -- `A'/tA' = (A/tA)[1/r]`
  let incl : M.A →+* A' := RingHom.codRestrict (algebraMap M.A C) A' fun a ↦ hAA' a a.2
  let _ : Algebra M.A A' := incl.toAlgebra
  let _ : Algebra 𝒪 𝒪' := (Subalgebra.inclusion hOO').toRingHom.toAlgebra
  let _ : Algebra 𝒪 A' := ((algebraMap 𝒪' A').comp (algebraMap 𝒪 𝒪')).toAlgebra
  have : IsScalarTower 𝒪 𝒪' A' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower 𝒪 M.A A' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization (Submonoid.powers (algebraMap R 𝒪 r)) 𝒪' :=
    isLocalization_awaySubalgebra_mul hs r hsr
  have hinj : Function.Injective (algebraMap M.A A') := fun a b h ↦
    Subtype.ext (congrArg Subtype.val h :)
  have hsurj : ∀ y : A', ∃ (n : ℕ) (a : M.A),
      algebraMap M.A A' a = algebraMap 𝒪 A' (algebraMap R 𝒪 r ^ n) * y := by
    intro y
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_adjoin M.A r hsr y y.2
    refine ⟨n, ⟨_, hn⟩, Subtype.ext ?_⟩
    change _ = algebraMap K C ((algebraMap R 𝒪 r ^ n : 𝒪) : K) * y
    rw [SubmonoidClass.coe_pow, map_pow]
    rfl
  obtain ⟨hfin', het'⟩ := finite_etale_quotient_of_away (O := 𝒪) (O' := 𝒪') (A := M.A)
    (A' := A') (algebraMap R 𝒪 r) M.t' hinj hsurj
  exact ⟨⟨A', ht, hfg, hloc, hfin', het'⟩, hAA'⟩

end BaseChange

end PreimageFields
