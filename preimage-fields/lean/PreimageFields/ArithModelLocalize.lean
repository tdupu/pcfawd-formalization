/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Unramified.Basic

/-!
# Rings of `S`-integers `R[1/s] ⊆ K` (`latex/preimage-fields.tex` l.461–466)

The proof spreads out over `R_S`; here `R_S` is taken to be `R[1/s] ⊆ K` for one nonzero
`s ∈ R`, and `S` is the finite set of nonzero primes containing `s`
(`Spec R[1/s] = Spec R ∖ S`).

* `awaySubalgebra s` — `R[1/s]` as an `R`-subalgebra of `K`; a Dedekind domain with fraction
  field `K`.
* `primesDividing s` — the nonzero primes of `R` containing `s`; finite for `s ≠ 0` (proved).
* `isUnramifiedOutside_of_away` (proved) — unramified at every nonzero prime of `R[1/s]` implies
  unramified outside `primesDividing s`.
-/

@[expose] public section

universe u

namespace PreimageFields

variable {R : Type u} (K : Type u) [CommRing R] [Field K] [Algebra R K] [IsDedekindDomain R]
  [IsFractionRing R K]

/-- `R[1/s]`, as an `R`-subalgebra of `K`. -/
noncomputable abbrev awaySubalgebra (s : R) (hs : s ≠ 0) : Subalgebra R K :=
  Localization.subalgebra.ofField K (Submonoid.powers s)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hs)

instance (s : R) (hs : s ≠ 0) : IsLocalization (Submonoid.powers s) (awaySubalgebra K s hs) :=
  inferInstance

instance (s : R) (hs : s ≠ 0) : IsDedekindDomain (awaySubalgebra K s hs) :=
  IsLocalization.isDedekindDomain R (powers_le_nonZeroDivisors_of_noZeroDivisors hs) _

variable {K}

/-- The nonzero primes of `R` containing `s`: the set `S` with `Spec R[1/s] = Spec R ∖ S`. -/
def primesDividing (s : R) : Set (Ideal R) := {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ s ∈ 𝔭}

/-- For `s ≠ 0` in a Dedekind domain, only finitely many primes contain `s`. -/
theorem primesDividing_finite {s : R} (hs : s ≠ 0) :
    (primesDividing s).Finite := by
  have hI : Ideal.span {s} ≠ ⊥ := by simpa using hs
  refine ((Ideal.finite_factors hI).image IsDedekindDomain.HeightOneSpectrum.asIdeal).subset ?_
  rintro 𝔭 ⟨hp, h0, hs𝔭⟩
  exact ⟨⟨𝔭, hp, h0⟩, Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hs𝔭), rfl⟩

/-- **Unramified over `R[1/s]` implies unramified outside `primesDividing s`.** For a finite
extension `L/K`, if every nonzero prime of `R[1/s]` is unramified in the integral closure of
`R[1/s]` in `L`, then every nonzero prime `𝔭 ∌ s` of `R` is unramified in the integral
closure of `R` in `L`.

Proof: the integral closure `B'` of `R[1/s]` in `L` is the localization of the integral
closure `B` of `R` away from `s` (Stacks `0307`), so for `P ⊆ B` over `𝔭 ∌ s` the local rings
`B_P` and `B'_{PB'}` agree; and `R → R[1/s]` is formally unramified (a localization). -/
@[stacks 0307 "with the comparison of local rings at primes not containing `s`"]
theorem isUnramifiedOutside_of_away [CharZero K] {s : R} (hs : s ≠ 0)
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra R L]
    [IsScalarTower R K L]
    (h : ∀ 𝔮 : Ideal (awaySubalgebra K s hs), 𝔮.IsPrime → 𝔮 ≠ ⊥ →
      Algebra.IsUnramifiedIn (integralClosure (awaySubalgebra K s hs) L) 𝔮) :
    IsUnramifiedOutside R (L := L) (primesDividing s) := by
  have : IsScalarTower R (awaySubalgebra K s hs) L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply (awaySubalgebra K s hs) K L]
    rfl
  let B := integralClosure R L
  let B' := integralClosure (awaySubalgebra K s hs) L
  let f : B →ₐ[R] B' :=
    { toFun := fun x ↦ ⟨x, IsIntegral.tower_top (A := (awaySubalgebra K s hs)) x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ Subtype.ext rfl }
  let _ : Algebra B B' := f.toRingHom.toAlgebra
  have : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have hf : Function.Injective (algebraMap B B') := fun x y hxy ↦
    Subtype.ext (congrArg Subtype.val hxy :)
  have hloc : IsLocalization.Away (algebraMap R B s) B' := by
    refine IsLocalization.Away.mk _ ?_ ?_ ?_
    · rw [← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R (awaySubalgebra K s hs) B']
      exact (IsLocalization.Away.algebraMap_isUnit (S := (awaySubalgebra K s hs)) s).map _
    · intro b
      obtain ⟨⟨m, k, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
        (Submonoid.powers s) (Rₘ := (awaySubalgebra K s hs)) (b : L) b.2
      refine ⟨k, ⟨(s ^ k) • (b : L), hm⟩, ?_⟩
      apply Subtype.ext
      change (b : L) * algebraMap R L s ^ k = (s ^ k) • (b : L)
      rw [Algebra.smul_def, map_pow, mul_comm]
    · intro x y hxy
      exact ⟨0, by simpa using hf hxy⟩
  intro 𝔭 hp h0 hS P hP hlo
  have hsP : algebraMap R B s ∉ P := by
    intro hsP
    refine hS ⟨hp, h0, ?_⟩
    rw [hlo.over, Ideal.under, Ideal.mem_comap]
    exact hsP
  have hdisj : Disjoint (Submonoid.powers (algebraMap R B s) : Set B) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hsP (hP.mem_of_pow_mem k hk)
  let Q : Ideal B' := P.map (algebraMap B B')
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers (algebraMap R B s)) B' P hP hdisj
  have hQP : Q.comap (algebraMap B B') = P := IsLocalization.under_map_of_isPrime_disjoint
    (Submonoid.powers (algebraMap R B s)) B' hP hdisj
  let 𝔮 : Ideal (awaySubalgebra K s hs) := Q.comap (algebraMap (awaySubalgebra K s hs) B')
  have h𝔮 : 𝔮.IsPrime := Ideal.comap_isPrime _ _
  have h𝔮0 : 𝔮 ≠ ⊥ := by
    obtain ⟨p, hp𝔭, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    intro h
    have hmem : algebraMap R (awaySubalgebra K s hs) p ∈ 𝔮 := by
      change algebraMap (awaySubalgebra K s hs) B' (algebraMap R (awaySubalgebra K s hs) p) ∈ Q
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R B B']
      apply Ideal.mem_map_of_mem
      rw [hlo.over] at hp𝔭
      exact hp𝔭
    rw [h, Ideal.mem_bot] at hmem
    refine hp0 (IsFractionRing.injective R K ?_)
    rw [IsScalarTower.algebraMap_apply R (awaySubalgebra K s hs) K, hmem, map_zero, map_zero]
  have hUQ : Algebra.IsUnramifiedAt (awaySubalgebra K s hs) Q := h 𝔮 h𝔮 h𝔮0 Q hQ ⟨rfl⟩
  have : Algebra.FormallyUnramified R (awaySubalgebra K s hs) :=
    Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers s)
  have : Algebra.FormallyUnramified R (Localization.AtPrime Q) :=
    Algebra.FormallyUnramified.comp R (awaySubalgebra K s hs) _
  have : IsLocalization.AtPrime (Localization.AtPrime Q) P := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (algebraMap R B s)) (Localization.AtPrime Q) Q
    have hM : P.primeCompl = (Q.comap (algebraMap B B')).primeCompl := by
      ext x
      simp [Ideal.primeCompl, hQP]
    change IsLocalization P.primeCompl _
    rw [hM]
    exact this
  let e : Localization.AtPrime P ≃ₐ[B] Localization.AtPrime Q :=
    IsLocalization.algEquiv P.primeCompl _ _
  exact Algebra.FormallyUnramified.of_equiv (A := Localization.AtPrime Q) (e.restrictScalars R).symm

end PreimageFields
