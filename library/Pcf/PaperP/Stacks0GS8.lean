/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Pcf.Stacks.Common.EtaleNormal

/-!
# Stacks 0GS8, ring-level local-domain reduction

`formallyEtale_of_formallyUnramified_of_under_eq_bot`: let `A` be a normal domain and `B` a local
`A`-algebra, essentially of finite type and formally unramified, with a prime lying over `(0)`.
Then `B` is formally étale over `A`.

Proof: `B = S_q` with `S` of finite type. By the local structure of unramified algebras
(`Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn`) a standard étale `A`-algebra `E`
maps onto some `S_f`, hence `E_{Q'} → B` is surjective for `Q'` the preimage of the maximal ideal.
`E` is normal (Stacks 033C, `IsStacksNormalRing.of_etale`), so `E_{Q'}` is a domain. The preimage
in `E` of the prime of `B` over `(0)` and the minimal prime of `E` below `Q'` both lie over `(0)`
and are comparable, so they coincide since `E` is quasi-finite over `A`; this kills the kernel.
The conditional theorem isolates the domain property of standard étale localizations; the
normal-domain theorem obtains that property from normality. The geometric-unibranch case
requires the separate Stacks 0DQ1 implication.
-/

@[expose] public section

universe u

open Algebra

namespace Pcf.PaperP

/-- The local domain property for standard étale algebras over a ring.
Geometric unibranchness implies this property by Stacks 0DQ1. That
implication is not yet formalized here. -/
def StandardEtaleLocalDomain (A : Type u) [CommRing A] : Prop :=
  ∀ (P : StandardEtalePair A) (Q : Ideal P.Ring) [Q.IsPrime],
    IsDomain (Localization.AtPrime Q)

/-- The conditional ring-level step of Stacks 0GSC and 0GS8.
The geometric-unibranch-to-domain implication is a separate obligation.
Divergence from Stacks: this theorem assumes the standard étale
local-domain consequence instead of geometric unibranchness itself. -/
@[stacks 0GS8 "Conditional ring-level form: standard étale localizations are domains;
the geometric-unibranch implication (0DQ1) is not formalized here."]
theorem formallyEtale_of_formallyUnramified_of_under_eq_bot_of_standardEtaleLocalDomain
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsDomain A] [IsLocalRing B]
    [EssFiniteType A B] [FormallyUnramified A B]
    (hStd : StandardEtaleLocalDomain A) (Q : Ideal B) [Q.IsPrime]
    (hQ : Q.under A = ⊥) : FormallyEtale A B := by
  classical
  let S := EssFiniteType.subalgebra A B
  let q : Ideal S := (IsLocalRing.maximalIdeal B).comap (algebraMap S B)
  have hsub : EssFiniteType.submonoid A B = q.primeCompl := by
    ext s
    simp [EssFiniteType.submonoid, q, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsUnit.mem_submonoid_iff]
  have hloc : IsLocalization.AtPrime B q := by
    have := EssFiniteType.isLocalization A B
    rw [hsub] at this
    exact this
  have : IsUnramifiedAt A q := by
    let e : Localization.AtPrime q ≃ₐ[S] B := IsLocalization.algEquiv q.primeCompl _ _
    exact FormallyUnramified.of_equiv (e.restrictScalars A).symm
  obtain ⟨f, hfq, P, φ, hφ⟩ := IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := A) q
  have hfu : ∀ y : Submonoid.powers f, IsUnit (IsScalarTower.toAlgHom A S B y) := by
    rintro ⟨y, n, rfl⟩
    have : IsUnit (algebraMap S B f) := by
      by_contra h
      exact hfq h
    simpa using this.pow n
  let ψ0 : Localization.Away f →ₐ[A] B := IsLocalization.liftAlgHom hfu
  have hψ0 : ∀ s : S, ψ0 (algebraMap S _ s) = algebraMap S B s := fun s ↦ by
    simp [ψ0, IsLocalization.lift_eq]
  let E := P.Ring
  let ψ : E →ₐ[A] B := ψ0.comp φ
  let Q' : Ideal E := (IsLocalRing.maximalIdeal B).comap ψ
  let D := Localization.AtPrime Q'
  have hψu : ∀ y : Q'.primeCompl, IsUnit (ψ y) := fun y ↦ by
    by_contra h
    exact y.2 h
  let θ : D →ₐ[A] B := IsLocalization.liftAlgHom hψu
  have hθ : ∀ e : E, θ (algebraMap E D e) = ψ e := fun e ↦ by
    simp [θ, IsLocalization.lift_eq]
  have : IsDomain D := hStd P Q'
  have hsurj : Function.Surjective θ := by
    intro b
    obtain ⟨⟨s, m⟩, rfl⟩ := IsLocalization.mk'_surjective (EssFiniteType.submonoid A B) b
    obtain ⟨e1, he1⟩ := hφ (algebraMap S _ s)
    obtain ⟨e2, he2⟩ := hφ (algebraMap S _ (m : S))
    have h1 : ψ e1 = algebraMap S B s := by simp [ψ, he1, hψ0]
    have h2 : ψ e2 = algebraMap S B m := by simp [ψ, he2, hψ0]
    have hm : IsUnit (algebraMap S B m) := m.2
    have he2' : e2 ∈ Q'.primeCompl := by
      change ψ e2 ∉ IsLocalRing.maximalIdeal B
      rw [h2]
      exact (IsLocalRing.mem_maximalIdeal _).not.mpr (not_not.mpr hm)
    refine ⟨IsLocalization.mk' D e1 ⟨e2, he2'⟩, ?_⟩
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul, ← h1, ← h2, ← hθ, ← hθ, ← map_mul,
      IsLocalization.mk'_spec]
  let Pq : Ideal E := Q.comap ψ
  let Pmin : Ideal E := (⊥ : Ideal D).comap (algebraMap E D)
  have hPmin : Pmin.IsPrime := Ideal.comap_isPrime _ _
  have hle : Pmin ≤ Pq := fun e he ↦ by
    have : algebraMap E D e = 0 := by simpa [Pmin] using he
    change ψ e ∈ Q
    rw [← hθ, this, map_zero]
    exact Q.zero_mem
  have hPq : Pq.under A = ⊥ := by
    rw [← hQ]
    ext a
    simp [Pq, Ideal.under]
  have hPmin' : Pmin.under A = Pq.under A :=
    le_antisymm (hPq ▸ (Ideal.comap_mono hle).trans hPq.le) (hPq ▸ bot_le)
  have hEq : Pmin = Pq := QuasiFinite.eq_of_le_of_under_eq (R := A) Pmin Pq hle hPmin'
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨⟨e, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q'.primeCompl d
    have he : ψ e = 0 := by
      rw [← hθ, ← IsLocalization.mk'_spec D e s, map_mul, hd, zero_mul]
    have he' : e ∈ Pmin := hEq ▸ (show ψ e ∈ Q by rw [he]; exact Q.zero_mem)
    have he'' : algebraMap E D e = 0 := by simpa [Pmin] using he'
    change IsLocalization.mk' D e s = 0
    rw [IsLocalization.mk'_eq_mul_mk'_one, he'', zero_mul]
  have : FormallyEtale E D := FormallyEtale.of_isLocalization Q'.primeCompl
  have : FormallyEtale A D := FormallyEtale.comp A E D
  exact FormallyEtale.of_equiv (AlgEquiv.ofBijective θ ⟨hinj, hsurj⟩)

/-- A normal domain satisfies the standard étale local-domain condition. -/
theorem standardEtaleLocalDomain_of_isIntegrallyClosed
    (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    StandardEtaleLocalDomain A := by
  intro P Q _
  have hEn : Pcf.Stacks.IsStacksNormalRing P.Ring :=
    Pcf.Stacks.IsStacksNormalRing.of_etale P.Ring
      (Pcf.Stacks.IsStacksNormalRing.of_isDomain (R := A))
  exact hEn.isDomain_atPrime ⟨Q, inferInstance⟩

/-- **Stacks 0GS8, ring-level special case.** A local, essentially finite type, formally
unramified algebra `B` over a normal domain `A`, having a prime over `(0)`, is formally étale. -/
@[stacks 0GS8 "Ring-level special case: normal base; the specialization `x' ⤳ x` is a prime of \
`B` over `(0)`."]
theorem formallyEtale_of_formallyUnramified_of_under_eq_bot {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing B]
    [EssFiniteType A B] [FormallyUnramified A B] (Q : Ideal B) [Q.IsPrime]
    (hQ : Q.under A = ⊥) : FormallyEtale A B := by
  exact formallyEtale_of_formallyUnramified_of_under_eq_bot_of_standardEtaleLocalDomain
    (standardEtaleLocalDomain_of_isIntegrallyClosed A) Q hQ

#print axioms formallyEtale_of_formallyUnramified_of_under_eq_bot_of_standardEtaleLocalDomain
#print axioms standardEtaleLocalDomain_of_isIntegrallyClosed
#print axioms formallyEtale_of_formallyUnramified_of_under_eq_bot

end Pcf.PaperP
