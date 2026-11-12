/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ArithModelDefs
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Smooth.Flat
public import Pcf.Stacks.Common.EtaleRegular
public import PreimageFields.Compositum
public import Pcf.Stacks.Abhyankar.FiniteNormalization
public import Mathlib.RingTheory.Etale.Descent

/-!
# Abhyankar on the model and residue fields (`latex/preimage-fields.tex` l.498–536,
`lem:abhyankar`), G3 of the arithmetic core

Ring-level form, on `𝒱 = Spec A`, `𝒟 = V(t)`, `W = Spec F → 𝒱 ∖ 𝒟 = Spec A[1/t]`, with
`N` the integral closure of `A` in `F` (so `Spec N` is the normalization `𝒱̃` of `𝒱` in `W`)
and `H = N/√(tN)` (so `Spec H = π⁻¹(𝒟)_red`).

* `abhyankar_reducedFibre` (proved) — `lem:abhyankar` (Stacks `0EYG`, `0EYH`): `H` is
  finite étale over `A/tA`.
* `charZero_residueField_of_curveModel` (proved) — tameness on the model (l.498–506): every
  height-one prime of `A` containing `t` has residue field of characteristic zero.
* `exists_residueField_hom_of_etaleModel` (proved) — normalization commutes with localization
  (Stacks `0307`) and the residue fields of `Ṽₙ` over `a` are generic residue fields of `H`
  (l.517–522).
* `finiteEtale_residueField_isUnramified` (proved) — residue fields of a finite étale `O`-algebra at
  primes over `(0)` are unramified at every nonzero prime of `O` (l.522–530, Stacks `09E9`).
* `residueField_isUnramified_of_etaleModel` — **G3**, assembled from the above.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace PreimageFields

/-! ### Étale-local tools for the reduced fibre -/

section EtaleLocal

open Pcf.Stacks

open Pcf.Stacks Pcf.Stacks.SchemeLevel Pcf.Stacks.SchemeLevel.AffineTame in
/-- **The chart is tame when the residue fields of height-one primes on `V(a)` have
characteristic zero** (Stacks `0BSE`, `09E9`): at such a prime `𝔭`, `R_𝔭` is a DVR, every
positive integer is a unit of `R_𝔭`, and the integral closure of `R_𝔭` in the finite étale
`K_𝔭 ⊗_R B` is finite, so `isTamelyRamifiedAt_of_isUnit_natCast` applies. Variant of
`isTamelyRamifiedAlongDivisor_of_isUnit_natCast` with a pointwise hypothesis. -/
theorem isTamelyRamifiedAlongDivisor_of_charZero {R : Type u} [CommRing R] [IsNoetherianRing R]
    (a : R) (Ra : Type u) [CommRing Ra] [Algebra R Ra] [IsLocalization.Away a Ra]
    (B : Type u) [CommRing B] [Algebra Ra B] [Algebra R B] [IsScalarTower R Ra B]
    (ha : a ∈ nonZeroDivisors R)
    [IsRegularRing (R ⧸ Ideal.span {a})] [Module.Finite Ra B] [Algebra.Etale Ra B]
    (htame : ∀ (𝔭 : Ideal R) [𝔭.IsPrime], a ∈ 𝔭 → ringKrullDim (Localization.AtPrime 𝔭) = 1 →
      CharZero 𝔭.ResidueField) : IsTamelyRamifiedAlongDivisor a B := by
  intro p hp hap hdim
  set Rp := Localization.AtPrime p
  have : IsRegularLocalRing Rp :=
    Pcf.Stacks.isRegularLocalRing_atPrime_of_regular_principal_quotient a ha p hap
  have : IsDomain Rp := Pcf.Vendor.isDomain_of_isRegularLocalRing _
  have : IsIntegrallyClosed Rp := Pcf.Stacks.isIntegrallyClosed_of_isRegularLocalRing _
  set K := FractionRing Rp
  set L := K ⊗[R] B
  have : Algebra.Etale R Ra := Algebra.Etale.of_isLocalizationAway a
  have : Algebra.Etale R B := Algebra.Etale.comp R Ra B
  have haK : IsUnit (algebraMap R K a) := by
    rw [IsScalarTower.algebraMap_apply R Rp K]
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (IsLocalization.map_nonZeroDivisors_le p.primeCompl Rp ⟨a, ha, rfl⟩)).isUnit
  let φ : Ra →+* K := IsLocalization.Away.lift a haK
  let ψ : B →+* L := (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := B)).toRingHom
  have hcomp : (algebraMap K L).comp φ = ψ.comp (algebraMap Ra B) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext r
    simp only [RingHom.comp_apply, φ, IsLocalization.Away.lift, IsLocalization.lift_eq, ψ]
    rw [← IsScalarTower.algebraMap_apply R Ra B]
    change algebraMap K L (algebraMap R K r) =
      (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := B)) (algebraMap R B r)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have : Algebra.IsIntegral Ra B := Algebra.IsIntegral.of_finite Ra B
  have hint : Algebra.IsIntegral K L := by
    constructor
    intro x
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => exact hx.add hz
    | tmul k b =>
      have h2 : IsIntegral K (ψ b) :=
        IsIntegral.map_of_comp_eq φ ψ hcomp (Algebra.IsIntegral.isIntegral b)
      have e : k ⊗ₜ[R] b = k • ((1 : K) ⊗ₜ[R] b) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      exact h2.smul k
  have : Module.Finite K L := Algebra.IsIntegral.finite
  have : Module.Finite Rp (integralClosure Rp L) :=
    finite_integralClosure_of_etale_fractionRing Rp L
  have hc : CharZero p.ResidueField := htame p hap hdim
  have hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Rp) := fun n hn ↦ by
    by_contra h
    have hm : (n : Rp) ∈ IsLocalRing.maximalIdeal Rp := h
    have h0 : IsLocalRing.residue Rp (n : Rp) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hm
    rw [map_natCast] at h0
    exact hn (Nat.cast_eq_zero.mp h0)
  intro m hm
  exact Pcf.Stacks.isTamelyRamifiedAt_of_isUnit_natCast Rp (integralClosure Rp L) hunit _

/-- Faithfully flat: `R_g → R_g ⊗_R C` when every prime of `D(g)` is under a prime of `C`. -/
theorem faithfullyFlat_away_tensor {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
    [Module.Flat R C] (g : R)
    (hsurj : ∀ p : Ideal R, p.IsPrime → g ∉ p →
      ∃ q : Ideal C, q.IsPrime ∧ q.comap (algebraMap R C) = p) :
    Module.FaithfullyFlat (Localization.Away g) (Localization.Away g ⊗[R] C) := by
  let Rg := Localization.Away g
  let T := Rg ⊗[R] C
  let _ : Algebra C T := Algebra.TensorProduct.rightAlgebra
  refine Module.FaithfullyFlat.of_comap_surjective ?_
  intro P
  let p := P.asIdeal.comap (algebraMap R Rg)
  have hgp : g ∉ p := fun h =>
    P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit g))
  obtain ⟨q, hq, hqp⟩ := hsurj p inferInstance hgp
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid C (Submonoid.powers g) : Set C) q := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ hmem
    apply hgp
    have : algebraMap R C (g ^ n) ∈ q := hmem
    rw [← Ideal.mem_comap, hqp] at this
    exact (inferInstance : p.IsPrime).mem_of_pow_mem n this
  let Q : Ideal T := q.map (algebraMap C T)
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ T q hq hdisj
  refine ⟨⟨Q, hQ⟩, ?_⟩
  ext1
  change Q.comap (algebraMap Rg T) = P.asIdeal
  have hR : (Q.comap (algebraMap Rg T)).under R = p := by
    change (Q.comap (algebraMap Rg T)).comap (algebraMap R Rg) = p
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R C T,
      ← Ideal.comap_comap]
    change (Q.under C).comap (algebraMap R C) = p
    rw [IsLocalization.under_map_of_isPrime_disjoint _ T hq hdisj, hqp]
  rw [← IsLocalization.map_under (Submonoid.powers g) Rg (Q.comap (algebraMap Rg T)), hR]
  exact IsLocalization.map_under (Submonoid.powers g) Rg P.asIdeal

/-- **Étale descends along étale neighbourhoods** (Stacks `02VN` with `02LA`, affine form): if
`S` is of finite presentation over `R` and every point of `Spec R` is in the image of an étale
`R → C` with `C ⊗_R S` étale over `C`, then `S` is étale over `R`. -/
theorem etale_of_forall_exists_etale_baseChange {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FinitePresentation R S]
    (h : ∀ p : PrimeSpectrum R, ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C),
      Algebra.Etale R C ∧ (∃ q : PrimeSpectrum C, q.asIdeal.comap (algebraMap R C) = p.asIdeal) ∧
        Algebra.Etale C (C ⊗[R] S)) :
    Algebra.Etale R S := by
  rw [← Algebra.etaleLocus_eq_univ_iff_etale]
  refine Set.eq_univ_of_forall fun Q ↦ ?_
  obtain ⟨C, _, _, hC, ⟨q, hq⟩, hCS⟩ := h (PrimeSpectrum.comap (algebraMap R S) Q)
  have hopen : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R C))) := by
    rw [← Set.image_univ]
    exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation _ isOpen_univ
  have hp : PrimeSpectrum.comap (algebraMap R S) Q ∈
      Set.range (PrimeSpectrum.comap (algebraMap R C)) := ⟨q, PrimeSpectrum.ext hq⟩
  obtain ⟨_, ⟨g, rfl⟩, hpg, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hopen
  let Rg := Localization.Away g
  let T := Rg ⊗[R] C
  have hff : Module.FaithfullyFlat Rg T := by
    refine faithfullyFlat_away_tensor g fun p hp hgp ↦ ?_
    obtain ⟨q', hq'⟩ := hsub (show (⟨p, hp⟩ : PrimeSpectrum R) ∈
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) from hgp)
    exact ⟨q'.asIdeal, q'.isPrime, congrArg PrimeSpectrum.asIdeal hq'⟩
  let _ : Algebra C T := Algebra.TensorProduct.rightAlgebra
  have : Algebra.Etale T (T ⊗[C] (C ⊗[R] S)) := inferInstance
  have e : T ⊗[Rg] (Rg ⊗[R] S) ≃ₐ[T] T ⊗[C] (C ⊗[R] S) :=
    (Algebra.TensorProduct.cancelBaseChange R Rg T T S).trans
      (Algebra.TensorProduct.cancelBaseChange R C T T S).symm
  have : Algebra.Etale T (T ⊗[Rg] (Rg ⊗[R] S)) :=
    Algebra.Etale.of_equiv (A := T ⊗[C] (C ⊗[R] S)) e.symm
  have : Algebra.Etale Rg (Rg ⊗[R] S) := Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat T
  have : Algebra.FormallyEtale R (Rg ⊗[R] S) := Algebra.FormallyEtale.comp R Rg _
  let e2 : Rg ⊗[R] S ≃ₐ[R] Localization.Away (algebraMap R S g) :=
    (Algebra.TensorProduct.comm R Rg S).trans
      ((IsLocalization.Away.tensorEquiv S g Rg).restrictScalars R)
  have : Algebra.FormallyEtale R (Localization.Away (algebraMap R S g)) :=
    Algebra.FormallyEtale.of_equiv e2
  refine Algebra.basicOpen_subset_etaleLocus_iff.mpr this ?_
  exact hpg

/-- The reduced root divisor of `∏ R[x]/(x^{e_i} - u_i a)` is `∏ R/(a)`, compatibly with `R`. -/
theorem standardCoversReducedDivisorQuotientEquiv_algebraMap {R : Type u} [CommRing R]
    {ι : Type} [Finite ι] (u : ι → Rˣ) (a : R) (e : ι → ℕ) (he : ∀ i, 1 ≤ e i) (r : R) :
    standardCoversReducedDivisorQuotientEquiv u a e he
      (Ideal.Quotient.mk _ (algebraMap R _ r)) = fun _ ↦ Ideal.Quotient.mk _ r := by
  funext i
  change (Pcf.LocalModel.quotientRootEquiv (u i) a (he i))
    (algebraMap R _ r) = _
  rw [AlgEquiv.commutes]
  rfl

end EtaleLocal

/-! ### The reduced fibre `H = N/√(tN)` -/

section ReducedFibre

variable {A : Type u} [CommRing A] (t : A) (F : Type u) [CommRing F] [Algebra A F]

/-- The ideal `√(tN)` of `N = integralClosure A F`. -/
abbrev reducedFibreIdeal : Ideal (integralClosure A F) :=
  (Ideal.span {algebraMap A (integralClosure A F) t}).radical

/-- `H = N/√(tN)`, the coordinate ring of `π⁻¹(𝒟)_red` for the normalization
`π : Spec N → Spec A`. -/
abbrev reducedFibre : Type u := integralClosure A F ⧸ reducedFibreIdeal t F

theorem span_le_comap_reducedFibreIdeal :
    Ideal.span {t} ≤ (reducedFibreIdeal t F).comap (algebraMap A (integralClosure A F)) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
  exact Ideal.le_radical (Ideal.subset_span rfl)

/-- `H` as an `A/tA`-algebra. -/
@[instance_reducible]
noncomputable def reducedFibreAlgebra : Algebra (A ⧸ Ideal.span {t}) (reducedFibre t F) :=
  Ideal.Quotient.algebraQuotientOfLEComap (span_le_comap_reducedFibreIdeal t F)

-- The chain of tensor-product isomorphisms below needs more than the default heartbeats.
set_option maxHeartbeats 400000 in
open Pcf.Stacks Pcf.Stacks.SchemeLevel in
/-- At a stage `A'` of the étale-local structure, where `A' ⊗_A N ≅ ∏ A'[x]/(x^{e_i} - u_i t)`,
the base change of `H = N/√(tN)` to `C = (A/tA) ⊗_A A'` is `C^n`, hence étale over `C`. -/
theorem etale_baseChange_reducedFibre [IsNoetherianRing (integralClosure A F)]
    {A' : Type u} [CommRing A'] [Algebra A A'] [Algebra.Etale A A'] [IsNoetherianRing A']
    [IsRegularRing (A' ⧸ Ideal.span {algebraMap A A' t})] {n : ℕ} (e : Fin n → ℕ)
    (u : Fin n → A'ˣ) (he : ∀ i, 1 ≤ e i)
    (E : A' ⊗[A] integralClosure A F ≃ₐ[A']
      ∀ i, AdjoinRoot (Pcf.LocalModel.localPoly (u i) (algebraMap A A' t) (e i))) :
    letI := reducedFibreAlgebra t F
    Algebra.Etale ((A ⧸ Ideal.span {t}) ⊗[A] A')
      (((A ⧸ Ideal.span {t}) ⊗[A] A') ⊗[A ⧸ Ideal.span {t}] reducedFibre t F) := by
  let _ := reducedFibreAlgebra t F
  let N := integralClosure A F
  let I := reducedFibreIdeal t F
  let B0 := A ⧸ Ideal.span {t}
  let H := reducedFibre t F
  let t' := algebraMap A A' t
  let K := A' ⧸ Ideal.span {t'}
  let Cst := ∀ i, AdjoinRoot (Pcf.LocalModel.localPoly (u i) t' (e i))
  let M := A' ⊗[A] N
  let C := B0 ⊗[A] A'
  have : IsScalarTower A B0 H := IsScalarTower.of_algebraMap_eq' rfl
  -- `I M` is radical
  have hIred : IsReduced (N ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_isRadical _)
  have hTred : IsReduced ((N ⧸ I) ⊗[A] A') := isReduced_of_etale (N ⧸ I) ((N ⧸ I) ⊗[A] A')
  let qe : A' ⊗[A] (N ⧸ I) ≃ₐ[A'] M ⧸ I.map (Algebra.TensorProduct.includeRight : N →ₐ[A] M) :=
    Algebra.TensorProduct.tensorQuotientEquiv (R := A) A' N A' I
  have hrad : (I.map (Algebra.TensorProduct.includeRight : N →ₐ[A] M)).IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced]
    exact isReduced_of_injective
      ((Algebra.TensorProduct.comm A A' (N ⧸ I)).toRingEquiv.toRingHom.comp
        qe.symm.toRingEquiv.toRingHom)
      ((Algebra.TensorProduct.comm A A' (N ⧸ I)).injective.comp qe.symm.injective)
  have hspanM : (Ideal.span {algebraMap A N t}).map
      (Algebra.TensorProduct.includeRight : N →ₐ[A] M) = Ideal.span {algebraMap A M t} := by
    rw [Ideal.map_span, Set.image_singleton, AlgHom.commutes]
  have hK : I.map (Algebra.TensorProduct.includeRight : N →ₐ[A] M) =
      (Ideal.span {algebraMap A M t}).radical := by
    apply le_antisymm
    · rw [← hspanM]; exact Ideal.map_radical_le _
    · rw [← hrad.radical]
      apply Ideal.radical_mono
      rw [← hspanM]
      exact Ideal.map_mono Ideal.le_radical
  have hKred : IsReduced K := isReduced_of_isRegularRing
  have hEt : E (algebraMap A M t) = algebraMap A' Cst t' := by
    rw [IsScalarTower.algebraMap_apply A A' M, E.commutes]
  have hJ : standardCoversReducedDivisorIdeal u t' e =
      (I.map (Algebra.TensorProduct.includeRight : N →ₐ[A] M)).map (E : M →+* Cst) := by
    have hk : RingHom.ker (E : M →+* Cst) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp E.injective
    rw [hK, Ideal.map_radical_of_surjective (f := (E : M →+* Cst)) E.surjective
      (by rw [hk]; exact bot_le), Ideal.map_span, Set.image_singleton]
    change _ = (Ideal.span {E (algebraMap A M t)}).radical
    rw [hEt, standardCovers_radical_span_algebraMap_eq_reducedDivisorIdeal u t' e he]
  -- the ring isomorphism `C ⊗_{B0} H ≅ K^n`
  let β : C ⊗[B0] H ≃+* (Fin n → K) :=
    (Algebra.TensorProduct.comm B0 C H).toRingEquiv.trans <|
    (Algebra.TensorProduct.cancelBaseChange A B0 H H A').toRingEquiv.trans <|
    (Algebra.TensorProduct.comm A H A').toRingEquiv.trans <|
    qe.toRingEquiv.trans <|
    (Ideal.quotientEquivAlg _ _ E hJ).toRingEquiv.trans <|
    standardCoversReducedDivisorQuotientEquiv u t' e he
  have hspan : Ideal.span {t'} = (Ideal.span {t}).map (algebraMap A A') := by
    rw [Ideal.map_span, Set.image_singleton]
  let α : K ≃+* C :=
    (Ideal.quotEquivOfEq hspan).trans <|
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' (Ideal.span {t})).toRingEquiv.trans
      (Algebra.TensorProduct.comm A A' B0).toRingEquiv
  let Ψ0 : C ⊗[B0] H ≃+* (Fin n → C) := β.trans (RingEquiv.piCongrRight fun _ ↦ α)
  have hα : ∀ a : A', α (Ideal.Quotient.mk _ a) = (1 : B0) ⊗ₜ[A] a := by
    intro a
    change Algebra.TensorProduct.comm A A' B0
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' (Ideal.span {t})
        (Ideal.Quotient.mk _ a)) = _
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
    rfl
  have h1 : ∀ a : A', Ψ0 (((1 : B0) ⊗ₜ[A] a : C) ⊗ₜ[B0] (1 : H)) =
      fun _ ↦ ((1 : B0) ⊗ₜ[A] a : C) := by
    intro a
    have hβ : β (((1 : B0) ⊗ₜ[A] a : C) ⊗ₜ[B0] (1 : H)) = fun _ ↦ Ideal.Quotient.mk _ a := by
      simp only [β, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
      rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul,
        Algebra.TensorProduct.comm_tmul]
      have h2 : qe (a ⊗ₜ[A] (1 : N ⧸ I)) = Ideal.Quotient.mk _ (a ⊗ₜ[A] (1 : N)) :=
        Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul (R := A) A' N A' I a 1
      have h3 : a ⊗ₜ[A] (1 : N) = algebraMap A' M a := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [h2, h3]
      have h4 := Ideal.quotientEquivAlg_mk (I := I.map (Algebra.TensorProduct.includeRight :
        N →ₐ[A] M)) (J := standardCoversReducedDivisorIdeal u t' e) E hJ (algebraMap A' M a)
      rw [h4, AlgEquiv.commutes]
      exact standardCoversReducedDivisorQuotientEquiv_algebraMap u t' e he a
    funext i
    change α (β _ i) = _
    rw [hβ]
    exact hα a
  have h2 : ∀ x : C, Ψ0 (x ⊗ₜ[B0] (1 : H)) = fun _ ↦ x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, hx, hy]; rfl
    | tmul b a =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
      have : (Ideal.Quotient.mk (Ideal.span {t}) r : B0) = r • (1 : B0) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [this, TensorProduct.smul_tmul]
      exact h1 _
  let Ψ : C ⊗[B0] H ≃ₐ[C] (Fin n → C) := AlgEquiv.ofRingEquiv (f := Ψ0) fun x ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, h2]
    rfl
  exact Algebra.Etale.of_equiv Ψ.symm

/-- **`lem:abhyankar`, ring form** (l.375–404; Stacks `0EYG`, `0EYH`). Let `A` be Noetherian,
`t ∈ A` a nonzerodivisor with `A/tA` regular (so `𝒟 = V(t)` is a regular effective Cartier
divisor), such that every height-one prime `𝔭 ∋ t` has residue field of characteristic zero
(so every finite étale `W → 𝒱 ∖ 𝒟` is tamely ramified in codimension one, Stacks `0BSE`,
`09E9`). If `F` is finite étale over `A[1/t]` and `N` is the integral closure of `A` in `F`,
then `H = N/√(tN)` is finite étale over `A/tA`.

Proof (Stacks `0EYH`): the residue-characteristic-zero hypothesis makes the chart tame in
codimension one (`isTamelyRamifiedAlongDivisor_of_charZero`), so `0EYG` gives at every point of
`V(t)` an étale neighbourhood `A → A'` with `A' ⊗_A N ≅ ∏ A'[x]/(x^{e_i} - u_i t)`
(`Pcf.Stacks.SchemeLevel.hasLocalizedStandardCoverAt_of_tame`,
`Pcf.Stacks.SchemeLevel.nonempty_baseChange_integralClosure_algEquiv`), and `N` is finite
(`Pcf.Stacks.SchemeLevel.integralClosure_finite`). Reduction commutes with the étale base
change (`033B`), and the reduced root divisor of each piece is `A'/t`, so `(A/tA) ⊗_A A'`
splits `H` (`etale_baseChange_reducedFibre`); étaleness descends along these étale
neighbourhoods by faithfully flat descent on basic opens (`etale_of_forall_exists_etale_baseChange`,
Stacks `02VN`). -/
@[stacks 0EYH "reduced-fibre consequence, `lem:abhyankar` of preimage-fields.tex"]
theorem abhyankar_reducedFibre [IsNoetherianRing A] [Algebra (Localization.Away t) F]
    [IsScalarTower A (Localization.Away t) F] [Module.Finite (Localization.Away t) F]
    [Algebra.Etale (Localization.Away t) F] (ht : t ∈ nonZeroDivisors A)
    (hreg : IsRegularRing (A ⧸ Ideal.span {t}))
    (htame : ∀ (𝔭 : Ideal A) [𝔭.IsPrime], t ∈ 𝔭 → ringKrullDim (Localization.AtPrime 𝔭) = 1 →
      CharZero 𝔭.ResidueField) :
    letI := reducedFibreAlgebra t F
    Module.Finite (A ⧸ Ideal.span {t}) (reducedFibre t F) ∧
      Algebra.Etale (A ⧸ Ideal.span {t}) (reducedFibre t F) := by
  let _ := reducedFibreAlgebra t F
  let N := integralClosure A F
  let B0 := A ⧸ Ideal.span {t}
  let H := reducedFibre t F
  have : IsScalarTower A B0 H := IsScalarTower.of_algebraMap_eq' rfl
  have hchart : Pcf.Stacks.SchemeLevel.IsTamelyRamifiedAlongDivisor t F :=
    isTamelyRamifiedAlongDivisor_of_charZero t (Localization.Away t) F ht htame
  have hloc : ∀ y : PrimeSpectrum A, t ∈ y.asIdeal →
      Pcf.Stacks.SchemeLevel.HasLocalizedStandardCoverAt t F y :=
    fun y hy ↦ Pcf.Stacks.SchemeLevel.hasLocalizedStandardCoverAt_of_tame t ht
      (Localization.Away t) F hchart y hy fun S _ _ b ↦ Pcf.Stacks.abhyankarLemmaTameOfFinite _ S b
  have hN : Module.Finite A N :=
    Pcf.Stacks.SchemeLevel.integralClosure_finite t (Localization.Away t) F ht hloc
  have : IsNoetherianRing N := Algebra.FiniteType.isNoetherianRing A N
  have : Module.Finite A H := Module.Finite.trans N H
  have hfin : Module.Finite B0 H := Module.Finite.of_restrictScalars_finite A B0 H
  refine ⟨hfin, ?_⟩
  have : Algebra.FinitePresentation B0 H :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine etale_of_forall_exists_etale_baseChange fun p ↦ ?_
  let y : PrimeSpectrum A := ⟨p.asIdeal.comap (algebraMap A B0), Ideal.comap_isPrime _ _⟩
  have hy : t ∈ y.asIdeal := by
    change algebraMap A B0 t ∈ p.asIdeal
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self t)]
    exact p.asIdeal.zero_mem
  obtain ⟨A', _, _, hAet, ⟨y', hy'⟩, hAN, hAa, hAreg, n, e, u, he, -, ⟨g⟩⟩ := hloc y hy
  obtain ⟨E⟩ := Pcf.Stacks.SchemeLevel.nonempty_baseChange_integralClosure_algEquiv t
    (Localization.Away t) F hAa e u he g
  obtain ⟨Q, hQ, hQp⟩ :=
    Pcf.Stacks.SchemeLevel.exists_isPrime_tensorProduct_comap_eq (S := B0) p.asIdeal
      y'.asIdeal hy'.symm
  exact ⟨B0 ⊗[A] A', inferInstance, inferInstance, inferInstance, ⟨⟨Q, hQ⟩, hQp⟩,
    etale_baseChange_reducedFibre t F e u he E⟩

end ReducedFibre

/-! ### Residue fields of finite étale algebras over a Dedekind domain -/

/-- **Residue fields of a finite étale `O`-algebra are unramified** (l.522–530, Stacks `09E9`).
Let `O` be a Dedekind domain with fraction field `K`, `H` a finite étale `O`-algebra, and
`g : H → L` an `O`-algebra map to a field over `K` which is generically surjective (every
element of `L` is `g h / o` with `0 ≠ o ∈ O`), i.e. `L = κ(Q)` for the prime `Q = ker g` over
`(0)`. Then `L/K` is finite and every nonzero prime of `O` is unramified in the integral
closure of `O` in `L`.

Proof: the image `A' = g(H) ⊆ L` is finite over `O` with fraction field `L`, and formally
unramified over `O` (a quotient of the étale `H`); so at every prime over a nonzero `𝔭` it is
a DVR, hence equal to the integral closure there (`isUnramifiedAt_of_subalgebra`), which is
therefore unramified (`09E9`). The source's route via `033M` (`H` normal) is not needed. -/
@[stacks 09E9 "unramified clause, for the integral closure of `O` in a generic residue field \
  of a finite étale `O`-algebra"]
theorem finiteEtale_residueField_isUnramified {O K H L : Type u} [CommRing O]
    [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing H]
    [Algebra O H] [Module.Finite O H] [Algebra.Etale O H] [Field L] [Algebra K L] [Algebra O L]
    [IsScalarTower O K L] (g : H →ₐ[O] L)
    (hg : ∀ x : L, ∃ (h : H) (o : O), o ≠ 0 ∧ algebraMap O L o * x = g h) :
    FiniteDimensional K L ∧ ∀ 𝔮 : Ideal O, 𝔮.IsPrime → 𝔮 ≠ ⊥ →
      Algebra.IsUnramifiedIn (integralClosure O L) 𝔮 := by
  have hinj : Function.Injective (algebraMap O L) := by
    rw [IsScalarTower.algebraMap_eq O K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective O K)
  let A' : Subalgebra O L := g.range
  have hfin : Module.Finite O A' :=
    Module.Finite.of_surjective g.rangeRestrict.toLinearMap g.rangeRestrict_surjective
  have hfrac : ∀ x : L, ∃ r : O, r ≠ 0 ∧ algebraMap O L r * x ∈ A' := by
    intro x
    obtain ⟨h, o, ho, hx⟩ := hg x
    exact ⟨o, ho, hx ▸ ⟨h, rfl⟩⟩
  refine ⟨?_, ?_⟩
  · classical
    obtain ⟨s, hs⟩ := hfin.fg_top
    refine ⟨⟨s.image Subtype.val, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨r, hr, hx⟩ := hfrac x
    have hmem : algebraMap O L r * x ∈
        Submodule.span O ((s.image Subtype.val : Finset L) : Set L) := by
      have := Submodule.span_image (s := (s : Set A')) A'.val.toLinearMap
      rw [Finset.coe_image]
      erw [this]
      exact ⟨⟨_, hx⟩, hs ▸ Submodule.mem_top, rfl⟩
    have hmem' := Submodule.span_le_restrictScalars O K _ hmem
    have hr' : algebraMap O K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hr
    have : x = (algebraMap O K r)⁻¹ • (algebraMap O L r * x) := by
      rw [Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply O K L, ← map_mul,
        inv_mul_cancel₀ hr', map_one, one_mul]
    rw [this]
    exact Submodule.smul_mem _ _ hmem'
  · intro 𝔮 h𝔮 h0 P hP hlo
    have hA : A' ≤ integralClosure O L := by
      rintro _ ⟨h, rfl⟩
      exact (Algebra.IsIntegral.isIntegral h).map g
    let Q : Ideal A' := P.comap (Subalgebra.inclusion hA)
    have : Q.IsPrime := Ideal.comap_isPrime _ _
    let _ : Algebra H A' := g.rangeRestrict.toRingHom.toAlgebra
    have : IsScalarTower O H A' :=
      IsScalarTower.of_algebraMap_eq fun o ↦ (g.rangeRestrict.commutes o).symm
    have : Algebra.FormallyUnramified H A' :=
      Algebra.FormallyUnramified.of_surjective (Algebra.ofId H A') g.rangeRestrict_surjective
    have : Algebra.FormallyUnramified O A' := Algebra.FormallyUnramified.comp O H A'
    have : Algebra.FormallyUnramified A' (Localization.AtPrime Q) :=
      Algebra.FormallyUnramified.of_isLocalization Q.primeCompl
    have : Algebra.IsUnramifiedAt O Q := Algebra.FormallyUnramified.comp O A' _
    exact isUnramifiedAt_of_subalgebra hinj A' hA hfrac h0 P Q rfl

/-! ### The model -/

section Model

variable {O K C : Type u} [CommRing O] [Field K] [CommRing C] [Algebra O K] [Algebra K C]
  [Algebra O C] [IsScalarTower O K C] {t : C}

/-- `F` as an `A`-algebra, through `A → A[1/t] → F`. -/
@[instance_reducible]
noncomputable def CurveModel.EtaleModel.algebraA {M : CurveModel O C t} {E : Type u}
    [CommRing E] [Algebra C E] (W : M.EtaleModel E) : Algebra M.A W.F :=
  ((algebraMap (Localization.Away M.t') W.F).comp (algebraMap M.A _)).toAlgebra

theorem CurveModel.EtaleModel.isScalarTower {M : CurveModel O C t} {E : Type u} [CommRing E]
    [Algebra C E] (W : M.EtaleModel E) :
    letI := W.algebraA
    IsScalarTower M.A (Localization.Away M.t') W.F :=
  letI := W.algebraA
  IsScalarTower.of_algebraMap_eq' rfl

omit [Algebra K C] [IsScalarTower O K C] in
/-- **Tameness on the model** (l.498–506). For a curve model `A` (`A/tA` finite étale over the
Dedekind domain `O`, `t ≠ 0`), every height-one prime `𝔭 ∋ t` of `A` lies over `(0) ⊂ O`, so
its residue field contains `K` and has characteristic zero.

Proof: a prime `𝔭 ∋ t` over a nonzero prime of `O` strictly contains a prime of `A` over
`(0)` containing `t` (going down for the flat `O → A/tA`), which is nonzero, so `𝔭` would have
height `≥ 2`. -/
theorem charZero_residueField_of_curveModel [IsDedekindDomain O] [IsFractionRing O K]
    [CharZero K] [IsDomain C] (M : CurveModel O C t) (ht : t ≠ 0) (𝔭 : Ideal M.A)
    [𝔭.IsPrime] (ht𝔭 : M.t' ∈ 𝔭) (hdim : ringKrullDim (Localization.AtPrime 𝔭) = 1) :
    CharZero 𝔭.ResidueField := by
  have := M.finite
  have := M.etale
  have : CharZero O := (algebraMap O K).charZero_iff (IsFractionRing.injective O K) |>.mpr ‹_›
  suffices h0 : 𝔭.comap (algebraMap O M.A) = ⊥ by
    refine charZero_of_injective_ringHom
      (f := (algebraMap M.A 𝔭.ResidueField).comp (algebraMap O M.A)) ?_
    rw [injective_iff_map_eq_zero]
    intro o ho
    have : o ∈ 𝔭.comap (algebraMap O M.A) := by
      rw [Ideal.mem_comap, ← Ideal.ker_algebraMap_residueField 𝔭, RingHom.mem_ker]
      exact ho
    rwa [h0, Ideal.mem_bot] at this
  by_contra hne
  let I : Ideal M.A := Ideal.span {M.t'}
  let π := Ideal.Quotient.mk I
  have hI : I ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).mpr ht𝔭
  have hker : RingHom.ker π ≤ 𝔭 := by rw [Ideal.mk_ker]; exact hI
  let 𝔮 : Ideal O := 𝔭.comap (algebraMap O M.A)
  let 𝔭b : Ideal (M.A ⧸ I) := 𝔭.map π
  have h𝔭b : 𝔭b.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : 𝔭b.comap π = 𝔭 := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, sup_eq_left]
    exact le_trans (Ideal.comap_mono bot_le) hker
  have : 𝔭b.LiesOver 𝔮 := ⟨by
    change 𝔭.comap (algebraMap O M.A) = _
    rw [Ideal.under, ← hcomap, Ideal.comap_comap]
    rfl⟩
  have h𝔮 : (⊥ : Ideal O) < 𝔮 := bot_lt_iff_ne_bot.mpr hne
  have : Algebra.HasGoingDown O (M.A ⧸ I) := Algebra.HasGoingDown.of_flat
  obtain ⟨Pb, hPb, hPbp, hPblo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt 𝔭b h𝔮
  let 𝔭' : Ideal M.A := Pb.comap π
  have h𝔭' : 𝔭'.IsPrime := Ideal.comap_isPrime _ _
  have hlt : 𝔭' < 𝔭 := by
    refine lt_of_le_of_ne (hcomap ▸ Ideal.comap_mono hPb.le) fun h ↦ hPb.ne ?_
    rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective Pb]
    change 𝔭'.map π = _
    rw [h]
  have hbot : (⊥ : Ideal M.A) < 𝔭' := by
    refine bot_lt_iff_ne_bot.mpr fun h ↦ ht ?_
    have : M.t' ∈ 𝔭' := by
      rw [Ideal.mem_comap]
      have : π M.t' = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [this]
      exact Pb.zero_mem
    rw [h, Ideal.mem_bot] at this
    exact congrArg Subtype.val this
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭] at hdim
  have h3 : (2 : ℕ∞) ≤ 𝔭.height := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal M.A).height + 1 + 1 := by gcongr; exact zero_le
      _ ≤ 𝔭'.height + 1 := by gcongr
      _ ≤ 𝔭.height := h2
  have h4 : 𝔭.height = 1 := by exact_mod_cast hdim
  rw [h4] at h3
  norm_num at h3

/-- **Normalization commutes with localization, and residue fields** (l.517–522,
Stacks `0307`). For an étale model `F` of `E` over the curve model `A`, let `N` be the integral
closure of `A` in `F` and `H = N/√(tN)`. For every prime `P` of the integral closure of `C` in
`E` over `a = (t)`, the map `N → integralClosure C E → κ(P)` factors through an `O`-algebra
map `g : H → κ(P)` with every element of `κ(P)` of the form `g h / o`, `0 ≠ o ∈ O`.

Proof: `P` is maximal (integral over the maximal `a`), so `κ(P)` is a quotient of
`integralClosure C E`, whose elements are `n / o` with `n ∈ N` (`0307`, via
`IsIntegral.exists_multiple_integral_of_isLocalization` and
`IsLocalization.exists_isIntegral_smul_of_isIntegral_map` for the localization `F → E`); `t`
maps into `P`, so `√(tN)` maps to `0`. -/
@[stacks 0307 "with the residue-field consequence used in l.517–522"]
theorem exists_residueField_hom_of_etaleModel [IsDomain C] (M : CurveModel O C t)
    {E : Type u} [CommRing E] [Algebra C E] (W : M.EtaleModel E) (a : Ideal C) [a.IsMaximal]
    (hat : a = Ideal.span {t}) (P : Ideal (integralClosure C E)) [P.IsPrime]
    (hP : P.comap (algebraMap C (integralClosure C E)) = a) :
    letI := W.algebraA
    letI := primeResidueAlgebra K P
    letI : Algebra O P.ResidueField :=
      ((algebraMap K P.ResidueField).comp (algebraMap O K)).toAlgebra
    letI : Algebra O (integralClosure M.A W.F) :=
      ((algebraMap M.A (integralClosure M.A W.F)).comp (algebraMap O M.A)).toAlgebra
    ∃ g : reducedFibre M.t' W.F →ₐ[O] P.ResidueField,
      ∀ x : P.ResidueField, ∃ (h : reducedFibre M.t' W.F) (o : O), o ≠ 0 ∧
        algebraMap O P.ResidueField o * x = g h := by
  let _ := W.algebraA
  let _ := primeResidueAlgebra K P
  let _ : Algebra O P.ResidueField :=
    ((algebraMap K P.ResidueField).comp (algebraMap O K)).toAlgebra
  let _ : Algebra O (integralClosure M.A W.F) :=
    ((algebraMap M.A (integralClosure M.A W.F)).comp (algebraMap O M.A)).toAlgebra
  have := W.isScalarTower
  have hc : ∀ x : M.A, W.ι (algebraMap M.A W.F x) = algebraMap M.A E x :=
    fun x ↦ congrArg (fun f ↦ f x) W.compat
  have : Nontrivial O := (algebraMap O K).domain_nontrivial
  let N := integralClosure M.A W.F
  let Ñ := integralClosure C E
  let ιA : W.F →ₐ[M.A] E := { W.ι with commutes' := hc }
  let θ : N →+* Ñ :=
    { toFun := fun n ↦ ⟨W.ι n, (n.2.map ιA).tower_top⟩
      map_one' := Subtype.ext W.ι.map_one
      map_mul' := fun x y ↦ Subtype.ext (W.ι.map_mul x y)
      map_zero' := Subtype.ext W.ι.map_zero
      map_add' := fun x y ↦ Subtype.ext (W.ι.map_add x y) }
  have hθA : ∀ x : M.A, θ (algebraMap M.A N x) = algebraMap C Ñ x :=
    fun x ↦ Subtype.ext (hc x)
  have hPmax : P.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap C Ñ)
      (fun x ↦ integralClosure.isIntegral x) P (hP ▸ inferInstance)
  let ψ : N →+* P.ResidueField := (algebraMap Ñ P.ResidueField).comp θ
  have hker : ∀ n ∈ reducedFibreIdeal M.t' W.F, ψ n = 0 := by
    intro n hn
    have hle : reducedFibreIdeal M.t' W.F ≤ RingHom.ker ψ := by
      refine ((RingHom.ker_isPrime ψ).isRadical.radical_le_iff).mpr ?_
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      change algebraMap Ñ P.ResidueField (θ (algebraMap M.A N M.t')) = 0
      rw [hθA, Ideal.algebraMap_residueField_eq_zero, ← Ideal.mem_comap, hP, hat]
      exact Ideal.subset_span rfl
    exact hle hn
  have hO : ∀ o : O, θ (algebraMap O N o) = algebraMap C Ñ (algebraMap O C o) :=
    fun o ↦ hθA (algebraMap O M.A o)
  let g : reducedFibre M.t' W.F →ₐ[O] P.ResidueField :=
    { Ideal.Quotient.lift _ ψ hker with
      commutes' := fun o ↦ by
        change ψ (algebraMap O N o) = _
        change algebraMap Ñ P.ResidueField (θ (algebraMap O N o)) = algebraMap Ñ P.ResidueField
          (algebraMap C Ñ (algebraMap K C (algebraMap O K o)))
        rw [hO, ← IsScalarTower.algebraMap_apply O K C] }
  refine ⟨g, fun x ↦ ?_⟩
  obtain ⟨ñ, rfl⟩ := Ideal.algebraMap_residueField_surjective P x
  have hlocC := M.isLocalization
  obtain ⟨⟨m₁, hm₁⟩, hint₁⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Algebra.algebraMapSubmonoid M.A (nonZeroDivisors O)) (Rₘ := C) (ñ : E) ñ.2
  let _ : Algebra W.F E := W.ι.toAlgebra
  have : IsScalarTower M.A W.F E := IsScalarTower.of_algebraMap_eq fun x ↦ (hc x).symm
  let T := Algebra.algebraMapSubmonoid W.F (Algebra.algebraMapSubmonoid M.A (nonZeroDivisors O))
  have hT : T = (nonZeroDivisors O).map ((algebraMap (Localization.Away M.t') W.F).comp
      ((algebraMap M.A _).comp (algebraMap O M.A))) := by
    ext x
    simp only [T, Algebra.algebraMapSubmonoid, Submonoid.mem_map]
    constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
      exact ⟨o, ho, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨_, ⟨o, ho, rfl⟩, rfl⟩
  have hlocE : IsLocalization T E := by
    rw [hT]
    exact W.isLocalization
  obtain ⟨⟨f, ⟨_, s₂, hs₂, rfl⟩⟩, hf⟩ := IsLocalization.surj T
    ((⟨m₁, hm₁⟩ : Algebra.algebraMapSubmonoid M.A (nonZeroDivisors O)) • (ñ : E))
  have hfint : IsIntegral M.A (algebraMap W.F E f) := by
    rw [← hf]
    refine hint₁.mul ?_
    rw [← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  obtain ⟨m₃, hm₃, hint₃⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map
    (Algebra.algebraMapSubmonoid M.A (nonZeroDivisors O)) hfint
  obtain ⟨o₁, ho₁, rfl⟩ := hm₁
  obtain ⟨o₂, ho₂, rfl⟩ := hs₂
  obtain ⟨o₃, ho₃, rfl⟩ := hm₃
  refine ⟨Ideal.Quotient.mk _ ⟨_, hint₃⟩, o₃ * o₁ * o₂,
    nonZeroDivisors.ne_zero (mul_mem (mul_mem ho₃ ho₁) ho₂), ?_⟩
  have hAE : ∀ o : O, algebraMap M.A E (algebraMap O M.A o) = algebraMap C E (algebraMap O C o) :=
    fun o ↦ rfl
  have key : θ ⟨_, hint₃⟩ = algebraMap C Ñ (algebraMap O C (o₃ * o₁ * o₂)) * ñ := by
    apply Subtype.ext
    change W.ι (algebraMap O M.A o₃ • f) = algebraMap C E (algebraMap O C (o₃ * o₁ * o₂)) * ñ
    have hf' : W.ι f = (algebraMap O M.A o₁ • (ñ : E)) *
        algebraMap M.A E (algebraMap O M.A o₂) := by
      rw [IsScalarTower.algebraMap_apply M.A W.F E]
      exact hf.symm
    rw [Algebra.smul_def, map_mul, hc, hf', Algebra.smul_def, hAE, hAE, hAE]
    simp only [map_mul]
    ring
  change algebraMap Ñ P.ResidueField (algebraMap C Ñ (algebraMap K C (algebraMap O K _))) *
    algebraMap Ñ P.ResidueField ñ = algebraMap Ñ P.ResidueField (θ ⟨_, hint₃⟩)
  rw [key, ← IsScalarTower.algebraMap_apply O K C, map_mul (algebraMap Ñ P.ResidueField)]


/-- **G3: Abhyankar on the model, and residue fields** (l.498–536). For a curve model `A` of
`(C, t)` over a Dedekind domain `O ⊆ K` and a finite étale model `F` over `𝒱 ∖ 𝒟` of a
`C`-algebra `E`, the residue field of every prime of the integral closure of `C` in `E` over
`a = (t)` is finite over `K` and unramified at every nonzero prime of `O`.

Proof: `A` is Noetherian, `t` a nonzerodivisor, `A/tA` regular (étale over `O`,
`Pcf.Stacks.isRegularRing_of_etale`), tame (`charZero_residueField_of_curveModel`); so
`H = N/√(tN)` is finite étale over `A/tA` (`abhyankar_reducedFibre`), hence over `O`; the
residue fields are generic residue fields of `H` (`exists_residueField_hom_of_etaleModel`),
and these are unramified (`finiteEtale_residueField_isUnramified`). -/
theorem residueField_isUnramified_of_etaleModel [IsDedekindDomain O] [IsFractionRing O K]
    [CharZero K] [IsDomain C] (M : CurveModel O C t) (ht : t ≠ 0) {E : Type u} [CommRing E]
    [Algebra C E] (W : M.EtaleModel E) (a : Ideal C) [a.IsMaximal]
    (hat : a = Ideal.span {t}) (P : Ideal (integralClosure C E)) [P.IsPrime]
    (hP : P.comap (algebraMap C (integralClosure C E)) = a) :
    let := primeResidueAlgebra K P
    let : Algebra O P.ResidueField :=
      ((algebraMap K P.ResidueField).comp (algebraMap O K)).toAlgebra
    FiniteDimensional K P.ResidueField ∧ ∀ 𝔮 : Ideal O, 𝔮.IsPrime → 𝔮 ≠ ⊥ →
      Algebra.IsUnramifiedIn (integralClosure O P.ResidueField) 𝔮 := by
  let := W.algebraA
  have := W.isScalarTower
  let := primeResidueAlgebra K P
  let : Algebra O P.ResidueField :=
    ((algebraMap K P.ResidueField).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K P.ResidueField := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra O (integralClosure M.A W.F) :=
    ((algebraMap M.A (integralClosure M.A W.F)).comp (algebraMap O M.A)).toAlgebra
  have := W.finite
  have := W.etale
  have := M.finite
  have := M.etale
  have : Algebra.FiniteType O M.A := (Subalgebra.fg_iff_finiteType _).mp M.fg
  have : IsNoetherianRing M.A := Algebra.FiniteType.isNoetherianRing O M.A
  have ht' : M.t' ∈ nonZeroDivisors M.A :=
    mem_nonZeroDivisors_of_ne_zero fun h ↦ ht (congrArg Subtype.val h)
  have hreg : IsRegularRing (M.A ⧸ Ideal.span {M.t'}) :=
    Pcf.Stacks.isRegularRing_of_etale O _
  obtain ⟨hfin, het⟩ := abhyankar_reducedFibre M.t' W.F ht' hreg
    (fun 𝔭 _ h𝔭 hdim ↦ charZero_residueField_of_curveModel (K := K) M ht 𝔭 h𝔭 hdim)
  let := reducedFibreAlgebra M.t' W.F
  have : IsScalarTower O (M.A ⧸ Ideal.span {M.t'}) (reducedFibre M.t' W.F) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite O (reducedFibre M.t' W.F) := Module.Finite.trans (M.A ⧸ Ideal.span {M.t'}) _
  have : Algebra.Etale O (reducedFibre M.t' W.F) := Algebra.Etale.comp O (M.A ⧸ Ideal.span {M.t'}) _
  obtain ⟨g, hg⟩ := exists_residueField_hom_of_etaleModel (K := K) M W a hat P hP
  exact finiteEtale_residueField_isUnramified g hg

end Model

end PreimageFields
