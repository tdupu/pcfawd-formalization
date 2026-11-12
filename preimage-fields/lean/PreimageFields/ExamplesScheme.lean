/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Examples
public import PreimageFields.Statement
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.Unramified.Field

/-!
# Example `ex:nonnormal-charp` at the scheme level

Scheme-level lift of the algebraic core in `PreimageFields.Examples` (section `NonnormalCharP`)
of Example `ex:nonnormal-charp` of `latex/preimage-fields.tex`: `p` prime, `K = 𝔽_p(c)`,
`R = 𝔽_p[c]`, `h = c z^p - 1`, `A = K + h K[z]`, `ψ = c z^{p+1}`.

Formalized:
* `X = Spec A` over `Spec K` (`Xs`, `Xs_over`), `φ = Spec(φ^*)` (`phi`) over `Spec K`, the closed
  point `x` with maximal ideal `h K[z] ∩ A` (`x`, `xIdeal_isMaximal`, `isClosed_x`), `φ(x) = x`
  (`phi_x`).
* `φ` is finite (`phiStar_finite`, instance `IsFinite (phi p)`: `A` is finite over
  `K[h ∘ ψ] ⊆ φ^*(A)`, via `finite_aeval`), surjective (instance, by lying over: `φ^*` is
  injective and finite), and `X` is of finite type, integral, separated and quasi-compact over
  `K` (`algebraMap_finiteType`, `isIntegral_Xs`, `isSeparated_Xs`, `quasiCompact_Xs`). So every
  hypothesis of `thm_ramification` holds except `CharZero K` (false) and PCF (not formalized).
* `K(c^{1/p}) ⊆ K₁(x)` for the scheme-level `inverseImageField`
  (`exists_pthRoot_adjoin_le_inverseImageField`): the `K̄`-point `ζθ` of `exists_preimage_ne`
  gives `β ∈ φ⁻¹(x)` (`evPt`, `phi_evPt`) and a `K`-embedding of `κ(β)` whose image contains
  `ζθ` (`exists_residueEmbedding_ev`, via Mathlib's `Scheme.descResidueField`).
* `K₁(x)/K` is finite (instance) and inseparable (`not_isSeparable_inverseImageField`).
* Char-free ramification step (`formallyUnramified_of_isUnramifiedIn`): if `O_L` is unramified
  over one prime of a domain `R` with fraction field `K`, then `L/K` is formally unramified.
  This replaces "ramification goes up from the subfield `K(c^{1/p})`": the char-0 subfield lemma
  `IsUnramifiedOutside.of_le` needs finiteness of integral closures, which Mathlib proves only
  for separable extensions. Here an unramified prime would make the finite extension `K₁(x)/K`
  separable, contradicting `c^{1/p} ∈ K₁(x)`.
* Hence every prime of `𝔽_p[c]` (even `0`) ramifies in `K₁(x)`
  (`not_isUnramifiedIn_inverseImageField`), `K₁(x)` is unramified outside no finite `S`
  (`not_isUnramifiedOutside_inverseImageField`, using `exists_prime_not_mem`), and the conclusion
  of `thm_ramification` fails (`not_exists_finite_unramifiedOutside`).

PCF of `φ` (`isNormalizedPCF_phi`) and `x ∉ PC(φ)` (`normalizationMap_postcriticalSet_ne_x`) are
proved in `ExamplesSchemePCF.lean`. Not formalized: the Galois
closure `K(μ_{p+1}, z)` of `ψ` and its degree, and `𝔸¹ → X` as the normalization map.
-/

@[expose] public section

open Polynomial CategoryTheory AlgebraicGeometry

namespace PreimageFields.Examples.NonnormalCharP

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### The scheme `X = Spec A`, the map `φ` and the point `x` -/

/-- The scheme `X = Spec A` over `Spec K`. -/
abbrev Xs : Scheme := Spec (CommRingCat.of (A p))

instance : (Xs p).Over (Spec (.of (K p))) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap (K p) (A p)))⟩

theorem Xs_over : (Xs p ↘ Spec (.of (K p))) =
    Spec.map (CommRingCat.ofHom (algebraMap (K p) (A p))) := rfl

/-- The morphism `φ = Spec(φ^*) : X → X`. -/
def phi : Xs p ⟶ Xs p := Spec.map (CommRingCat.ofHom (phiStar p).toRingHom)

instance : (phi p).IsOver (Spec (.of (K p))) := ⟨by
  rw [Xs_over, phi, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (phiStar p).commutes a)⟩

/-- The ideal `h K[z] ∩ A` of the point `x`. -/
def xIdeal : Ideal (A p) := Ideal.comap (A p).val.toRingHom (Ideal.span {h p})

theorem mem_xIdeal {f : A p} : f ∈ xIdeal p ↔ h p ∣ (f : (K p)[X]) := by
  simp [xIdeal, Ideal.mem_span_singleton]

theorem natDegree_h : (h p).natDegree = p := by
  rw [h, natDegree_sub_eq_left_of_natDegree_lt] <;>
    simp [RatFunc.X_ne_zero, hp.out.pos]

theorem natDegree_ψ : (ψ p).natDegree = p + 1 := by
  rw [ψ, natDegree_C_mul_X_pow _ _ RatFunc.X_ne_zero]

theorem xIdeal_isMaximal : (xIdeal p).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J f hIJ hf hfJ ↦ ?_⟩
  · rw [mem_xIdeal] at h1
    have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (by simpa using h1))
    rw [natDegree_h] at this
    exact hp.out.ne_zero this
  · obtain ⟨a, ha⟩ := f.2
    have hsub : f - algebraMap (K p) (A p) a ∈ J := hIJ ((mem_xIdeal p).mpr (by simpa using ha))
    have hC : algebraMap (K p) (A p) a ∈ J := by simpa using J.sub_mem hfJ hsub
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hf ((mem_xIdeal p).mpr (by simpa using ha))
    have : (1 : A p) = algebraMap (K p) (A p) a⁻¹ * algebraMap (K p) (A p) a := by
      rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
    rw [this]
    exact J.mul_mem_left _ hC

instance : (xIdeal p).IsPrime := (xIdeal_isMaximal p).isPrime

/-- The point `x ∈ X` with maximal ideal `h K[z] ∩ A`. -/
def x : Xs p := (⟨xIdeal p, inferInstance⟩ : PrimeSpectrum (A p))

theorem isClosed_x : IsClosed ({x p} : Set (Xs p)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (xIdeal_isMaximal p)

theorem phiStar_coe (f : A p) : ((phiStar p f : A p) : (K p)[X]) = (f : (K p)[X]).comp (ψ p) :=
  rfl

theorem phi_apply (y : Xs p) :
    (phi p) y = PrimeSpectrum.comap (phiStar p).toRingHom (y : PrimeSpectrum (A p)) := rfl

/-- **`φ(x) = x`.** -/
theorem phi_x : (phi p) (x p) = x p := by
  rw [phi_apply]
  refine PrimeSpectrum.ext (Ideal.ext fun f ↦ ?_)
  change phiStar p f ∈ xIdeal p ↔ f ∈ xIdeal p
  rw [mem_xIdeal, mem_xIdeal, phiStar_coe]
  exact fixed_point p f.2

/-! ### `φ` is finite and surjective -/

/-- A copy of `K[z]`, used to put the `K[Y]`-algebra structure `Y ↦ q` on it. -/
def Zring : Type := (K p)[X]

instance : CommRing (Zring p) := inferInstanceAs (CommRing (K p)[X])

/-- The element `z` of `Zring p`. -/
def zz : Zring p := (X : (K p)[X])

/-- For `q ∈ A` of positive degree, `A` is a finite module over `K[Y]` acting by `Y ↦ q`: the
coordinate `z` is integral over `K[q]`, so `K[z]` is finite over `K[q]`, and `A ⊆ K[z]` is a
submodule over the noetherian ring `K[q]`. -/
theorem finite_aeval (q : A p) (hq : 0 < (q : (K p)[X]).natDegree) :
    (aeval q : (K p)[X] →ₐ[K p] A p).Finite := by
  set Q : (K p)[X] := (q : (K p)[X]) with hQ
  let : Algebra (K p)[X] (Zring p) :=
    (aeval Q : (K p)[X] →ₐ[K p] (K p)[X]).toRingHom.toAlgebra
  have halg (r : (K p)[X]) : algebraMap (K p)[X] (Zring p) r = (aeval Q r : (K p)[X]) := rfl
  have hQ0 : Q ≠ 0 := by rintro h0; rw [h0] at hq; simp at hq
  have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ0
  set Q' : (K p)[X] := C Q.leadingCoeff⁻¹ * Q with hQ'
  have hQ'm : Q'.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hQ'deg : Q'.natDegree = Q.natDegree := natDegree_C_mul (inv_ne_zero hlc)
  have hint : IsIntegral (K p)[X] (zz p) := by
    refine ⟨Q'.map C - C (C Q.leadingCoeff⁻¹ * X), ?_, ?_⟩
    · refine (hQ'm.map C).sub_of_left (degree_C_le.trans_lt ?_)
      rw [degree_map_eq_of_injective C_injective, degree_eq_natDegree hQ'm.ne_zero, hQ'deg]
      exact_mod_cast hq
    · rw [eval₂_sub, eval₂_map, eval₂_C]
      have : (algebraMap (K p)[X] (Zring p)).comp C = (C : K p →+* (K p)[X]) := by
        refine RingHom.ext fun a ↦ ?_
        change (aeval Q (C a) : (K p)[X]) = C a
        simp
      rw [this, halg]
      change Q'.eval₂ C X - _ = (0 : (K p)[X])
      simp [eval₂_C_X, hQ']
  have hadj : Algebra.adjoin (K p)[X] {zz p} = ⊤ := by
    rw [eq_top_iff]
    intro f _
    clear ‹f ∈ ⊤›
    revert f
    show ∀ f : (K p)[X], (show Zring p from f) ∈ Algebra.adjoin (K p)[X] {zz p}
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg => exact add_mem hf hg
    | monomial n a =>
      have : (show Zring p from monomial n a) =
          algebraMap (K p)[X] (Zring p) (C a) * zz p ^ n := by
        rw [halg]
        change monomial n a = (aeval Q (C a)) * X ^ n
        simp only [aeval_C, algebraMap_eq]
        exact C_mul_X_pow_eq_monomial.symm
      rw [this]
      exact mul_mem (Subalgebra.algebraMap_mem _ _)
        (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hfin : Module.Finite (K p)[X] (Zring p) :=
    ⟨by rw [← Algebra.top_toSubmodule, ← hadj]; exact hint.fg_adjoin_singleton⟩
  let : Algebra (K p)[X] (A p) := (aeval q : (K p)[X] →ₐ[K p] A p).toRingHom.toAlgebra
  let ι : A p →ₗ[(K p)[X]] Zring p :=
    { toFun f := (show Zring p from (f : (K p)[X]))
      map_add' _ _ := rfl
      map_smul' r f := by
        change ((aeval q r * f : A p) : (K p)[X]) = aeval Q r * (f : (K p)[X])
        rw [Subalgebra.coe_mul, aeval_subalgebra_coe] }
  have : IsNoetherian (K p)[X] (Zring p) := isNoetherian_of_isNoetherianRing_of_finite _ _
  have := isNoetherian_of_injective ι Subtype.val_injective
  exact Module.IsNoetherian.finite _ _

/-- `h` as an element of `A`. -/
def hA : A p := ⟨h p, by simpa using h_mul_mem_A p 1⟩

theorem natDegree_h_comp_ψ : ((h p).comp (ψ p)).natDegree = p * (p + 1) := by
  rw [natDegree_comp, natDegree_h, natDegree_ψ]

/-- **`φ^*` is finite**: `A` is finite over `K[h ∘ ψ] ⊆ φ^*(A)`. -/
theorem phiStar_finite : (phiStar p).Finite := by
  refine AlgHom.Finite.of_comp_finite (f := aeval (hA p)) ?_
  rw [← aeval_algHom]
  refine finite_aeval p _ ?_
  rw [phiStar_coe, hA, natDegree_h_comp_ψ]
  exact Nat.mul_pos hp.out.pos (by omega)

/-- **`φ` is finite.** -/
instance : IsFinite (phi p) := by
  rw [phi, IsFinite.SpecMap_iff]
  exact phiStar_finite p

/-- `A` is a finitely generated `K`-algebra (finite over `K[h]`). -/
theorem algebraMap_finiteType : (algebraMap (K p) (A p)).FiniteType := by
  have hfin := finite_aeval p (hA p) (by rw [hA, natDegree_h]; exact hp.out.pos)
  have : (algebraMap (K p) (A p)) =
      (aeval (hA p)).toRingHom.comp (algebraMap (K p) (K p)[X]) :=
    ((aeval (hA p)).comp_algebraMap).symm
  rw [this]
  exact RingHom.FiniteType.comp (RingHom.Finite.finiteType hfin)
    (RingHom.finiteType_algebraMap.mpr inferInstance)

instance : LocallyOfFiniteType (Xs p ↘ Spec (.of (K p))) := by
  rw [Xs_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact algebraMap_finiteType p

theorem phiStar_injective : Function.Injective (phiStar p) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h0 : (f : (K p)[X]).comp (ψ p) = 0 := by
    rw [← phiStar_coe, hf]; rfl
  rw [comp_eq_zero_iff] at h0
  rcases h0 with h0 | ⟨-, h0⟩
  · exact Subtype.ext h0
  · have := congrArg natDegree h0
    rw [natDegree_ψ, natDegree_C] at this
    omega

/-- The remaining scheme hypotheses of `thm_ramification` other than PCF and `CharZero K`:
`X` is integral, separated and quasi-compact over `K` (it is affine over `Spec K`). -/
theorem isIntegral_Xs : IsIntegral (Xs p) := inferInstance

theorem isSeparated_Xs : IsSeparated (Xs p ↘ Spec (.of (K p))) := by
  rw [Xs_over]; infer_instance

theorem quasiCompact_Xs : QuasiCompact (Xs p ↘ Spec (.of (K p))) := by
  rw [Xs_over]; infer_instance

/-- A copy of `A`, the target of `φ^*` viewed as an `A`-algebra. -/
def Aup : Type := A p

instance : CommRing (Aup p) := inferInstanceAs (CommRing (A p))

instance : IsDomain (Aup p) := inferInstanceAs (IsDomain (A p))

/-- The identity `A → Aup`. -/
def upEquiv : A p ≃+* Aup p := RingEquiv.refl _

instance : Algebra (A p) (Aup p) := ((upEquiv p).toRingHom.comp (phiStar p).toRingHom).toAlgebra

/-- **`φ` is surjective** (`φ^*` is injective and finite: lying over). -/
instance : Surjective (phi p) := by
  refine ⟨fun y ↦ ?_⟩
  have : Module.Finite (A p) (Aup p) := phiStar_finite p
  have hy : (y : PrimeSpectrum (A p)).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  obtain ⟨P, -, hP, hPy⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := Aup p) (y : PrimeSpectrum (A p)).asIdeal (⊥ : Ideal (Aup p)) (by
      intro a ha
      have : phiStar p a = 0 := by
        simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at ha
        exact ha
      rw [(injective_iff_map_eq_zero _).mp (phiStar_injective p) a this]
      exact zero_mem _)
  refine ⟨(⟨P.comap (upEquiv p), Ideal.comap_isPrime _ _⟩ : PrimeSpectrum (A p)), ?_⟩
  refine (phi_apply p _).trans (PrimeSpectrum.ext ?_)
  rw [← hPy]
  rfl

/-! ### `K(c^{1/p}) ⊆ K₁(x)` -/

/-- For `f ∈ A` with `h ∣ f - a`: `h ∣ f` iff `a = 0`. -/
theorem h_dvd_iff {f : (K p)[X]} {a : K p} (ha : h p ∣ f - C a) : h p ∣ f ↔ a = 0 := by
  rw [dvd_iff_of_dvd_sub p ha]
  refine ⟨fun hd ↦ by_contra fun ha0 ↦ ?_, fun ha0 ↦ by simp [ha0]⟩
  have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_unit hd (isUnit_C.mpr (Ne.isUnit ha0)))
  rw [natDegree_h] at this
  exact hp.out.ne_zero this

/-- The algebraic closure `K̄`. -/
abbrev Kbar := AlgebraicClosure (K p)

/-- Evaluation `A → K̄` at a geometric point `y` of `𝔸¹`. -/
def ev (y : Kbar p) : A p →ₐ[K p] Kbar p := (aeval y).comp (A p).val

/-- The `K̄`-point `Spec K̄ → X` given by `y`. -/
def evPt (y : Kbar p) : Spec (.of (Kbar p)) ⟶ Xs p :=
  Spec.map (CommRingCat.ofHom (ev p y).toRingHom)

theorem mem_evPt_asIdeal (y : Kbar p) (f : A p) :
    f ∈ ((evPt p y) (IsLocalRing.closedPoint (Kbar p)) : PrimeSpectrum (A p)).asIdeal ↔
      ev p y f = 0 := by
  change ev p y f ∈ IsLocalRing.maximalIdeal (Kbar p) ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]

/-- If `ψ(y)` is a root of `h`, the image of `evPt y` is a first preimage of `x`. -/
theorem phi_evPt {y : Kbar p} (hy : aeval y ((h p).comp (ψ p)) = 0) :
    (phi p) ((evPt p y) (IsLocalRing.closedPoint (Kbar p))) = x p := by
  rw [phi_apply]
  refine PrimeSpectrum.ext (Ideal.ext fun f ↦ ?_)
  change phiStar p f ∈ ((evPt p y) (IsLocalRing.closedPoint (Kbar p)) :
    PrimeSpectrum (A p)).asIdeal ↔ f ∈ xIdeal p
  rw [mem_evPt_asIdeal, mem_xIdeal]
  obtain ⟨a, ha⟩ := f.2
  rw [h_dvd_iff p ha]
  obtain ⟨g, hg⟩ := id ha
  have : ev p y (phiStar p f) = aeval y ((h p).comp (ψ p)) * aeval y (g.comp (ψ p)) +
      algebraMap (K p) (Kbar p) a := by
    have hf : (f : (K p)[X]) = h p * g + C a := by rw [← hg]; ring
    change aeval y ((phiStar p f : A p) : (K p)[X]) = _
    rw [phiStar_coe, hf, add_comp, mul_comp, C_comp, map_add, map_mul, aeval_C]
  rw [this, hy, zero_mul, zero_add]
  exact map_eq_zero_iff _ (algebraMap (K p) (Kbar p)).injective

/-- The residue field of the image `β` of `evPt y` has a `K`-embedding into `K̄` whose image
contains every value `f(y)`, `f ∈ A`. -/
theorem exists_residueEmbedding_ev (y : Kbar p) :
    ∃ τ : ResidueEmbedding (K p) ((evPt p y) (IsLocalRing.closedPoint (Kbar p))),
      ∀ f : A p, ev p y f ∈ τ.range := by
  set β := (evPt p y) (IsLocalRing.closedPoint (Kbar p))
  let σ := (Xs p).descResidueField (Scheme.stalkClosedPointTo (evPt p y))
  have hE : Spec.map σ ≫ (Xs p).fromSpecResidueField β = evPt p y :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _ _
  let r := Spec.preimage ((Xs p).fromSpecResidueField β)
  have hr : r ≫ σ = CommRingCat.ofHom (ev p y).toRingHom :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage, hE]; rfl)
  let := residueAlgebra (K p) (Xs p) β
  have hι : Spec.preimage ((Xs p).fromSpecResidueField β ≫ (Xs p ↘ Spec (.of (K p)))) =
      CommRingCat.ofHom (algebraMap (K p) (A p)) ≫ r :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Xs_over])
  let τ : (Xs p).residueField β →ₐ[K p] Kbar p :=
    { σ.hom with
      commutes' := fun k ↦ by
        change σ.hom ((Spec.preimage ((Xs p).fromSpecResidueField β ≫
          (Xs p ↘ Spec (.of (K p))))).hom k) = _
        rw [hι]
        change (r ≫ σ).hom (algebraMap (K p) (A p) k) = _
        rw [hr]
        exact (ev p y).commutes k }
  refine ⟨τ, fun f ↦ ⟨r.hom f, ?_⟩⟩
  change (r ≫ σ).hom f = _
  rw [hr]
  rfl

/-- **`K(c^{1/p}) ⊆ K₁(x)`** (`ex:nonnormal-charp`): there is `t ∈ K̄` with `t^p = c` and
`K(t) ≤ K₁(x)`. The point is the image `β ∈ φ⁻¹(x)` of `ζθ` (`exists_preimage_ne`): since
`h(ζθ) ≠ 0`, the residue field `κ(β)` contains `ζθ = (h z)(ζθ) / h(ζθ)`, hence `c^{1/p}`. -/
theorem exists_pthRoot_adjoin_le_inverseImageField :
    ∃ t : Kbar p, t ^ p = algebraMap (K p) (Kbar p) (c p) ∧
      IntermediateField.adjoin (K p) {t} ≤ inverseImageField (K p) (phi p) (x p) 1 := by
  obtain ⟨y, hy, hyh⟩ := exists_preimage_ne p
  obtain ⟨τ, hτ⟩ := exists_residueEmbedding_ev p y
  have hβ : (⇑(phi p))^[1] ((evPt p y) (IsLocalRing.closedPoint (Kbar p))) = x p :=
    phi_evPt p hy
  have hle := range_le_inverseImageField (K p) (phi p) (x p) 1 hβ τ
  have hyτ : y ∈ τ.range := by
    have h1 := hτ (hA p)
    have h2 := hτ ⟨h p * X, h_mul_mem_A p X⟩
    have e1 : ev p y (hA p) = aeval y (h p) := rfl
    have e2 : ev p y ⟨h p * X, h_mul_mem_A p X⟩ = aeval y (h p) * y := by
      change aeval y (h p * X) = _
      rw [map_mul, aeval_X]
    rw [e1] at h1
    rw [e2] at h2
    have := div_mem h2 h1
    rwa [mul_div_cancel_left₀ y hyh] at this
  obtain ⟨t, ht, htp⟩ := exists_pthRoot_mem_adjoin p hy
  refine ⟨t, htp, ?_⟩
  rw [IntermediateField.adjoin_simple_le_iff]
  exact hle ((IntermediateField.adjoin_simple_le_iff.mpr hyτ) ht)

instance (n : ℕ) : FiniteDimensional (K p) (inverseImageField (K p) (phi p) (x p) n) :=
  finiteDimensional_inverseImageField (phi p) (isClosed_x p) n

/-- **`K₁(x)/K` is inseparable**: it contains `c^{1/p}`, and `c` is not a `p`-th power in `K`. -/
theorem not_isSeparable_inverseImageField :
    ¬ Algebra.IsSeparable (K p) (inverseImageField (K p) (phi p) (x p) 1) := by
  intro hsep
  obtain ⟨t, htp, hle⟩ := exists_pthRoot_adjoin_le_inverseImageField p
  set L := inverseImageField (K p) (phi p) (x p) 1
  let t' : L := ⟨t, hle (IntermediateField.mem_adjoin_simple_self _ _)⟩
  have ht'p : t' ^ p = algebraMap (K p) L (c p) := Subtype.ext htp
  have hs : IsSeparable (K p) t' := Algebra.IsSeparable.isSeparable _ _
  have : ExpChar (K p) p := ExpChar.prime hp.out
  have h1 : (minpoly (K p) t').natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem p).mpr ⟨1, c p, by rw [pow_one, ht'p]⟩
  have h2 : (minpoly (K p) t').natDegree = 1 := by
    rw [← natSepDegree_eq_natDegree_of_separable _ hs]; exact h1
  obtain ⟨k, hk⟩ := minpoly.natDegree_eq_one_iff.mp h2
  have hkp : k ^ p = c p := by
    apply (algebraMap (K p) L).injective
    rw [map_pow, hk, ht'p]
  exact pow_ne_X hp.out.one_lt.ne' k hkp

end

end NonnormalCharP

/-! ### Unramified at one prime forces a separable generic fibre (any characteristic) -/

section Generic

variable {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Field L] [Algebra R K]
  [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra.IsAlgebraic K L]

/-- If the integral closure `O_L` of `R` in an algebraic extension `L/K = Frac R` is unramified
over one prime `𝔭` of `R`, then `L/K` is formally unramified: for `P` over `𝔭`, `L` is a
localization of `(O_L)_P`, and `R → (O_L)_P → L` is formally unramified, hence so is `K → L`.
No finiteness or characteristic hypothesis is needed. -/
theorem formallyUnramified_of_isUnramifiedIn (𝔭 : Ideal R) [𝔭.IsPrime]
    (h : Algebra.IsUnramifiedIn (integralClosure R L) 𝔭) : Algebra.FormallyUnramified K L := by
  let O := integralClosure R L
  have hinjL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hinj : Function.Injective (algebraMap R O) := fun a b hab ↦
    hinjL (by rw [IsScalarTower.algebraMap_apply R O L, hab, ← IsScalarTower.algebraMap_apply])
  obtain ⟨P, -, hP, hPu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 (⊥ : Ideal O) (by
    intro a ha
    simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at ha
    rw [(injective_iff_map_eq_zero _).mp hinj a ha]
    exact zero_mem _)
  have : P.LiesOver 𝔭 := ⟨hPu.symm⟩
  have hu : Algebra.IsUnramifiedAt R P := h P hP this
  have : Algebra.IsAlgebraic R L := IsFractionRing.comap_isAlgebraic_iff (K := K).mpr inferInstance
  have : IsFractionRing O L := integralClosure.isFractionRing_of_algebraic
    (fun r hr ↦ (injective_iff_map_eq_zero _).mp hinjL r hr)
  let OP := Localization.AtPrime P
  have hunit : ∀ s : P.primeCompl, IsUnit (algebraMap O L s) := fun s ↦ by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 ?_
    rw [(injective_iff_map_eq_zero _).mp (IsFractionRing.injective O L) _ h0]
    exact zero_mem _
  let lift : OP →+* L := IsLocalization.lift (M := P.primeCompl) hunit
  let : Algebra OP L := lift.toAlgebra
  have : IsScalarTower O OP L := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.lift_eq (M := P.primeCompl) hunit a).symm
  have : IsScalarTower R OP L := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply R O OP, ← IsScalarTower.algebraMap_apply O OP L,
      ← IsScalarTower.algebraMap_apply]
  have : IsFractionRing OP L := IsFractionRing.isFractionRing_of_isLocalization P.primeCompl OP L
    P.primeCompl_le_nonZeroDivisors
  have : Algebra.FormallyUnramified OP L :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors OP)
  have : Algebra.FormallyUnramified R L := Algebra.FormallyUnramified.comp R OP L
  exact Algebra.FormallyUnramified.of_restrictScalars R K L

end Generic

namespace NonnormalCharP

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### The conclusion of `thm:ramification` fails -/

/-- **Every prime of `𝔽_p[c]` ramifies in `K₁(x)`**: an unramified prime would make `K₁(x)/K`
formally unramified (`formallyUnramified_of_isUnramifiedIn`), hence separable since it is
finite, contradicting `c^{1/p} ∈ K₁(x)`. -/
theorem not_isUnramifiedIn_inverseImageField (𝔭 : Ideal (ZMod p)[X]) [𝔭.IsPrime] :
    ¬ Algebra.IsUnramifiedIn
      (integralClosure (ZMod p)[X] (inverseImageField (K p) (phi p) (x p) 1)) 𝔭 := by
  intro h
  have := formallyUnramified_of_isUnramifiedIn (K := K p) 𝔭 h
  exact not_isSeparable_inverseImageField p (Algebra.FormallyUnramified.isSeparable _ _)

/-- `𝔽_p[c]` has a nonzero prime outside any finite set (Euclid: a prime factor of
`1 + c ∏ eᵢ` with `0 ≠ eᵢ ∈ 𝔮ᵢ`). -/
theorem exists_prime_not_mem {S : Set (Ideal (ZMod p)[X])} (hS : S.Finite) :
    ∃ 𝔭 : Ideal (ZMod p)[X], 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭 ∉ S := by
  classical
  have : ∀ 𝔮 : Ideal (ZMod p)[X], ∃ e : (ZMod p)[X], e ≠ 0 ∧ (𝔮 ≠ ⊥ → e ∈ 𝔮) := fun 𝔮 ↦ by
    by_cases h𝔮 : 𝔮 = ⊥
    · exact ⟨1, one_ne_zero, fun h ↦ (h h𝔮).elim⟩
    · obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔮
      exact ⟨e, he0, fun _ ↦ he⟩
  choose e he0 hemem using this
  set a := ∏ 𝔮 ∈ hS.toFinset, e 𝔮
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun 𝔮 _ ↦ he0 𝔮
  set f : (ZMod p)[X] := 1 + X * a
  have hdeg : f.natDegree = a.natDegree + 1 := by
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [natDegree_X_mul ha0]
    simp
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hfu : ¬ IsUnit f := fun hu ↦ by rw [natDegree_eq_zero_of_isUnit hu] at hdeg; omega
  obtain ⟨Q, hQ, hQf⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf0
  refine ⟨Ideal.span {Q}, (Ideal.span_singleton_prime hQ.ne_zero).mpr hQ.prime, by
    simpa using hQ.ne_zero, fun hmem ↦ ?_⟩
  have hne : Ideal.span {Q} ≠ ⊥ := by simpa using hQ.ne_zero
  have hQe : Q ∣ e (Ideal.span {Q}) := Ideal.mem_span_singleton.mp (hemem _ hne)
  have hQa : Q ∣ a := hQe.trans (Finset.dvd_prod_of_mem _ (hS.mem_toFinset.mpr hmem))
  have : Q ∣ 1 := (dvd_add_left (dvd_mul_of_dvd_right hQa X)).mp hQf
  exact hQ.not_isUnit (isUnit_of_dvd_one this)

/-- For every finite `S`, `K₁(x)` is not unramified outside `S`. -/
theorem not_isUnramifiedOutside_inverseImageField {S : Set (Ideal (ZMod p)[X])}
    (hS : S.Finite) :
    ¬ IsUnramifiedOutside (ZMod p)[X] (L := inverseImageField (K p) (phi p) (x p) 1) S := by
  intro h
  obtain ⟨𝔭, h𝔭, h𝔭0, h𝔭S⟩ := exists_prime_not_mem p hS
  exact not_isUnramifiedIn_inverseImageField p 𝔭 (h 𝔭 h𝔭 h𝔭0 h𝔭S)

/-- **The conclusion of `thm_ramification` fails for `ex:nonnormal-charp`.** No finite set `S` of
primes of `R = 𝔽_p[c]` has `K_n(x)/K` unramified outside `S` for all `n` (already `n = 1`
fails). Here `φ : X → X` is finite and surjective, `X` is of finite type over `K` and `x` is a
closed fixed point; `K = 𝔽_p(c)` has characteristic `p`, so `thm_ramification` (`CharZero K`)
does not apply; PCF of `φ` is `isNormalizedPCF_phi` in `ExamplesSchemePCF.lean`. -/
theorem not_exists_finite_unramifiedOutside :
    ¬ ∃ S : Set (Ideal (ZMod p)[X]), S.Finite ∧
      ∀ n : ℕ, IsUnramifiedOutside (ZMod p)[X] (L := inverseImageField (K p) (phi p) (x p) n) S :=
  fun ⟨_, hS, h⟩ ↦ not_isUnramifiedOutside_inverseImageField p hS (h 1)

end

end PreimageFields.Examples.NonnormalCharP
