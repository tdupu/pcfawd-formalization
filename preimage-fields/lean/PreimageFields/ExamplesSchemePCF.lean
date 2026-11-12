/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ExamplesScheme
public import Pcf.Palomar.Bridge
public import Pcf.Bounding.NormalizationSchemeBridge
public import Pcf.Bounding.GlobalNormalizationMorphism

/-!
# PCF of the map of Example `ex:nonnormal-charp`

Completes the scheme-level counterexample of `PreimageFields.ExamplesScheme` (`p` prime,
`K = 𝔽_p(c)`, `A = K + h K[z]`, `h = c z^p - 1`, `X = Spec A`, `φ = Spec(φ^*)`, `ψ = c z^{p+1}`)
by proving the PCF hypothesis and `x ∉ PC(φ)`, following the proof of `ex:nonnormal-charp` in
`latex/preimage-fields.tex`.

* `formallyUnramified_localRingHom`: for `q ∈ k[z]` and a prime `𝔓 ∌ q'`, the local map
  `k[t]_{𝔭} → k[z]_{𝔓}`, `t ↦ q`, is formally unramified (`dq = q' dz`, so `Ω = 0`).
  This holds in every characteristic and needs no separability of residue fields.
* `nu0 : 𝔸¹_K → X` (finite, `val_finite`), `jN : Spec K(X) → 𝔸¹` (`jring : P ↦ hP / h`), and
  `jN ≫ nu0` is the generic inclusion of `X` (`jN_nu0`).
* `alpha : X̃ → 𝔸¹`, `X̃ = Pcf.Palomar.normalization X`, from the universal property of the
  relative normalization (`alpha_nu0 : α ≫ ν₀ = ν`); `α` is dominant, integral and induces an
  isomorphism of function fields at every point (`alpha_stalkBirationalAt`). We do not show `α` is
  an isomorphism; it is not needed.
* `lift_alpha`: every lift `g` of `φ` satisfies `g ≫ α = α ≫ ψ`.
* `alpha_eq_oN_of_ramified`: at a codimension-one `y` with `e_g(y) > 1`, the development's
  `not_formallyUnramified_stalkMap_of_one_lt_schemeDivisorRamificationIdx` (normal source,
  birational square) shows that `ψ` is not formally unramified at `α(y)`, so `z ∈ α(y)` and
  `α(y) = (z)` (`eq_oN`). Since `ψ(0) = 0` (`psiN_oN`), the post-critical set of `g` lies in
  `α⁻¹{(z)} ⊆ ν⁻¹{ν₀(0)}`, a finite fibre of the finite map `ν` (`postcriticalSet_subset`).

Main results: `isNormalizedPCF_phi : Pcf.Palomar.IsNormalizedPCF (phi p)` and
`normalizationMap_postcriticalSet_ne_x`: every post-critical point of every lift maps to
`ν₀(0) ≠ x` (`nu0_oN_ne_x`, from `h(0) = -1`).
-/

@[expose] public section

open Polynomial CategoryTheory AlgebraicGeometry

namespace PreimageFields.Examples.NonnormalCharP

noncomputable section

/-! ### `t ↦ q` is formally unramified on stalks away from the zeros of `q'` -/

section Unramified

variable {k : Type} [Field k] (q : k[X])

/-- If `q' ∉ 𝔓`, the local homomorphism `k[t]_{𝔭} → k[z]_{𝔓}`, `t ↦ q(z)`, is formally
unramified: `d(q(z)) = q'(z) dz = 0` forces `dz = 0`, and `z` generates. -/
theorem formallyUnramified_localRingHom (I J : Ideal k[X]) [I.IsPrime] [J.IsPrime]
    (hIJ : I = J.comap (aeval q).toRingHom) (hq : derivative q ∉ J) :
    (Localization.localRingHom I J (aeval q).toRingHom hIJ).FormallyUnramified := by
  let R := Localization.AtPrime I
  let S := Localization.AtPrime J
  let f := Localization.localRingHom I J (aeval q).toRingHom hIJ
  let : Algebra R S := f.toAlgebra
  change Algebra.FormallyUnramified R S
  let D := KaehlerDifferential.D R S
  have halg (a : k[X]) : algebraMap R S (algebraMap k[X] R a) =
      algebraMap k[X] S (aeval q a) := Localization.localRingHom_to_map _ _ _ hIJ a
  set y := algebraMap k[X] S X
  have hC (a : k) : D (algebraMap k[X] S (C a)) = 0 := by
    have h0 : aeval q (C a) = C a := by simp
    rw [← h0, ← halg]
    exact D.map_algebraMap _
  have hder (a : k[X]) : D (algebraMap k[X] S a) = algebraMap k[X] S (derivative a) • D y := by
    induction a using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add, D.map_add, hf, hg, derivative_add, map_add]
      exact (add_smul (R := S) (M := Ω[S⁄R]) _ _ _).symm
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow, map_mul, map_pow, D.leibniz,
        D.leibniz_pow, hC, smul_zero, add_zero, map_mul, map_pow, C_mul, map_mul]
      rw [← Nat.cast_smul_eq_nsmul S]
      simp only [smul_smul, map_natCast]
      congr 1
      ring
  have hy : D y = 0 := by
    have h1 : D (algebraMap k[X] S q) = 0 := by
      rw [← aeval_X (R := k) q, ← halg]
      exact D.map_algebraMap _
    rw [hder] at h1
    have hu : IsUnit (algebraMap k[X] S (derivative q)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff S J _).mpr hq
    exact (hu.smul_eq_zero).mp h1
  have hpoly (a : k[X]) : D (algebraMap k[X] S a) = 0 := by
    rw [hder, hy]
    exact smul_zero (M := S) (A := Ω[S⁄R]) _
  have hall (s : S) : D s = 0 := by
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl s
    have ht : IsUnit (algebraMap k[X] S t) := IsLocalization.map_units S t
    have h1 := D.leibniz (algebraMap k[X] S t) (IsLocalization.mk' S a t)
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left, hpoly,
      hpoly, smul_zero, add_zero] at h1
    exact (ht.smul_eq_zero).mp h1.symm
  refine ⟨subsingleton_of_forall_eq 0 fun m ↦ ?_⟩
  have hm : m ∈ Submodule.span S (Set.range D) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hall s
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul a x _ hx => rw [hx, smul_zero]

end Unramified

/-! ### The normal model `𝔸¹_K → X` -/

variable (p : ℕ) [hp : Fact p.Prime]

/-- The affine line `𝔸¹_K = Spec K[z]`. -/
abbrev N : Scheme := Spec (CommRingCat.of (K p)[X])

/-- `ψ^* : K[z] → K[z]`, `f ↦ f ∘ ψ`. -/
def psiStar : (K p)[X] →+* (K p)[X] := (aeval (ψ p)).toRingHom

/-- `ψ : 𝔸¹ → 𝔸¹`. -/
def psiN : N p ⟶ N p := Spec.map (CommRingCat.ofHom (psiStar p))

/-- The finite birational map `ν₀ : 𝔸¹ → X` induced by `A ⊆ K[z]`. -/
def nu0 : N p ⟶ Xs p := Spec.map (CommRingCat.ofHom (A p).val.toRingHom)

theorem psiN_nu0 : psiN p ≫ nu0 p = nu0 p ≫ phi p := by
  rw [psiN, nu0, phi, ← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem nu0_apply (y : N p) :
    (nu0 p) y = PrimeSpectrum.comap (A p).val.toRingHom (y : PrimeSpectrum (K p)[X]) := rfl

theorem psiN_apply (y : N p) :
    (psiN p) y = PrimeSpectrum.comap (psiStar p) (y : PrimeSpectrum (K p)[X]) := rfl

theorem h_ne_zero : h p ≠ 0 := fun h0 ↦ by
  have := natDegree_h p
  rw [h0, natDegree_zero] at this
  exact hp.out.ne_zero this.symm

theorem X_pow_mem_A : (X : (K p)[X]) ^ p ∈ A p := by
  rw [X_pow_eq, mul_add, mul_one, mul_comm]
  exact (A p).add_mem (h_mul_mem_A p _) ((A p).algebraMap_mem _)

/-- `K[z]` is finite over `A`: it is generated by `z`, and `z^p ∈ A`. -/
theorem val_finite : (A p).val.toRingHom.Finite := by
  have hint : IsIntegral (A p) (X : (K p)[X]) := by
    refine ⟨X ^ p - C ⟨X ^ p, X_pow_mem_A p⟩, monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
    simp [eval₂_sub]
  have hadj : Algebra.adjoin (A p) {(X : (K p)[X])} = ⊤ := by
    refine eq_top_iff.mpr fun f _ ↦ ?_
    clear ‹f ∈ ⊤›
    induction f using Polynomial.induction_on' with
    | add f g hf hg => exact add_mem hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      have : (C a : (K p)[X]) = algebraMap (A p) (K p)[X] ⟨C a, (A p).algebraMap_mem a⟩ := rfl
      rw [this]
      exact mul_mem (Subalgebra.algebraMap_mem _ _)
        (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have : Module.Finite (A p) (K p)[X] :=
    ⟨by rw [← Algebra.top_toSubmodule, ← hadj]; exact hint.fg_adjoin_singleton⟩
  exact RingHom.finite_algebraMap.mpr this

instance : IsFinite (nu0 p) := by
  rw [nu0, IsFinite.SpecMap_iff]
  exact val_finite p

instance : LocallyOfFiniteType (psiN p) := by
  rw [psiN, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change ((aeval (ψ p)).toRingHom : (K p)[X] →+* (K p)[X]).FiniteType
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap (K p) (K p)[X]) ?_
  convert RingHom.finiteType_algebraMap.mpr
    (inferInstance : Algebra.FiniteType (K p) (K p)[X]) using 1
  exact (aeval (ψ p)).comp_algebraMap

/-! ### The function field and the map `Spec K(X) → 𝔸¹` -/

/-- `A → K(X)`, the germ at the generic point. -/
def eAhom : CommRingCat.of (A p) ⟶ (Xs p).functionField :=
  (Scheme.ΓSpecIso (CommRingCat.of (A p))).inv ≫
    (Xs p).presheaf.germ ⊤ (genericPoint (Xs p)) trivial

/-- `A → K(X)`. -/
def eA : A p →+* (Xs p).functionField := (eAhom p).hom

theorem eA_injective : Function.Injective (eA p) := by
  refine (germ_injective_of_isIntegral (X := Xs p) (U := ⊤) _ trivial).comp ?_
  exact ((ConcreteCategory.isIso_iff_bijective
    (Scheme.ΓSpecIso (CommRingCat.of (A p))).inv).mp inferInstance).1

theorem hA_ne_zero : hA p ≠ 0 := fun h0 ↦ h_ne_zero p (congrArg Subtype.val h0)

theorem eA_hA_ne_zero : eA p (hA p) ≠ 0 :=
  fun h0 ↦ hA_ne_zero p (eA_injective p (h0.trans (map_zero _).symm))

/-- `h P ∈ A`. -/
def hmul (P : (K p)[X]) : A p := ⟨h p * P, h_mul_mem_A p P⟩

/-- `K[z] → K(X)`, `P ↦ (h P)/h`. -/
def jring : (K p)[X] →+* (Xs p).functionField where
  toFun P := eA p (hmul p P) / eA p (hA p)
  map_one' := by
    have : hmul p 1 = hA p := Subtype.ext (mul_one _)
    rw [this, div_self (eA_hA_ne_zero p)]
  map_mul' P Q := by
    have : hmul p (P * Q) * hA p = hmul p P * hmul p Q :=
      Subtype.ext (by simp only [hmul, hA, Subalgebra.coe_mul]; ring)
    have hne := eA_hA_ne_zero p
    rw [div_mul_div_comm, ← map_mul, ← this, map_mul, mul_div_mul_right _ _ hne]
  map_zero' := by
    have : hmul p 0 = 0 := Subtype.ext (mul_zero _)
    rw [this, map_zero, zero_div]
  map_add' P Q := by
    have : hmul p (P + Q) = hmul p P + hmul p Q := Subtype.ext (mul_add _ _ _)
    rw [this, map_add, add_div]

theorem jring_val (a : A p) : jring p (a : (K p)[X]) = eA p a := by
  have : hmul p a = hA p * a := rfl
  change eA p (hmul p a) / eA p (hA p) = _
  rw [this, map_mul, mul_div_cancel_left₀ _ (eA_hA_ne_zero p)]

theorem jring_injective : Function.Injective (jring p) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  change eA p (hmul p P) / eA p (hA p) = 0 at hP
  rw [div_eq_zero_iff, or_iff_left (eA_hA_ne_zero p), ← map_zero (eA p)] at hP
  have := congrArg Subtype.val (eA_injective p hP)
  exact (mul_eq_zero.mp this).resolve_left (h_ne_zero p)

/-- `j : Spec K(X) → 𝔸¹`. -/
def jN : Spec (Xs p).functionField ⟶ N p := Spec.map (CommRingCat.ofHom (jring p))

theorem jN_nu0 : jN p ≫ nu0 p = (Xs p).fromSpecStalk (genericPoint (Xs p)) := by
  rw [Spec.fromSpecStalk_eq]
  have : CommRingCat.ofHom (A p).val.toRingHom ≫ CommRingCat.ofHom (jring p) = eAhom p := by
    ext a
    exact jring_val p a
  change _ = Spec.map (eAhom p)
  rw [← this, Spec.map_comp]
  rfl


/-! ### The comparison map `α : X̃ → 𝔸¹` -/

/-- `α : X̃ → 𝔸¹`, from the universal property of the relative normalization `X̃` of `X` in
`Spec K(X)`: the generic inclusion factors as `Spec K(X) → 𝔸¹ → X` with `𝔸¹ → X` finite. -/
def alpha : Pcf.Palomar.normalization (Xs p) ⟶ N p :=
  ((Xs p).fromSpecStalk (genericPoint (Xs p))).normalizationDesc (jN p) (nu0 p) (jN_nu0 p).symm

instance : IsIntegralHom (alpha p) := by
  unfold alpha; infer_instance

theorem alpha_nu0 : alpha p ≫ nu0 p = Pcf.Palomar.normalizationMap (Xs p) :=
  ((Xs p).fromSpecStalk (genericPoint (Xs p))).normalizationDesc_comp _ _ _

theorem gen_alpha : Pcf.Palomar.genericToNormalization (Xs p) ≫ alpha p = jN p :=
  ((Xs p).fromSpecStalk (genericPoint (Xs p))).toNormalization_normalizationDesc _ _ _

/-- Two ring maps `K[z] → L` agreeing on `A` agree, if `h` does not map to `0`. -/
theorem ringHom_ext_of_val {L : Type*} [Field L] (a b : (K p)[X] →+* L)
    (hab : a.comp (A p).val.toRingHom = b.comp (A p).val.toRingHom) (hh : a (h p) ≠ 0) :
    a = b := by
  have hv (f : A p) : a f = b f := RingHom.congr_fun hab f
  refine RingHom.ext fun P ↦ ?_
  have h1 := hv (hmul p P)
  have h2 : a (h p) = b (h p) := hv (hA p)
  change a (h p * P) = b (h p * P) at h1
  rw [map_mul, map_mul, ← h2] at h1
  exact mul_left_cancel₀ hh h1

theorem jN_comp_eq (v : Spec (Xs p).functionField ⟶ Spec (Xs p).functionField)
    (hv : v ≫ (Xs p).fromSpecStalk (genericPoint (Xs p)) =
      (Xs p).fromSpecStalk (genericPoint (Xs p)) ≫ phi p) :
    v ≫ jN p = jN p ≫ psiN p := by
  obtain ⟨r, rfl⟩ : ∃ r, Spec.map r = v := ⟨Spec.preimage v, Spec.map_preimage v⟩
  rw [← jN_nu0] at hv
  have hv' : Spec.map (CommRingCat.ofHom (A p).val.toRingHom ≫
        CommRingCat.ofHom (jring p) ≫ r) =
      Spec.map (CommRingCat.ofHom (phiStar p).toRingHom ≫
        CommRingCat.ofHom (A p).val.toRingHom ≫ CommRingCat.ofHom (jring p)) := by
    simp only [Spec.map_comp]
    exact hv
  have hring := Spec.map_injective hv'
  suffices hs : CommRingCat.ofHom (jring p) ≫ r =
      CommRingCat.ofHom (psiStar p) ≫ CommRingCat.ofHom (jring p) by
    have := congrArg Spec.map hs
    simp only [Spec.map_comp] at this
    exact this
  refine CommRingCat.hom_ext (ringHom_ext_of_val p _ _ ?_ ?_)
  · exact congrArg CommRingCat.Hom.hom hring
  · change r.hom (jring p (hA p : (K p)[X])) ≠ 0
    rw [map_ne_zero_iff _ r.hom.injective, jring_val]
    exact eA_hA_ne_zero p

/-- **The lift commutes with `ψ`**: `g ≫ α = α ≫ ψ` for every lift `g` of `φ` to `X̃`. -/
theorem lift_alpha (g : Pcf.Palomar.normalization (Xs p) ⟶ Pcf.Palomar.normalization (Xs p))
    (hg : Pcf.Palomar.IsNormalizationLift (phi p) g) : g ≫ alpha p = alpha p ≫ psiN p := by
  obtain ⟨hn, v, hv⟩ := hg
  have hc : Pcf.Palomar.genericToNormalization (Xs p) ≫ Pcf.Palomar.normalizationMap (Xs p) =
      (Xs p).fromSpecStalk (genericPoint (Xs p)) := Pcf.schemeGenericToNormalization_comp (Xs p)
  have hvη : v ≫ (Xs p).fromSpecStalk (genericPoint (Xs p)) =
      (Xs p).fromSpecStalk (genericPoint (Xs p)) ≫ phi p := by
    rw [← hc, ← Category.assoc, ← hv, Category.assoc, hn, ← Category.assoc, hc]
  refine ext_of_isDominant_of_isSeparated (nu0 p) ?_
    (Pcf.Palomar.genericToNormalization (Xs p)) ?_
  · rw [Category.assoc, alpha_nu0, hn, Category.assoc, psiN_nu0, ← Category.assoc, alpha_nu0]
  · rw [← Category.assoc, hv, Category.assoc, gen_alpha, ← Category.assoc, gen_alpha]
    exact jN_comp_eq p v hvη


/-! ### `α` is birational at every point -/

/-- In a tower `R → S → L` into a field with `S → L` injective, if `L` is a fraction field of
`R` then it is one of `S`. -/
theorem isFractionRing_of_comp {R S L : Type*} [CommRing R] [CommRing S] [Field L]
    (w : R →+* S) (t : S →+* L) (ht : Function.Injective t)
    (H : letI := (t.comp w).toAlgebra; IsFractionRing R L) :
    letI := t.toAlgebra; IsFractionRing S L := by
  let := (t.comp w).toAlgebra
  obtain ⟨hunit, hsurj, -⟩ := (_root_.isLocalization_iff (M := nonZeroDivisors R) (S := L)).mp H
  let := t.toAlgebra
  have : Nontrivial S := ⟨⟨0, 1, fun h0 ↦ (one_ne_zero (α := L)) (by
    simpa using congrArg t h0.symm)⟩⟩
  have : NoZeroDivisors S := ht.noZeroDivisors t (map_zero t) (map_mul t)
  refine (_root_.isLocalization_iff (M := nonZeroDivisors S) (S := L)).mpr
    ⟨fun y ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · refine isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.coe_ne_zero y ?_
    exact ht (h0.trans (map_zero t).symm)
  · obtain ⟨⟨a, b⟩, hab⟩ := hsurj z
    have hb : t (w b) ≠ 0 := (hunit b).ne_zero
    refine ⟨⟨w a, ⟨w b, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hb ?_⟩⟩, hab⟩
    rw [h0, map_zero]
  · exact ⟨1, by rw [ht hxy]⟩

instance : IsDomain (CommRingCat.of (K p)[X]) := inferInstanceAs (IsDomain (K p)[X])

instance : IsDominant (jN p) := by
  rw [isDominant_iff]
  have hmem : genericPoint (N p) ∈ Set.range (jN p) := by
    refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Xs p).functionField), ?_⟩
    rw [genericPoint_eq_bot_of_affine (CommRingCat.of (K p)[X])]
    refine PrimeSpectrum.ext ?_
    change Ideal.comap (jring p) ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (jring_injective p)
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset ?_)
  rw [← (genericPoint_spec (N p)).def]
  exact closure_mono (Set.singleton_subset_iff.mpr hmem)

instance : IsDominant (alpha p) := by
  have : IsDominant (Pcf.Palomar.genericToNormalization (Xs p) ≫ alpha p) := by
    rw [gen_alpha]; infer_instance
  exact IsDominant.of_comp (Pcf.Palomar.genericToNormalization (Xs p)) _

/-- `α` induces the identity of function fields, at every point of `X̃`. -/
theorem alpha_stalkBirationalAt (y : Pcf.Palomar.normalization (Xs p)) :
    Pcf.IsStalkBirationalAt (alpha p) y := by
  have hν := Pcf.schemeGlobalNormalizationMap_stalkBirationalAt (Xs p) y
  let t := (algebraMap ((Pcf.Palomar.normalization (Xs p)).presheaf.stalk y)
    (Pcf.Palomar.normalization (Xs p)).functionField).comp ((alpha p).stalkMap y).hom
  have hst := Scheme.Hom.stalkMap_congr_hom _ _ (alpha_nu0 p).symm y
  rw [Scheme.Hom.stalkMap_comp] at hst
  let w := ((Xs p).presheaf.stalkCongr
    (.of_eq (congrArg (fun f : _ ⟶ Xs p ↦ f y) (alpha_nu0 p).symm))).hom ≫
    (nu0 p).stalkMap (alpha p y)
  let w := w.hom
  have ht : Function.Injective t :=
    (IsFractionRing.injective _ _).comp
      (Pcf.stalkMap_injective_of_dominant_integral (alpha p) y)
  refine isFractionRing_of_comp w t ht ?_
  unfold Pcf.IsStalkBirationalAt at hν
  convert hν using 3
  rw [hst]
  rfl


/-! ### The critical point `z = 0` -/

/-- The point `z = 0` of `𝔸¹`. -/
def oN : N p :=
  (⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩ :
    PrimeSpectrum (K p)[X])

/-- Every prime of `K[z]` containing `z` is `(z)`. -/
theorem eq_oN (P : N p) (hP : (X : (K p)[X]) ∈ (P : PrimeSpectrum (K p)[X]).asIdeal) :
    P = oN p := by
  have hmax : (Ideal.span {(X : (K p)[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  refine PrimeSpectrum.ext (hmax.eq_of_le (P : PrimeSpectrum (K p)[X]).isPrime.ne_top ?_).symm
  rwa [Ideal.span_le, Set.singleton_subset_iff]

theorem psiN_oN : psiN p (oN p) = oN p := by
  refine eq_oN p _ ?_
  rw [psiN_apply]
  change psiStar p X ∈ Ideal.span {X}
  rw [Ideal.mem_span_singleton]
  change X ∣ aeval (ψ p) X
  rw [aeval_X, ψ, pow_succ, ← mul_assoc]
  exact dvd_mul_left _ _

/-- The image of `z = 0` in `X` is not `x`, since `h(0) = -1`. -/
theorem nu0_oN_ne_x : nu0 p (oN p) ≠ x p := by
  intro heq
  have hmem : hA p ∈ (x p : PrimeSpectrum (A p)).asIdeal := (mem_xIdeal p).mpr dvd_rfl
  rw [← heq, nu0_apply] at hmem
  change (h p) ∈ Ideal.span {X} at hmem
  rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero, h_eval_zero] at hmem
  exact one_ne_zero (neg_eq_zero.mp hmem)

/-- Away from `z = 0`, `ψ` is formally unramified on stalks: `ψ' = c z^p`. -/
theorem psiN_stalkMap_formallyUnramified (P : N p)
    (hP : (X : (K p)[X]) ∉ (P : PrimeSpectrum (K p)[X]).asIdeal) :
    ((psiN p).stalkMap P).hom.FormallyUnramified := by
  refine (RingHom.RespectsIso.arrow_mk_iso_iff RingHom.FormallyUnramified.respectsIso
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (psiStar p)) P)).mpr ?_
  have hPp : (P : PrimeSpectrum (K p)[X]).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  have hQp := (PrimeSpectrum.comap (psiStar p) (P : PrimeSpectrum (K p)[X])).isPrime
  refine @formallyUnramified_localRingHom _ _ (ψ p) _ _ hQp hPp rfl ?_
  rw [derivative_ψ]
  intro hmem
  rcases (P : PrimeSpectrum (K p)[X]).isPrime.mem_or_mem hmem with hc | hX
  · refine (P : PrimeSpectrum (K p)[X]).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hc ?_)
    exact isUnit_C.mpr (Ne.isUnit RatFunc.X_ne_zero)
  · exact hP ((P : PrimeSpectrum (K p)[X]).isPrime.mem_of_pow_mem _ hX)

/-! ### Finiteness and noetherianity -/

instance : Algebra.FiniteType (K p) (A p) :=
  RingHom.finiteType_algebraMap.mp (algebraMap_finiteType p)

instance : IsNoetherianRing (A p) := Algebra.FiniteType.isNoetherianRing (K p) (A p)

instance : IsNoetherianRing (CommRingCat.of (A p)) := inferInstanceAs (IsNoetherianRing (A p))

instance : IsLocallyNoetherian (Xs p) := inferInstance

instance : IsFinite (Pcf.Palomar.normalizationMap (Xs p)) :=
  Pcf.schemeGlobalNormalizationMap_isFinite (Xs p) (K p) (Xs p ↘ Spec (.of (K p)))

/-! ### PCF -/

/-- **The only critical point of the lift is over `z = 0`.** At a codimension-one point `y` of
`X̃` where the lift of `φ` ramifies, `α(y) = (z)`: otherwise `ψ` is formally unramified on the
stalk at `α(y)`, contradicting `e > 1` across the birational square `g ≫ α = α ≫ ψ`. -/
theorem alpha_eq_oN_of_ramified (y : Pcf.Palomar.normalization (Xs p))
    (hy : Order.coheight y = 1)
    (hram : 1 < Pcf.Palomar.ramificationIndexAt (Pcf.schemeGlobalNormalizationLift (phi p)) y) :
    alpha p y = oN p := by
  have hsq := lift_alpha p _ (Pcf.Palomar.isNormalizationLift_lift (phi p))
  have hnf := Pcf.not_formallyUnramified_stalkMap_of_one_lt_schemeDivisorRamificationIdx
    (psiN p) (Pcf.schemeGlobalNormalizationLift (phi p)) (alpha p) hsq ⟨y, hy⟩
    (alpha_stalkBirationalAt p y) hram
  by_contra hne
  exact hnf (psiN_stalkMap_formallyUnramified p _ fun hX ↦ hne (eq_oN p _ hX))

/-- The post-critical set of every lift of `φ` lies over `z = 0`. -/
theorem postcriticalSet_subset (g : Pcf.Palomar.normalization (Xs p) ⟶
    Pcf.Palomar.normalization (Xs p)) (hg : Pcf.Palomar.IsNormalizationLift (phi p) g) :
    Pcf.Palomar.postcriticalSet g ⊆ alpha p ⁻¹' {oN p} := by
  obtain rfl := Pcf.Palomar.isNormalizationLift_unique (phi p) hg
    (Pcf.Palomar.isNormalizationLift_lift (phi p))
  rintro _ ⟨y, hy, hram, n, rfl⟩
  have hsq := lift_alpha p _ (Pcf.Palomar.isNormalizationLift_lift (phi p))
  have hsemi : Function.Semiconj (alpha p) (Pcf.schemeGlobalNormalizationLift (phi p))
      (psiN p) := fun z ↦ by
    change (Pcf.schemeGlobalNormalizationLift (phi p) ≫ alpha p) z = _
    rw [hsq]; rfl
  change alpha p _ = oN p
  rw [(hsemi.iterate_right (n + 1)) y, alpha_eq_oN_of_ramified p y hy hram]
  exact Function.iterate_fixed (psiN_oN p) _

/-- **`φ` is PCF on the normalization** (`ex:nonnormal-charp`). -/
theorem isNormalizedPCF_phi : Pcf.Palomar.IsNormalizedPCF (phi p) := by
  intro g hg
  refine Set.Finite.subset ?_ (postcriticalSet_subset p g hg)
  refine ((Pcf.Palomar.normalizationMap (Xs p)).finite_preimage_singleton (nu0 p (oN p))).subset ?_
  intro y hy
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
  rw [← alpha_nu0, Scheme.Hom.comp_apply, hy]

/-- **`x ∉ PC(φ)`**: the post-critical set of every lift of `φ` maps to the single point
`ν₀(0) ≠ x` of `X`. -/
theorem normalizationMap_postcriticalSet_ne_x (g : Pcf.Palomar.normalization (Xs p) ⟶
    Pcf.Palomar.normalization (Xs p)) (hg : Pcf.Palomar.IsNormalizationLift (phi p) g)
    {y : Pcf.Palomar.normalization (Xs p)} (hy : y ∈ Pcf.Palomar.postcriticalSet g) :
    Pcf.Palomar.normalizationMap (Xs p) y = nu0 p (oN p) ∧
      Pcf.Palomar.normalizationMap (Xs p) y ≠ x p := by
  have hα : alpha p y = oN p := postcriticalSet_subset p g hg hy
  have : Pcf.Palomar.normalizationMap (Xs p) y = nu0 p (oN p) := by
    rw [← alpha_nu0, Scheme.Hom.comp_apply, hα]
  exact ⟨this, this ▸ nu0_oN_ne_x p⟩


end

end PreimageFields.Examples.NonnormalCharP
