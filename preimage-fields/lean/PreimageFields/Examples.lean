/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Examples of `latex/preimage-fields.tex`

Algebraic cores of three examples of `latex/preimage-fields.tex`: Example `ex:nonnormal-charp`,
the characteristic-`p` claim of Remark `rem:bridy-comparison`, and Example `ex:disconnected`.
The docstring of each section says exactly which claims are formalized and which are not. No
statement here is about schemes: `Spec A`, `φ : X → X`, `PC(φ)` and the scheme-level field
`inverseImageField` do not appear, and `Pcf.Palomar.IsNormalizedPCF` is not used.
-/

@[expose] public section

open Polynomial

namespace PreimageFields.Examples

noncomputable section

/-! ### A common lemma: `X` is not a proper power in `k(X)` -/

theorem intDegree_pow {k : Type*} [Field k] {b : RatFunc k} (hb : b ≠ 0) (n : ℕ) :
    (b ^ n).intDegree = n * b.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hb) hb, ih]
    push_cast; ring

/-- The variable `X` of `k(X)` is not an `n`-th power for `n ≠ 1`. -/
theorem pow_ne_X {k : Type*} [Field k] {n : ℕ} (hn : n ≠ 1) (b : RatFunc k) :
    b ^ n ≠ RatFunc.X := by
  intro h
  rcases n with _ | n
  · have := congrArg RatFunc.intDegree h
    simp at this
  have hb : b ≠ 0 := by
    rintro rfl
    simp [RatFunc.X_ne_zero.symm] at h
  have := congrArg RatFunc.intDegree h
  rw [intDegree_pow hb, RatFunc.intDegree_X] at this
  have h1 : ((n + 1 : ℕ) : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) this
  exact hn (by exact_mod_cast h1)

/-! ### Example `ex:nonnormal-charp`

`p` prime, `K = 𝔽_p(c)` (`RatFunc (ZMod p)`), `h = c z^p - 1`, `ψ = c z^{p+1}`,
`A = K + h K[z] ⊆ K[z]`.

Formalized:
* `A` as a `K`-subalgebra of `K[z]` (`A`), `h K[z] ⊆ A` (`h_mul_mem_A`), `z ∉ A`
  (`X_not_mem_A`) and `z^p = c⁻¹ (h + 1)` (`X_pow_eq`): the nonnormality witnesses.
* `ψ^* A ⊆ A` (`comp_ψ_mem_A`, `phiStar`), i.e. `ψ` descends to `φ`; `φ(x) = x` as
  `(φ^*)⁻¹(h K[z]) = h K[z]` on `A` (`fixed_point`).
* `ψ' = c z^p`, the only affine critical point is `0`, it is fixed, and `h(0) = -1`
  (`derivative_ψ`, `aeval_derivative_ψ_eq_zero_iff`, `ψ_eval_zero`, `h_eval_zero`).
* Arithmetic shadow of the Galois-closure claim: `gcd(p, 2(p+1)) = 1` for odd `p` and
  `ord_{p+1}(p) = 2` (`coprime_two_mul_succ`, `orderOf_p_mod_succ`).
* Residue fields: any geometric point `y` with `h(ψ(y)) = 0` has `c^{1/p} ∈ K(y)`
  (`exists_pthRoot_mem_adjoin`); such a `y = ζθ` with `h(y) ≠ 0` exists in `K̄`
  (`exists_preimage_ne`).
* Ramification: for every irreducible `P`, `(P(t))` over `(P(c))` in `𝔽_p[c] ⊆ 𝔽_p[t]`,
  `c ↦ t^p`, has ramification index `p` (`ramificationIdx'_eq`, `ramificationIdx_eq`); every
  nonzero prime of `𝔽_p[c]` is ramified (`not_isUnramifiedIn`); the integral closure of `𝔽_p[c]`
  in `K(c^{1/p}) = Frac 𝔽_p[t]` is `𝔽_p[t]` (`integralClosureEquiv`); and if `K(c^{1/p})` is
  `IsUnramifiedOutside S` then `S` contains every nonzero prime (`mem_of_isUnramifiedOutside`).

Not formalized: `A` finitely generated, `𝔸¹ → Spec A` the normalization, `φ` finite surjective
as a scheme map, `x ∉ PC(φ)` as a scheme statement, the Galois closure `K(μ_{p+1}, z)` and its
degree `2(p+1)`, the identification of `κ(q)` with a residue field of `Spec A`, and hence the
inclusion `K(c^{1/p}) ⊆ K₁(x)` for `inverseImageField`. The step from "`K(c^{1/p})` is ramified"
to "`K₁(x)` is ramified" (ramification goes up in towers) is also not formalized. -/

namespace NonnormalCharP

variable (p : ℕ) [hp : Fact p.Prime]

/-- The field `K = 𝔽_p(c)`. -/
abbrev K := RatFunc (ZMod p)

/-- The transcendental `c ∈ K`. -/
abbrev c : K p := RatFunc.X

/-- The polynomial `h = c z^p - 1 ∈ K[z]`. -/
def h : (K p)[X] := C (c p) * X ^ p - 1

/-- The polynomial `ψ = c z^{p+1}` defining `ψ : 𝔸¹_K → 𝔸¹_K`. -/
def ψ : (K p)[X] := C (c p) * X ^ (p + 1)

theorem h_comp_ψ : (h p).comp (ψ p) = (C (c p) * X ^ p) ^ (p + 1) - 1 := by
  simp only [h, ψ, sub_comp, mul_comp, C_comp, X_pow_comp, one_comp]
  ring

/-- `h ∣ h ∘ ψ`, i.e. `ψ(θ) = θ` for the root `θ = c^{-1/p}` of `h`. -/
theorem h_dvd_h_comp_ψ : h p ∣ (h p).comp (ψ p) := by
  rw [h_comp_ψ]
  have := sub_dvd_pow_sub_pow (C (c p) * X ^ p) 1 (p + 1)
  rw [one_pow] at this
  exact this

theorem dvd_iff_of_dvd_sub {f g : (K p)[X]} {a : K p} (ha : g ∣ f - C a) :
    g ∣ f ↔ g ∣ C a := by
  constructor
  · intro hf
    simpa using dvd_sub hf ha
  · intro hc
    simpa using dvd_add ha hc

theorem dvd_comp_ψ {f : (K p)[X]} (hf : h p ∣ f) : h p ∣ f.comp (ψ p) := by
  obtain ⟨q, rfl⟩ := hf
  exact (h_dvd_h_comp_ψ p).trans ⟨q.comp (ψ p), by rw [mul_comp]⟩

/-- The ring `A = K + h K[z] ⊆ K[z]`. -/
def A : Subalgebra (K p) (K p)[X] where
  carrier := {f | ∃ a : K p, h p ∣ f - C a}
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    have : f * g - C (a * b) = (f - C a) * g + C a * (g - C b) := by rw [C_mul]; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    have : f + g - C (a + b) = (f - C a) + (g - C b) := by rw [C_add]; ring
    rw [this]
    exact dvd_add ha hb
  algebraMap_mem' a := ⟨a, by simp⟩

theorem mem_A {f : (K p)[X]} : f ∈ A p ↔ ∃ a : K p, h p ∣ f - C a := Iff.rfl

/-- The maximal ideal `h K[z]` of the point `x` is contained in `A`. -/
theorem h_mul_mem_A (g : (K p)[X]) : h p * g ∈ A p := ⟨0, by simp⟩

/-- `ψ^* A ⊆ A`: the map `ψ` descends to `φ : X → X`, `X = Spec A`. -/
theorem comp_ψ_mem_A {f : (K p)[X]} (hf : f ∈ A p) : f.comp (ψ p) ∈ A p := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, ?_⟩
  have : f.comp (ψ p) - C a = (f - C a).comp (ψ p) := by simp
  rw [this]
  exact dvd_comp_ψ p ha

/-- The pullback `φ^* : A → A`, `f ↦ f ∘ ψ`. -/
def phiStar : A p →ₐ[K p] A p :=
  ((Polynomial.aeval (ψ p)).comp (A p).val).codRestrict (A p) fun f ↦ by
    simpa [← Polynomial.comp_eq_aeval] using comp_ψ_mem_A p f.2

/-- `φ(x) = x`: for `f ∈ A`, `f ∘ ψ` lies in the maximal ideal `h K[z]` of `x` exactly when
`f` does, i.e. `(φ^*)⁻¹(𝔪_x) = 𝔪_x`. -/
theorem fixed_point {f : (K p)[X]} (hf : f ∈ A p) : h p ∣ f.comp (ψ p) ↔ h p ∣ f := by
  obtain ⟨a, ha⟩ := hf
  have ha' : h p ∣ f.comp (ψ p) - C a := by
    have : f.comp (ψ p) - C a = (f - C a).comp (ψ p) := by simp
    rw [this]; exact dvd_comp_ψ p ha
  rw [dvd_iff_of_dvd_sub p ha, dvd_iff_of_dvd_sub p ha']

/-- The ring `A` is not normal: `z ∉ A`, while `z = (h z)/h` with `h z, h ∈ A`, and `z` is a root of
the monic polynomial `Y^p - c⁻¹ (h + 1)` with coefficients in `A`. -/
theorem X_not_mem_A : (X : (K p)[X]) ∉ A p := by
  rintro ⟨a, ha⟩
  have h0 : X - C a ≠ 0 := X_sub_C_ne_zero a
  have := natDegree_le_of_dvd ha h0
  have hdeg : (h p).natDegree = p := by
    rw [h, natDegree_sub_eq_left_of_natDegree_lt] <;>
      simp [RatFunc.X_ne_zero, hp.out.pos]
  rw [hdeg, natDegree_X_sub_C] at this
  exact absurd this (by have := hp.out.two_le; omega)

theorem X_pow_eq : (X : (K p)[X]) ^ p = C (c p)⁻¹ * (h p + 1) := by
  rw [h, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, C_1, one_mul]

/-- The only critical point of `ψ` in `𝔸¹` is `z = 0`: `ψ' = c z^p` in characteristic `p`. -/
theorem derivative_ψ : derivative (ψ p) = C (c p) * X ^ p := by
  simp [ψ]

theorem aeval_derivative_ψ_eq_zero_iff {L : Type*} [Field L] [Algebra (K p) L] (y : L) :
    aeval y (derivative (ψ p)) = 0 ↔ y = 0 := by
  simp [derivative_ψ, RatFunc.X_ne_zero, hp.out.ne_zero]

/-- The critical point `0` is fixed by `ψ`. -/
theorem ψ_eval_zero : (ψ p).eval 0 = 0 := by simp [ψ]

/-- The image of the critical point `0` in `X` is not `x`, since `h(0) = -1 ≠ 0`. -/
theorem h_eval_zero : (h p).eval 0 = -1 := by simp [h, hp.out.ne_zero]

/-- Arithmetic part of the Galois-closure claim: `p` is prime to `2(p+1)` for odd `p`, and `p` has
order two modulo `p + 1`, so `[𝔽_p(μ_{p+1}) : 𝔽_p] = 2`. -/
theorem coprime_two_mul_succ (hp2 : p ≠ 2) : Nat.Coprime p (2 * (p + 1)) := by
  refine Nat.Coprime.mul_right ?_ ?_
  · exact (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
  · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)

theorem orderOf_p_mod_succ : orderOf (p : ZMod (p + 1)) = 2 := by
  have h3 : 2 < p + 1 := by have := hp.out.two_le; omega
  have : Fact (2 < p + 1) := ⟨h3⟩
  have hneg : (p : ZMod (p + 1)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast ZMod.natCast_self (p + 1)
  rw [hneg]
  exact orderOf_eq_prime (by simp) (ZMod.neg_one_ne_one)

/-- Residue-field core of `K(c^{1/p}) ⊆ K₁(x)`: if `y` (in any field over `K`) is a geometric
point with `ψ(y)` a root of `h` (i.e. `y` lies over `a = V(h)`), then `K(y)` contains a `p`-th root
of `c`, namely `(c y^{p+1})⁻¹`. -/
theorem exists_pthRoot_mem_adjoin {L : Type*} [Field L] [Algebra (K p) L] {y : L}
    (hy : aeval y ((h p).comp (ψ p)) = 0) :
    ∃ t ∈ IntermediateField.adjoin (K p) {y}, t ^ p = algebraMap (K p) L (c p) := by
  set θ := algebraMap (K p) L (c p) * y ^ (p + 1) with hθ
  have hθp : algebraMap (K p) L (c p) * θ ^ p = 1 := by
    rw [aeval_comp] at hy
    simpa [h, ψ, ← hθ, sub_eq_zero] using hy
  have hc : algebraMap (K p) L (c p) ≠ 0 := by simp [RatFunc.X_ne_zero]
  refine ⟨θ⁻¹, ?_, ?_⟩
  · refine inv_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem ?_ _))
    exact IntermediateField.mem_adjoin_simple_self _ _
  · rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_left hθp).symm

/-- There is a geometric point `q = ζθ ≠ a` of `𝔸¹` over `K` with `ψ(q) ∈ a = V(h)`, where `θ` is
the root of `h` and `ζ ≠ 1` is a `(p+1)`-st root of unity. Its image in `X` is therefore a first
preimage of `x` different from `x`. -/
theorem exists_preimage_ne :
    ∃ y : AlgebraicClosure (K p), aeval y ((h p).comp (ψ p)) = 0 ∧ aeval y (h p) ≠ 0 := by
  generalize hγdef : algebraMap (K p) (AlgebraicClosure (K p)) (c p) = γ
  have hγ : γ ≠ 0 := by rw [← hγdef]; simp [RatFunc.X_ne_zero]
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq γ⁻¹ hp.out.pos
  have hγθ : γ * θ ^ p = 1 := by rw [hθ, mul_inv_cancel₀ hγ]
  -- a `(p+1)`-st root of unity `ζ ≠ 1`, as a root of `1 + z + ⋯ + z^p`
  set G : (AlgebraicClosure (K p))[X] := ∑ i ∈ Finset.range (p + 1), X ^ i
  have hGmul : G * (X - C 1) = X ^ (p + 1) - 1 := by rw [C_1]; exact geom_sum_mul X (p + 1)
  have hGmonic : G.Monic := monic_geom_sum_X (by omega)
  have hGdeg : G.natDegree = p := by
    have := congrArg natDegree hGmul
    rw [natDegree_mul hGmonic.ne_zero (X_sub_C_ne_zero 1), natDegree_X_sub_C,
      natDegree_sub_eq_left_of_natDegree_lt (by simp)] at this
    simp at this
    omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root G
    (by rw [degree_eq_natDegree hGmonic.ne_zero, hGdeg]; exact_mod_cast hp.out.ne_zero)
  have hζpow : ζ ^ (p + 1) = 1 := by
    have := congrArg (eval ζ) hGmul
    simp only [eval_mul, hζ.eq_zero, zero_mul, eval_sub, eval_pow, eval_X, eval_one] at this
    exact (sub_eq_zero.mp this.symm)
  have hζ1 : ζ ≠ 1 := by
    rintro rfl
    have : eval 1 G = ((p + 1 : ℕ) : (AlgebraicClosure (K p))) := by simp [G]
    rw [hζ.eq_zero] at this
    have h1 : ((p + 1 : ℕ) : (AlgebraicClosure (K p))) = 1 := by
      push_cast; rw [CharP.cast_eq_zero (AlgebraicClosure (K p)) p, zero_add]
    rw [h1] at this
    exact zero_ne_one this
  refine ⟨ζ * θ, ?_, ?_⟩
  · have hψ : γ * (ζ * θ) ^ (p + 1) = θ := by
      rw [mul_pow, hζpow, one_mul, pow_succ, ← mul_assoc, hγθ, one_mul]
    rw [aeval_comp]
    simp [h, ψ, hγdef, hψ, hγθ]
  · have hζp : ζ ^ p ≠ 1 := by
      intro h1
      apply hζ1
      rw [pow_succ, h1, one_mul] at hζpow
      exact hζpow
    simp only [h, map_sub, map_mul, aeval_C, map_pow, aeval_X, map_one]
    rw [hγdef, mul_pow, mul_left_comm, hγθ, mul_one, sub_ne_zero]
    exact hζp

/-! ### Ramification of `𝔽_p[c] ⊆ 𝔽_p[c^{1/p}]`

The integral closure of `R = 𝔽_p[c]` in `K(c^{1/p})` is `𝔽_p[t]`, `t = c^{1/p}`. We model it by
`RootRing p`, a copy of `𝔽_p[t]` carrying the `𝔽_p[c]`-algebra structure `c ↦ t^p`
(`Polynomial.expand`). -/

/-- The ring `𝔽_p[t]`, `t = c^{1/p}`: a copy of `(ZMod p)[X]` carrying the `𝔽_p[c]`-algebra
structure `c ↦ t^p`. -/
def RootRing (p : ℕ) : Type := (ZMod p)[X]

instance (p : ℕ) : CommRing (RootRing p) := inferInstanceAs (CommRing (ZMod p)[X])

instance : IsDomain (RootRing p) := inferInstanceAs (IsDomain (ZMod p)[X])

instance : IsDedekindDomain (RootRing p) := inferInstanceAs (IsDedekindDomain (ZMod p)[X])

/-- The inclusion `𝔽_p[c] → 𝔽_p[t]`, `c ↦ t^p`. -/
instance (p : ℕ) : Algebra (ZMod p)[X] (RootRing p) :=
  RingHom.toAlgebra (S := RootRing p) (expand (ZMod p) p).toRingHom

/-- The identity `𝔽_p[X] → RootRing p` (the variable becomes `t`). -/
def toRoot : (ZMod p)[X] ≃+* RootRing p := RingEquiv.refl _

theorem toRoot_dvd_iff {a b : (ZMod p)[X]} : toRoot p a ∣ toRoot p b ↔ a ∣ b := Iff.rfl

theorem toRoot_prime {P : (ZMod p)[X]} (hP : Irreducible P) : Prime (toRoot p P) := hP.prime

theorem algebraMap_rootRing (f : (ZMod p)[X]) :
    algebraMap (ZMod p)[X] (RootRing p) f = toRoot p f ^ p :=
  ZMod.expand_card f

theorem map_span_singleton (P : (ZMod p)[X]) :
    (Ideal.span {P}).map (algebraMap (ZMod p)[X] (RootRing p)) =
      Ideal.span {toRoot p P} ^ p := by
  rw [Ideal.map_span, Set.image_singleton, algebraMap_rootRing, Ideal.span_singleton_pow]

theorem isPrime_span_toRoot {P : (ZMod p)[X]} (hP : Irreducible P) :
    (Ideal.span {toRoot p P}).IsPrime :=
  (Ideal.span_singleton_prime ((toRoot p).map_ne_zero_iff.mpr hP.ne_zero)).mpr
    (toRoot_prime p hP)

/-- The prime `(P(t))` of `𝔽_p[t]` lies over `(P(c))`. -/
theorem liesOver_span {P : (ZMod p)[X]} (hP : Irreducible P) :
    (Ideal.span {toRoot p P}).LiesOver (Ideal.span {P}) := by
  constructor
  ext f
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_span_singleton, algebraMap_rootRing]
  have hPr : Prime (toRoot p P) := toRoot_prime p hP
  constructor
  · intro hf
    exact (toRoot_dvd_iff p).mpr hf |>.trans (dvd_pow_self _ hp.out.ne_zero)
  · intro hf
    exact (toRoot_dvd_iff p).mp (hPr.dvd_of_dvd_pow hf)

/-- **Ramification index `p`** (`ex:nonnormal-charp`, last paragraph of the proof): for every
irreducible `P(c) ∈ 𝔽_p[c]`, the prime `(P(t))` of `𝔽_p[t]`, `t = c^{1/p}`, over `(P(c))` has
ramification index `p`, since `P(t^p) = P(t)^p`. -/
theorem ramificationIdx'_eq {P : (ZMod p)[X]} (hP : Irreducible P) :
    (Ideal.span {P}).ramificationIdx' (Ideal.span {toRoot p P}) = p := by
  have hPr : Prime (toRoot p P) := toRoot_prime p hP
  apply Ideal.ramificationIdx'_spec
  · rw [map_span_singleton]
  · rw [map_span_singleton, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton, pow_dvd_pow_iff hPr.ne_zero hPr.not_isUnit]
    omega

instance : Module.IsTorsionFree (ZMod p)[X] (RootRing p) :=
  Module.IsTorsionFree.comap (S := RootRing p) (algebraMap (ZMod p)[X] (RootRing p))
    (fun r hr ↦ by
      have hr0 : r ≠ 0 := by rintro rfl; exact not_isRegular_zero hr
      have : algebraMap (ZMod p)[X] (RootRing p) r ≠ 0 := by
        rw [algebraMap_rootRing]
        exact pow_ne_zero _ ((toRoot p).map_ne_zero_iff.mpr hr0)
      exact isRegular_iff_ne_zero.mpr this)
    (fun r m ↦ algebraMap_smul (RootRing p) r m)

instance : Algebra.FiniteType (ZMod p)[X] (RootRing p) := by
  refine ⟨⟨{toRoot p X}, ?_⟩⟩
  rw [Finset.coe_singleton, eq_top_iff]
  intro f _
  change toRoot p f ∈ _
  clear ‹f ∈ ⊤›
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial n a =>
    have hC : toRoot p (C a) = algebraMap (ZMod p)[X] (RootRing p) (C a) := by
      rw [algebraMap_rootRing, ← map_pow, ← C_pow, ZMod.pow_card]
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC]
    exact mul_mem (Subalgebra.algebraMap_mem _ _)
      (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)

/-- The same ramification index for Mathlib's length-based `Ideal.ramificationIdx`. -/
theorem ramificationIdx_eq {P : (ZMod p)[X]} (hP : Irreducible P) :
    (Ideal.span {toRoot p P}).ramificationIdx (ZMod p)[X] = p := by
  have := isPrime_span_toRoot p hP
  have := liesOver_span p hP
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {P}) _
    (by simpa using hP.ne_zero), ramificationIdx'_eq p hP]

/-- **Every nonzero prime of `𝔽_p[c]` ramifies in `𝔽_p[c^{1/p}]`** (Mathlib's
`Algebra.IsUnramifiedIn`). -/
theorem not_isUnramifiedIn (𝔭 : Ideal (ZMod p)[X]) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) :
    ¬ Algebra.IsUnramifiedIn (RootRing p) 𝔭 := by
  intro hunr
  set P := Submodule.IsPrincipal.generator 𝔭
  have hPprime : Prime P := Submodule.IsPrincipal.prime_generator_of_isPrime 𝔭 h𝔭
  have h𝔭P : 𝔭 = Ideal.span {P} := (Ideal.span_singleton_generator 𝔭).symm
  have hP : Irreducible P := hPprime.irreducible
  have := isPrime_span_toRoot p hP
  have hlo : (Ideal.span {toRoot p P}).LiesOver 𝔭 := h𝔭P ▸ liesOver_span p hP
  have h1 := hunr.ramificationIdx_eq_one hlo
  rw [ramificationIdx_eq p hP] at h1
  exact hp.out.one_lt.ne' h1

instance : IsIntegrallyClosed (RootRing p) := inferInstanceAs (IsIntegrallyClosed (ZMod p)[X])

/-- `t = c^{1/p}` is integral over `𝔽_p[c]`: it is a root of `Y^p - c`. -/
theorem isIntegral_t : IsIntegral (ZMod p)[X] (toRoot p X) := by
  refine ⟨X ^ p - C X, monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
  simp [eval₂_sub, algebraMap_rootRing]

instance : Algebra.IsIntegral (ZMod p)[X] (RootRing p) := by
  constructor
  intro g
  change IsIntegral _ (toRoot p g)
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | monomial n a =>
    have hC : toRoot p (C a) = algebraMap (ZMod p)[X] (RootRing p) (C a) := by
      rw [algebraMap_rootRing, ← map_pow, ← C_pow, ZMod.pow_card]
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC]
    exact isIntegral_algebraMap.mul ((isIntegral_t p).pow _)

/-- The field `K(c^{1/p}) = 𝔽_p(t)`, as an `𝔽_p[c]`-algebra via `c ↦ t^p`. -/
abbrev RootField := FractionRing (RootRing p)

/-- The integral closure of `𝔽_p[c]` in `K(c^{1/p})` is `𝔽_p[t]`. -/
def integralClosureEquiv :
    integralClosure (ZMod p)[X] (RootField p) ≃ₐ[(ZMod p)[X]] RootRing p :=
  IsIntegralClosure.equiv (ZMod p)[X] (integralClosure (ZMod p)[X] (RootField p))
    (RootField p) (RootRing p)

/-- **`K(c^{1/p})/K` is ramified at every prime of `𝔽_p[c]`**, in the sense of
`PreimageFields.IsUnramifiedOutside`: if `K(c^{1/p})` is unramified outside a set `S` of ideals of
`𝔽_p[c]`, then `S` contains every nonzero prime. -/
theorem mem_of_isUnramifiedOutside {S : Set (Ideal (ZMod p)[X])}
    (hS : IsUnramifiedOutside (ZMod p)[X] (L := RootField p) S)
    (𝔭 : Ideal (ZMod p)[X]) [h𝔭 : 𝔭.IsPrime] (h𝔭0 : 𝔭 ≠ ⊥) : 𝔭 ∈ S := by
  by_contra hmem
  exact not_isUnramifiedIn p 𝔭 h𝔭0
    (isUnramifiedIn_of_algEquiv (integralClosureEquiv p) (hS 𝔭 h𝔭 h𝔭0 hmem))

end NonnormalCharP

/-! ### Remark `rem:bridy-comparison`: `z ↦ z^{p+1} - c z` over `𝔽_p(c)`

Formalized: `deg f = p + 1` (`natDegree_f`); `f' = z^p - c` (`derivative_f`); `f = z(z^p - c)`,
so `V(z^p - c) ⊆ f⁻¹(0)` (`f_eq`, `dvd_f`); `0` is fixed (`f_eval_zero`); every finite critical
point (in any field over `K`) maps to `0` and stays there (`iterate_critical`); `z^p - c` is
irreducible (`irreducible_X_pow_sub_c`), and the point `V(z^p - c)` has residue field
`K[z]/(z^p - c)` whose coordinate `t` satisfies `t^p = c`, `f(t) = 0` (`root_mem_fibre`).
Ramification of `K(c^{1/p})` at every prime of `𝔽_p[c]` is the result of the previous section
(`NonnormalCharP.not_isUnramifiedIn`, `NonnormalCharP.mem_of_isUnramifiedOutside`).

Not formalized: `ℙ¹_K` and the point `∞` (only the degree `p + 1 ≥ 2` of the polynomial is
recorded: `∞` is a totally ramified fixed point), PCF as a scheme statement, the `K`-algebra
isomorphism `K[z]/(z^p - c) ≅ Frac 𝔽_p[t]`, and `K(c^{1/p}) ⊆ K₁(0)` for `inverseImageField`. -/

namespace BridyCharP

open NonnormalCharP

variable (p : ℕ) [hp : Fact p.Prime]

/-- The polynomial map `f(z) = z^{p+1} - c z` on `𝔸¹_K ⊆ ℙ¹_K`, `K = 𝔽_p(c)`. -/
def f : (K p)[X] := X ^ (p + 1) - C (c p) * X

theorem natDegree_f : (f p).natDegree = p + 1 := by
  rw [f, natDegree_sub_eq_left_of_natDegree_lt] <;>
    simp [RatFunc.X_ne_zero, hp.out.pos]

/-- In characteristic `p`, `f' = z^p - c`, so the finite critical points are the roots
`c^{1/p}` of `z^p - c`. -/
theorem derivative_f : derivative (f p) = X ^ p - C (c p) := by
  simp [f]

/-- `f = z (z^p - c)`: the first preimage fibre over `0` contains `V(z^p - c)`. -/
theorem f_eq : f p = X * (X ^ p - C (c p)) := by
  rw [f]; ring

theorem dvd_f : X ^ p - C (c p) ∣ f p := ⟨X, by rw [f_eq]; ring⟩

/-- `0` is fixed. -/
theorem f_eval_zero : (f p).eval 0 = 0 := by simp [f]

/-- **PCF, finite part.** In any field `L ⊇ K`, every critical point `y` of `f` (root of `f'`) is
mapped to the fixed point `0`, so its forward orbit is `{y, 0}`. -/
theorem iterate_critical {L : Type*} [Field L] [Algebra (K p) L] {y : L}
    (hy : aeval y (derivative (f p)) = 0) (n : ℕ) (hn : 1 ≤ n) :
    (fun z ↦ aeval z (f p))^[n] y = 0 := by
  have h1 : aeval y (f p) = 0 := by
    rw [derivative_f] at hy
    rw [f_eq, map_mul, hy, mul_zero]
  have h0 : aeval (0 : L) (f p) = 0 := by simp [f]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply, h1]
  exact Function.iterate_fixed h0 m

/-- `c` is not a `p`-th power in `K`, so `z^p - c` is irreducible and `V(z^p - c)` is a single
closed point with residue field `K[z]/(z^p - c) = K(c^{1/p})`. -/
theorem irreducible_X_pow_sub_c : Irreducible (X ^ p - C (c p)) :=
  X_pow_sub_C_irreducible_of_prime hp.out (pow_ne_X hp.out.one_lt.ne')

instance : Fact (Irreducible (X ^ p - C (c p))) := ⟨irreducible_X_pow_sub_c p⟩

/-- The residue field `K(c^{1/p})` of the point `V(z^p - c)` of the fibre `f⁻¹(0)`: its
coordinate `t` satisfies `t^p = c` and `f(t) = 0`. -/
theorem root_mem_fibre :
    (AdjoinRoot.root (X ^ p - C (c p))) ^ p = AdjoinRoot.of _ (c p) ∧
      aeval (AdjoinRoot.root (X ^ p - C (c p))) (f p) = 0 := by
  have hg : aeval (AdjoinRoot.root (X ^ p - C (c p))) (X ^ p - C (c p)) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  refine ⟨?_, by rw [f_eq, map_mul, hg, mul_zero]⟩
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hg
  rw [hg, AdjoinRoot.algebraMap_eq]

end BridyCharP

/-! ### Example `ex:disconnected`: `φ(u, v) = (u², v²)` on `𝔸²`

Formalized: for any field `F` and `t ∈ F`, `F[u, v]/(u² - t, v² - t)` is ring-isomorphic to the
tower `L[v]/(v² - t)`, `L = F[u]/(u² - t)` (`fibreEquivTower`); if `2 ≠ 0` and `t ≠ 0` the tower
is `L × L` (`splitEquiv`); for `F = K(t)`, `char K = 0`, this gives
`K(t)[u, v]/(u² - t, v² - t) ≃+* K(t)(√t) × K(t)(√t)` (`fibreEquivProd`), with `L` a field
(`irreducible_X_sq_sub_t`, `isField_L`). PCF in coordinates: the Jacobian determinant is `4uv`
(`jacobian_det`) and the axes are totally invariant on points (`axis_preimage`).

Not formalized: the isomorphisms are ring isomorphisms, not stated as `K(t)`-algebra
isomorphisms; the identification of this algebra with the generic fibre of
`X ×_{φ,X} V → V`; and PCF as a scheme statement on `𝔸²` (the projective analogue is
`Pcf.Examples.CharZeroPaperSquaringBranch.squaringMap_isPCF`, not imported here). -/

namespace Disconnected

section Split

variable {F : Type*} [Field F] (t : F)

/-- `L = F[u]/(u² - t)`. -/
abbrev L := AdjoinRoot (X ^ 2 - C t)

/-- `s = √t ∈ L`. -/
abbrev s : L t := AdjoinRoot.root (X ^ 2 - C t)

theorem s_sq : s t ^ 2 = AdjoinRoot.of _ t := by
  have hg : aeval (s t) (X ^ 2 - C t) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hg
  rw [hg, AdjoinRoot.algebraMap_eq]

theorem isCoprime_span (h2 : (2 : F) ≠ 0) (ht : t ≠ 0) :
    IsCoprime (Ideal.span {(X - C (s t) : (L t)[X])}) (Ideal.span {X - C (-s t)}) := by
  have hunit : IsUnit (2 * s t) := by
    have h2' : IsUnit (2 : L t) := by
      have := (Ne.isUnit h2).map (AdjoinRoot.of (X ^ 2 - C t))
      rwa [map_ofNat] at this
    have hs : IsUnit (s t) := by
      have : IsUnit (s t ^ 2) := by
        rw [s_sq]; exact (Ne.isUnit ht).map (AdjoinRoot.of (X ^ 2 - C t))
      exact isUnit_pow_iff (by norm_num) |>.mp this
    exact h2'.mul hs
  rw [Ideal.isCoprime_span_singleton_iff]
  obtain ⟨w, hw⟩ := hunit
  refine ⟨-C (↑w⁻¹ : L t), C (↑w⁻¹ : L t), ?_⟩
  have : (C (↑w⁻¹ : L t)) * C (↑w : L t) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
  rw [← this, hw, C_mul, C_ofNat, C_neg]
  ring

theorem span_eq_inf :
    Ideal.span {(X ^ 2 - C (AdjoinRoot.of _ t) : (L t)[X])} =
      Ideal.span {X - C (s t)} * Ideal.span {X - C (-s t)} := by
  rw [Ideal.span_singleton_mul_span_singleton, ← s_sq, C_pow]
  congr 2
  rw [C_neg]
  ring

/-- **Splitting of the fibre algebra.** If `2 ≠ 0` and `t ≠ 0` in `F`, then
`F[u, v]/(u² - t, v² - t)`, presented as the tower `L[v]/(v² - t)` with `L = F[u]/(u² - t)`,
is isomorphic to `L × L` via `v ↦ (√t, -√t)`. -/
def splitEquiv (h2 : (2 : F) ≠ 0) (ht : t ≠ 0) :
    AdjoinRoot (X ^ 2 - C (AdjoinRoot.of (X ^ 2 - C t) t)) ≃+* L t × L t :=
  (Ideal.quotEquivOfEq ((span_eq_inf t).trans (Ideal.mul_eq_inf_of_coprime
    (Ideal.isCoprime_iff_sup_eq.mp (isCoprime_span t h2 ht))))).trans <|
    (Ideal.quotientInfEquivQuotientProd _ _ (isCoprime_span t h2 ht)).trans <|
    RingEquiv.prodCongr (quotientSpanXSubCAlgEquiv (s t)).toRingEquiv
      (quotientSpanXSubCAlgEquiv (-s t)).toRingEquiv

end Split

section Presentation

variable {F : Type*} [Field F] (t : F)

/-- The ideal `(u² - t, v² - t)` of `F[u, v]`. -/
def fibreIdeal : Ideal (MvPolynomial (Fin 2) F) :=
  Ideal.span {MvPolynomial.X 0 ^ 2 - MvPolynomial.C t, MvPolynomial.X 1 ^ 2 - MvPolynomial.C t}

/-- The fibre algebra `F[u, v]/(u² - t, v² - t)`. -/
abbrev FibreAlg := MvPolynomial (Fin 2) F ⧸ fibreIdeal t

/-- The tower `L[v]/(v² - t)`, `L = F[u]/(u² - t)`. -/
abbrev Tower := AdjoinRoot (X ^ 2 - C (AdjoinRoot.of (X ^ 2 - C t) t))

theorem root_sq {R : Type*} [CommRing R] (a : R) :
    AdjoinRoot.root (X ^ 2 - C a) ^ 2 = AdjoinRoot.of _ a := by
  have hg : aeval (AdjoinRoot.root (X ^ 2 - C a)) (X ^ 2 - C a) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hg
  rw [hg, AdjoinRoot.algebraMap_eq]

theorem algebraMap_fibre (a : F) :
    algebraMap F (FibreAlg t) a = Ideal.Quotient.mk _ (MvPolynomial.C a) := by
  rw [IsScalarTower.algebraMap_apply F (MvPolynomial (Fin 2) F) (FibreAlg t),
    Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq]

theorem mk_X_sq (i : Fin 2) :
    Ideal.Quotient.mk (fibreIdeal t) (MvPolynomial.X i) ^ 2 =
      algebraMap F (FibreAlg t) t := by
  rw [← map_pow, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin 2) F) (FibreAlg t),
    Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq, ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.subset_span
  fin_cases i <;> simp

/-- `F[u, v]/(u² - t, v² - t) → L[v]/(v² - t)`, `u ↦ √t ∈ L`, `v ↦ v`. -/
def toTower : FibreAlg t →+* Tower t :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom ((AdjoinRoot.of _).comp (AdjoinRoot.of _))
      ![AdjoinRoot.of _ (s t), AdjoinRoot.root _]) (by
    intro a ha
    rw [← RingHom.mem_ker]
    refine (Ideal.span_le.mpr ?_) ha
    rintro _ (rfl | rfl)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_zero]
      rw [← map_pow, s, root_sq, sub_self]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [root_sq, sub_self])

/-- The map `L = F[u]/(u² - t) → F[u, v]/(u² - t, v² - t)`. -/
def fromL : L t →+* FibreAlg t :=
  AdjoinRoot.lift (algebraMap F (FibreAlg t)) (Ideal.Quotient.mk _ (MvPolynomial.X 0)) (by
    simp [mk_X_sq])

/-- `L[v]/(v² - t) → F[u, v]/(u² - t, v² - t)`. -/
def fromTower : Tower t →+* FibreAlg t :=
  AdjoinRoot.lift (fromL t) (Ideal.Quotient.mk _ (MvPolynomial.X 1)) (by
    simp [mk_X_sq, fromL, AdjoinRoot.lift_of])

theorem adjoinRoot_ringHom_ext {R S : Type*} [CommRing R] [Semiring S] {f : R[X]}
    {φ ψ : AdjoinRoot f →+* S} (hC : ∀ a, φ (AdjoinRoot.of f a) = ψ (AdjoinRoot.of f a))
    (hX : φ (AdjoinRoot.root f) = ψ (AdjoinRoot.root f)) : φ = ψ := by
  have h : φ.comp (AdjoinRoot.mk f) = ψ.comp (AdjoinRoot.mk f) :=
    Polynomial.ringHom_ext (fun a ↦ by simpa using hC a) (by simpa using hX)
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  exact congrArg (fun g : (R[X] →+* S) ↦ g P) h

theorem toTower_comp_fromL :
    (toTower t).comp (fromL t) = AdjoinRoot.of (X ^ 2 - C (AdjoinRoot.of (X ^ 2 - C t) t)) := by
  apply adjoinRoot_ringHom_ext
  · intro a
    simp [toTower, fromL, AdjoinRoot.lift_of, algebraMap_fibre]
  · simp [toTower, fromL, AdjoinRoot.lift_root]

/-- **The fibre algebra is the tower**: `F[u, v]/(u² - t, v² - t) ≃ L[v]/(v² - t)`. -/
def fibreEquivTower : FibreAlg t ≃+* Tower t :=
  RingEquiv.ofRingHom (toTower t) (fromTower t)
    (by
      apply adjoinRoot_ringHom_ext
      · intro a
        have := congrArg (fun g : (L t →+* Tower t) ↦ g a) (toTower_comp_fromL t)
        simpa [fromTower, AdjoinRoot.lift_of] using this
      · simp [toTower, fromTower, AdjoinRoot.lift_root])
    (by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [toTower, fromTower, fromL, AdjoinRoot.lift_of, algebraMap_fibre]
      · intro i
        fin_cases i <;> simp [toTower, fromTower, fromL, AdjoinRoot.lift_root, AdjoinRoot.lift_of])

end Presentation

section CharZero

variable (K : Type*) [Field K]

/-- **Example `ex:disconnected`, fibre algebra.** Over `K(t)`, `char K = 0`:
`K(t)[u, v]/(u² - t, v² - t) ≃ K(t)(√t) × K(t)(√t)`. -/
def fibreEquivProd [CharZero K] :
    FibreAlg (RatFunc.X : RatFunc K) ≃+* L (RatFunc.X : RatFunc K) × L (RatFunc.X : RatFunc K) :=
  (fibreEquivTower _).trans (splitEquiv _ two_ne_zero RatFunc.X_ne_zero)

theorem irreducible_X_sq_sub_t : Irreducible (X ^ 2 - C (RatFunc.X : RatFunc K)) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two (pow_ne_X (by norm_num))

instance : Fact (Irreducible (X ^ 2 - C (RatFunc.X : RatFunc K))) := ⟨irreducible_X_sq_sub_t K⟩

/-- Each factor `L = K(t)[u]/(u² - t)` is the field `K(t)(√t)`, so the fibre algebra is a product
of two fields: the pullback of the diagonal is disconnected over `K(t)`. -/
theorem isField_L : IsField (L (RatFunc.X : RatFunc K)) := Field.toIsField _

end CharZero

section PCF

variable {K : Type*} [Field K]

/-- The Jacobian determinant of `φ(u, v) = (u², v²)` is `4uv`: the critical locus is the union of
the two coordinate axes. -/
theorem jacobian_det :
    MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) K) *
          MvPolynomial.pderiv 1 (MvPolynomial.X 1 ^ 2) -
        MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) K) *
          MvPolynomial.pderiv 0 (MvPolynomial.X 1 ^ 2) =
      4 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [MvPolynomial.pderiv_X]
  ring

/-- The coordinate axes are totally invariant: `φ⁻¹{u = 0} = {u = 0}`, `φ⁻¹{v = 0} = {v = 0}`,
so the branch locus is fixed and `φ` is PCF (on `K`-points of `𝔸²`). -/
theorem axis_preimage (i : Fin 2) (x : Fin 2 → K) : (x i) ^ 2 = 0 ↔ x i = 0 := by
  simp

end PCF

end Disconnected

end

end PreimageFields.Examples
