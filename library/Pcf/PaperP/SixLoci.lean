/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.BranchZero
public import Pcf.Examples.PaperP.AffineLociBridge
public import Pcf.Examples.PaperP.QuadricConeEtaleCharts
public import Pcf.Bounding.Divisors
public import Pcf.PaperP.SixLociRings

/-!
# All six loci differ (`paper-p.tex`, Example `ex:six-loci`)

`latex/paper-p.tex`, Example `ex:six-loci` (working copy of 2026-11-11), with Definitions
`def:branch-loci` and `def:crit-unnormalized`. Over a field `k` of characteristic zero,
`g = g₁ × g₂ × g₃ : 𝔸⁴ → B = C × N × W` with `g₁ : t ↦ (t², t³)` onto the cusp,
`g₂ : s ↦ (s² - 1, s³ - s)` onto the node and `g₃ : (u, v) ↦ (u², uv, v²)` onto the cone.

## Representation (read this first)

* `𝔸⁴ = Spec k[t,s,u,v]` (`Src k`). The coordinate ring of `B` is modelled as the subalgebra
  `Base k = k[t², t³, s² - 1, s³ - s, u², uv, v²] ⊆ k[t,s,u,v]`, i.e. as the **image** of
  `g^* : 𝒪(C × N × W) → k[t,s,u,v]`; `g = gMap k` is `Spec` of the inclusion. The
  identification with the displayed rings is proved in `Pcf.PaperP.SixLociRings`:
  `presEquiv : ProdCoord k ≃ₐ[k] Base k`, where `ProdCoord k` is
  `k[x,y]/(y²-x³) ⊗ k[x',y']/(y'²-x'²(x'+1)) ⊗ k[p,q,r]/(pr-q²)` and `presEquiv` is `g^*`
  (`presEquiv_apply`; injectivity `gPres_injective`, image `gPres_range`).
* The normalization is the one given in the example: `B^ν = 𝔸¹ × 𝔸¹ × W` with coordinate ring
  `Norm k = k[t, s, u², uv, v²]`, `ν_B = nuMap k` (inclusion `Base ⊆ Norm`) and
  `g̃ = liftMap k` (inclusion `Norm ⊆ k[t,s,u,v]`), with `g̃ ≫ ν_B = g` (`liftMap_comp_nuMap`).
  That `Norm k` *is* the normalization of `Base k` is proved in `Pcf.PaperP.SixLociRings`:
  `norm_isFractionRing : IsFractionRing (Base k) (FractionRing (Norm k))` (birational) and
  `norm_isIntegralClosure : IsIntegralClosure (Norm k) (Base k) (FractionRing (Norm k))`
  (`Norm k` is integral over `Base k` and integrally closed); `ν_B`, `g̃` are the `Spec` maps of
  the inclusions `Base k ⊆ Norm k ⊆ k[t,s,u,v]`.
* The six loci (`Set (Spec 𝒪(B))`, all from the repository's full-locus definitions):
  `branch0 = Branch₀(g) = schemeBranchZeroFull g`, `branch1 = Branch₁(g) = schemeBranchOneFull g`,
  `branch0Div`, `branch1Div` = the union of the divisors `closure {E}` (coheight-one `E`)
  contained in `Branchᵢ(g)` (`divisorsIn`), `branch0Nu = ν_B(Branch₀(g̃))`, and
  `branchNormalized = ν_B(Branch₀^div(g̃))`, which is `Branch(g)` by the identity stated after
  `def:branch-loci` (the valuative definition `def:crit-branch` itself is not used; this is
  the one remaining representation gap).

## What is proved

The loci are computed at the three generic points `pC` of `{c} × N × W`, `pN` of `C × {n} × W`
and `pO` of `C × N × {o}` (`table`), and `Branch(g) = ∅`:

| locus | `pC` | `pN` | `pO` |
|---|---|---|---|
| `Branch` | — | — | — (empty) |
| `Branch₀^ν` | ∉ | ∉ | ∈ |
| `Branch₀^div` | ∈ | ∉ | ∉ |
| `Branch₁^div` | ∈ | ∈ | ∉ |
| `Branch₀` | ∈ | ∉ | ∈ |
| `Branch₁` | ∈ | ∈ | ∈ |

consistent with the table of the example; hence `six_loci_pairwise_ne`: all fifteen pairs differ.
The full loci are *not* computed as sets (e.g. `Branch₀ = {c} × N × W ∪ C × N × {o}` is not
stated); only the memberships above, plus the bounds actually used:
`Supp Ω_g ⊆ {t = 0} ∪ {u = v = 0}` (`support_base`), `Supp Ω_{g̃} ⊆ {u = v = 0}`
(`support_norm`), `g` étale off `{t = 0} ∪ {s = ±1} ∪ {u = v = 0}` (`isEtaleAt_of`, via an
explicit standard étale presentation `T² - w²` on `D(t²(s²-1)w²)`, `w ∈ {u, v}`), and `g` not
étale at the generic point of `{s = 1}` (`not_isEtaleAt_xN`, equational criterion for flatness).

Not imported by `Pcf.lean` (2026-11-10 Lean loop). Build with `lake build Pcf.PaperP.SixLoci`.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace Pcf.PaperP.SixLoci

variable (k : Type u) [Field k]

/-- `g = g₁ × g₂ × g₃ : 𝔸⁴ → B`. -/
noncomputable abbrev gMap : Spec (.of (Src k)) ⟶ Spec (.of (Base k)) :=
  Examples.PaperP.AffineLociBridge.specMap (Base k) (Src k)

/-- The normalization `ν_B = g₁ × g₂ × id : 𝔸¹ × 𝔸¹ × W → B`. -/
noncomputable abbrev nuMap : Spec (.of (Norm k)) ⟶ Spec (.of (Base k)) :=
  Examples.PaperP.AffineLociBridge.specMap (Base k) (Norm k)

/-- The lift `g̃ = id × id × g₃ : 𝔸⁴ → B^ν`. -/
noncomputable abbrev liftMap : Spec (.of (Src k)) ⟶ Spec (.of (Norm k)) :=
  Examples.PaperP.AffineLociBridge.specMap (Norm k) (Src k)

theorem liftMap_comp_nuMap : liftMap k ≫ nuMap k = gMap k := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, algebraMap_comp_norm]

theorem liftMap_nuMap_apply (x : Spec (.of (Src k))) :
    nuMap k (liftMap k x) = gMap k x := by
  rw [← Scheme.Hom.comp_apply, liftMap_comp_nuMap]

/-! ### Substitutions and the witness primes -/

/-- If `X i - e i ∈ I` for all `i`, then `f - f(e) ∈ I`. -/
theorem sub_aeval_mem {I : Ideal (Src k)} (e : Fin 4 → Src k) (he : ∀ i, X i - e i ∈ I)
    (f : Src k) : f - aeval e f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add]
    convert add_mem hp hq using 1
    ring
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    have : p * X i - aeval e p * e i = (p - aeval e p) * X i + aeval e p * (X i - e i) := by
      ring
    rw [this]
    exact add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (he i))

/-- The prime `ker (f ↦ f(e))` of `k[t,s,u,v]`. -/
noncomputable def kerPt (e : Fin 4 → Src k) : PrimeSpectrum (Src k) :=
  ⟨RingHom.ker (aeval e : Src k →ₐ[k] Src k).toRingHom, RingHom.ker_isPrime _⟩

theorem mem_kerPt (e : Fin 4 → Src k) (f : Src k) :
    f ∈ (kerPt k e).asIdeal ↔ aeval e f = 0 := Iff.rfl

/-- `t = 0`. -/
noncomputable abbrev eC : Fin 4 → Src k := Function.update X 0 (C 0)
/-- `s = 1`. -/
noncomputable abbrev eN : Fin 4 → Src k := Function.update X 1 (C 1)
/-- `s = -1`. -/
noncomputable abbrev eN' : Fin 4 → Src k := Function.update X 1 (C (-1))
/-- `u = 0`. -/
noncomputable abbrev eU : Fin 4 → Src k := Function.update X 2 (C 0)
/-- `u = v = 0`. -/
noncomputable abbrev eO : Fin 4 → Src k := ![X 0, X 1, 0, 0]

/-- The source prime `{t = 0}`. -/
noncomputable abbrev xC : PrimeSpectrum (Src k) := kerPt k (eC k)
/-- The source prime `{s = 1}`. -/
noncomputable abbrev xN : PrimeSpectrum (Src k) := kerPt k (eN k)
/-- The source prime `{u = v = 0}`. -/
noncomputable abbrev xO : PrimeSpectrum (Src k) := kerPt k (eO k)

/-- The generic point of `{c} × N × W`. -/
noncomputable abbrev pC : Spec (.of (Base k)) := gMap k (xC k)
/-- The generic point of `C × {n} × W`. -/
noncomputable abbrev pN : Spec (.of (Base k)) := gMap k (xN k)
/-- The generic point of `C × N × {o}`. -/
noncomputable abbrev pO : Spec (.of (Base k)) := gMap k (xO k)

theorem kerPt_update (i : Fin 4) (c : k) :
    (kerPt k (Function.update X i (C c))).asIdeal = Ideal.span {X i - C c} := by
  apply le_antisymm
  · intro f hf
    have h := sub_aeval_mem k (I := Ideal.span {X i - C c}) (Function.update X i (C c))
      (fun j ↦ by
        by_cases hj : j = i
        · subst hj
          simp
        · simp [Function.update_of_ne hj]) f
    rwa [(mem_kerPt k _ f).mp hf, sub_zero] at h
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [mem_kerPt]

theorem X_sub_C_not_isUnit (i : Fin 4) (c : k) : ¬ IsUnit (X i - C c : Src k) := by
  intro h
  have hmem : (X i - C c : Src k) ∈ (kerPt k (Function.update X i (C c))).asIdeal := by
    rw [kerPt_update]
    exact Ideal.mem_span_singleton_self _
  exact (kerPt k _).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem h)

theorem X_sub_C_ne_zero (i : Fin 4) (c : k) : (X i - C c : Src k) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ ↦ c + 1) h
  simp at this

theorem height_kerPt_update (i : Fin 4) (c : k) :
    (kerPt k (Function.update X i (C c))).asIdeal.height = 1 := by
  rw [kerPt_update]
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero k i c)) (X_sub_C_not_isUnit k i c)

/-- A prime containing `u` and `v` has height at least two. -/
theorem two_le_height_of_mem (x : Ideal (Src k)) [x.IsPrime] (hu : uX k ∈ x) (hv : vX k ∈ x) :
    2 ≤ x.height := by
  let y := (kerPt k (eU k)).asIdeal
  have hy : y = Ideal.span {X 2 - C 0} := kerPt_update k 2 0
  have h0 : (⊥ : Ideal (Src k)) < y := by
    refine bot_lt_iff_ne_bot.mpr fun h ↦ X_sub_C_ne_zero k 2 0 ?_
    have : (X 2 - C 0 : Src k) ∈ y := hy ▸ Ideal.mem_span_singleton_self _
    rw [h] at this
    exact this
  have h1 : y < x := by
    refine lt_of_le_of_ne ?_ fun h ↦ ?_
    · rw [hy, Ideal.span_le, Set.singleton_subset_iff, map_zero, sub_zero]
      exact hu
    · rw [← h] at hv
      have : aeval (eU k) (X 3) = 0 := hv
      simp at this
  have a := Ideal.height_add_one_le_of_lt_of_isPrime h0
  have b := Ideal.height_add_one_le_of_lt_of_isPrime h1
  calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ (⊥ : Ideal (Src k)).height + 1 + 1 := by gcongr; exact zero_le
    _ ≤ y.height + 1 := by gcongr
    _ ≤ x.height := b

/-! ### Finiteness of `g` and of `g̃` -/

theorem baseGens_finite : (baseGens k).Finite := by
  simp only [baseGens]
  exact Set.toFinite _

theorem normGens_finite : (normGens k).Finite := by
  simp only [normGens]
  exact Set.toFinite _

instance : Algebra.FiniteType k (Base k) := by
  rw [Base_def]; exact Algebra.FiniteType.adjoin_of_finite (baseGens_finite k)

instance : Algebra.FiniteType k (Norm k) := by
  rw [Norm_def]; exact Algebra.FiniteType.adjoin_of_finite (normGens_finite k)

instance : Algebra.FiniteType (Base k) (Src k) :=
  Algebra.FiniteType.of_restrictScalars_finiteType k (Base k) (Src k)

instance : Algebra.FiniteType (Norm k) (Src k) :=
  Algebra.FiniteType.of_restrictScalars_finiteType k (Norm k) (Src k)

instance : Module.Finite (Base k) (Src k) := Algebra.IsIntegral.finite

instance : Module.Finite (Norm k) (Src k) := Algebra.IsIntegral.finite

instance : IsFinite (gMap k) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

instance : IsFinite (liftMap k) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- Heights are preserved by `g` (Noether normalization;
`Pcf.height_under_eq_of_finite_of_finiteType`). -/
theorem height_gMap (x : PrimeSpectrum (Src k)) :
    (x.asIdeal.under (Base k)).height = x.asIdeal.height :=
  Pcf.height_under_eq_of_finite_of_finiteType k (R := Base k) (S := Src k) x.asIdeal

theorem height_liftMap (x : PrimeSpectrum (Src k)) :
    (x.asIdeal.under (Norm k)).height = x.asIdeal.height :=
  Pcf.height_under_eq_of_finite_of_finiteType k (R := Norm k) (S := Src k) x.asIdeal

theorem coheight_eq_height {A : CommRingCat.{u}} (y : Spec A) :
    Order.coheight y = y.asIdeal.height :=
  (AlgebraicGeometry.idealHeight_eq_coheight A y).symm

theorem coheight_pC : Order.coheight (pC k) = 1 := by
  rw [coheight_eq_height]
  exact (height_gMap k (xC k)).trans (height_kerPt_update k 0 0)

theorem coheight_pN : Order.coheight (pN k) = 1 := by
  rw [coheight_eq_height]
  exact (height_gMap k (xN k)).trans (height_kerPt_update k 1 1)

/-! ### `Supp Ω` for affine maps -/

section Bridge

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem stalk_formallyUnramified_iff (q : PrimeSpectrum S) :
    ((Examples.PaperP.AffineLociBridge.specMap R S).stalkMap q).hom.FormallyUnramified ↔
      Algebra.IsUnramifiedAt R q.asIdeal := by
  let p := PrimeSpectrum.comap (algebraMap R S) q
  have hlies : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  trans (Localization.localRingHom p.asIdeal q.asIdeal (algebraMap R S) rfl).FormallyUnramified
  · exact RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
      (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R S)) q)
  · change Algebra.FormallyUnramified (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal) ↔ Algebra.FormallyUnramified R _
    constructor
    · intro h
      have : Algebra.FormallyUnramified R (Localization.AtPrime p.asIdeal) :=
        .of_isLocalization p.asIdeal.primeCompl
      exact .comp R (Localization.AtPrime p.asIdeal) _
    · intro h
      exact .of_restrictScalars R _ _

/-- For an affine map `Spec S → Spec R`, `Crit₀ = Supp Ω_{S/R}` is the module-theoretic
support of `Ω[S⁄R]`. -/
theorem mem_crit0_specMap_iff (q : PrimeSpectrum S) :
    (show Spec (.of S) from q) ∈
        schemeCriticalZeroFull (Examples.PaperP.AffineLociBridge.specMap R S) ↔
      q ∈ Module.support S Ω[S⁄R] := by
  rw [schemeCriticalZeroFull, Pcf.mem_schemeDifferentialSupport_iff,
    Pcf.SchemeStalkNotFormallyUnramifiedAt, ← Set.notMem_compl_iff,
    ← Algebra.unramifiedLocus_eq_compl_support, not_iff_not]
  exact stalk_formallyUnramified_iff q

end Bridge

section Differentials

variable (A : Subalgebra k (Src k))

theorem pderiv_mem_adjoin (gens : Set (Src k)) (i : Fin 4) (I : Ideal (Src k))
    (h : ∀ f ∈ gens, pderiv i f ∈ I) : ∀ a ∈ Algebra.adjoin k gens, pderiv i a ∈ I := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem f hf => exact h f hf
  | algebraMap r => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ ha)

/-- `f ↦ ∂f/∂Xᵢ mod I`, an `A`-derivation when every element of `A` has `∂/∂Xᵢ` in `I`. -/
def quotDer (I : Ideal (Src k)) (i : Fin 4) (h : ∀ a ∈ A, pderiv i a ∈ I) :
    Derivation A (Src k) (Src k ⧸ I) where
  toFun f := Ideal.Quotient.mk I (pderiv i f)
  map_add' f g := by simp
  map_smul' r f := by
    change Ideal.Quotient.mk I (pderiv i ((r : Src k) * f)) =
      Ideal.Quotient.mk I ((r : Src k) * pderiv i f)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left _ (h r r.2)), add_zero]
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change Ideal.Quotient.mk I (pderiv i (a * b)) =
      Ideal.Quotient.mk I (a * pderiv i b) + Ideal.Quotient.mk I (b * pderiv i a)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add]

/-- If every element of `A` has `∂/∂Xᵢ` in the prime `x`, then `x ∈ Supp Ω[S⁄A]`
(the derivation `∂/∂Xᵢ mod x` is nonzero on `dXᵢ`). -/
theorem mem_support_of_pderiv (x : PrimeSpectrum (Src k)) (i : Fin 4)
    (h : ∀ a ∈ A, pderiv i a ∈ x.asIdeal) :
    x ∈ Module.support (Src k) Ω[Src k⁄A] := by
  rw [Module.mem_support_iff_exists_annihilator]
  refine ⟨KaehlerDifferential.D A (Src k) (X i), fun r hr ↦ ?_⟩
  rw [Submodule.mem_annihilator_span_singleton] at hr
  have := congrArg (quotDer k A x.asIdeal i h).liftKaehlerDifferential hr
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero] at this
  change r • Ideal.Quotient.mk x.asIdeal (pderiv i (X i)) = 0 at this
  rw [pderiv_X_self, Algebra.smul_def, map_one, mul_one, Ideal.Quotient.algebraMap_eq] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

/-- If each `dXᵢ` is killed by an element outside `x`, then `x ∉ Supp Ω[S⁄A]`. -/
theorem not_mem_support_of_forall (x : PrimeSpectrum (Src k))
    (h : ∀ i, ∃ r ∉ x.asIdeal, r • KaehlerDifferential.D A (Src k) (X i) = 0) :
    x ∉ Module.support (Src k) Ω[Src k⁄A] := by
  rw [Module.notMem_support_iff']
  let P : Ω[Src k⁄A] → Prop := fun m ↦ ∃ r ∉ x.asIdeal, r • m = 0
  have h0 : P 0 := ⟨1, x.isPrime.one_notMem, smul_zero _⟩
  have hadd : ∀ m n, P m → P n → P (m + n) := by
    rintro m n ⟨r, hr, hrm⟩ ⟨s, hs, hsn⟩
    refine ⟨r * s, fun h ↦ (x.isPrime.mem_or_mem h).elim hr hs, ?_⟩
    simp only [smul_add, mul_smul, hsn, smul_zero, add_zero]
    rw [smul_comm, hrm, smul_zero]
  have hsmul : ∀ (a : Src k) m, P m → P (a • m) := by
    rintro a m ⟨r, hr, hrm⟩
    exact ⟨r, hr, by rw [smul_comm, hrm, smul_zero]⟩
  have hD : ∀ f, P (KaehlerDifferential.D A (Src k) f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have : (C a : Src k) = algebraMap A (Src k) (algebraMap k A a) := rfl
      rw [this, Derivation.map_algebraMap]
      exact h0
    | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
    | mul_X p i hp =>
      rw [Derivation.leibniz]
      exact hadd _ _ (hsmul _ _ (h i)) (hsmul _ _ hp)
  intro m
  have hm : m ∈ Submodule.span (Src k) (Set.range (KaehlerDifferential.D A (Src k))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨f, rfl⟩ := hm
    exact hD f
  | zero => exact h0
  | add m n _ _ hm hn => exact hadd _ _ hm hn
  | smul a m _ hm => exact hsmul _ _ hm

variable {k A}

theorem D_eq_zero_of_mem {f : Src k} (hf : f ∈ A) : KaehlerDifferential.D A (Src k) f = 0 := by
  simpa using (KaehlerDifferential.D A (Src k)).map_algebraMap ⟨f, hf⟩

theorem two_ne_mem (x : PrimeSpectrum (Src k)) [CharZero k] : (2 : Src k) ∉ x.asIdeal := by
  intro h
  have hu : IsUnit (2 : Src k) := by
    rw [← map_ofNat C 2]
    exact (isUnit_iff_ne_zero.mpr two_ne_zero).map C
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

/-- `2f · df = d(f²) = 0` when `f² ∈ A`. -/
theorem two_mul_smul_D {f : Src k} (hf : f ^ 2 ∈ A) :
    (2 * f) • KaehlerDifferential.D A (Src k) f = 0 := by
  have h := D_eq_zero_of_mem (A := A) hf
  rw [pow_two, Derivation.leibniz] at h
  rw [two_mul, add_smul, h]

theorem mem_or_two_mul (x : PrimeSpectrum (Src k)) [CharZero k] {f : Src k}
    (hf : f ∉ x.asIdeal) : 2 * f ∉ x.asIdeal := fun h ↦
  (x.isPrime.mem_or_mem h).elim (two_ne_mem x) hf

theorem eq_zero_of_two_smul [CharZero k] {m : Ω[Src k⁄A]} (h : (2 : Src k) • m = 0) : m = 0 := by
  have hh : (C (1 / 2 : k) * 2 : Src k) = 1 := by
    rw [← map_ofNat C 2, ← C_mul]; norm_num
  have := congrArg (fun m : Ω[Src k⁄A] ↦ (C (1 / 2 : k) : Src k) • m) h
  simp only [smul_zero, ← mul_smul, hh, one_smul] at this
  exact this

/-- If `a², ab ∈ A` and `a ∉ x`, both `da` and `db` are killed by elements outside `x`. -/
theorem pair_killed [CharZero k] (x : PrimeSpectrum (Src k)) (a b : Src k) (ha2 : a ^ 2 ∈ A)
    (hab : a * b ∈ A) (ha : a ∉ x.asIdeal) :
    (∃ r ∉ x.asIdeal, r • KaehlerDifferential.D A (Src k) a = 0) ∧
      ∃ r ∉ x.asIdeal, r • KaehlerDifferential.D A (Src k) b = 0 := by
  have h1 := two_mul_smul_D (A := A) ha2
  refine ⟨⟨_, mem_or_two_mul x ha, h1⟩, a * a,
    fun h ↦ (x.isPrime.mem_or_mem h).elim ha ha, ?_⟩
  have h2 := D_eq_zero_of_mem (A := A) hab
  rw [Derivation.leibniz] at h2
  have h3 : a • KaehlerDifferential.D A (Src k) a = 0 := by
    apply eq_zero_of_two_smul
    rw [← mul_smul]
    exact h1
  rw [mul_smul, eq_neg_of_add_eq_zero_left h2, smul_neg, smul_comm, h3, smul_zero, neg_zero]

/-- `ds = 0` in `Ω[S⁄A]` when `s² - 1, s³ - s ∈ A` (the node factor is unramified). -/
theorem D_s_eq_zero [CharZero k] (h1 : sX k ^ 2 - 1 ∈ A) (h3 : sX k ^ 3 - sX k ∈ A) :
    KaehlerDifferential.D A (Src k) (sX k) = 0 := by
  have e1 := D_eq_zero_of_mem (A := A) h1
  have e3 := D_eq_zero_of_mem (A := A) h3
  rw [show sX k ^ 2 - 1 = sX k * sX k - 1 by ring, map_sub, Derivation.leibniz,
    Derivation.map_one_eq_zero, sub_zero] at e1
  rw [show sX k ^ 3 - sX k = sX k * sX k * sX k - sX k by ring, map_sub, Derivation.leibniz,
    Derivation.leibniz] at e3
  apply eq_zero_of_two_smul
  linear_combination (norm := module) (3 * sX k) • e1 - (2 : Src k) • e3

variable (k) in
/-- **`Supp Ω_g ⊆ {t = 0} ∪ {u = v = 0}`.** -/
theorem support_base [CharZero k] (x : PrimeSpectrum (Src k))
    (hx : x ∈ Module.support (Src k) Ω[Src k⁄Base k]) :
    tX k ∈ x.asIdeal ∨ (uX k ∈ x.asIdeal ∧ vX k ∈ x.asIdeal) := by
  by_contra h
  push Not at h
  obtain ⟨ht, huv⟩ := h
  have g : ∀ f ∈ baseGens k, f ∈ Base k := fun f hf ↦ gen_mem_base k hf
  have hpair : (∃ r ∉ x.asIdeal, r • KaehlerDifferential.D (Base k) (Src k) (uX k) = 0) ∧
      ∃ r ∉ x.asIdeal, r • KaehlerDifferential.D (Base k) (Src k) (vX k) = 0 := by
    by_cases hu : uX k ∈ x.asIdeal
    · obtain ⟨a, b⟩ := pair_killed (A := Base k) x (vX k) (uX k)
        (g _ (by simp [baseGens])) (by rw [mul_comm]; exact g _ (by simp [baseGens])) (huv hu)
      exact ⟨b, a⟩
    · exact pair_killed (A := Base k) x (uX k) (vX k)
        (g _ (by simp [baseGens])) (g _ (by simp [baseGens])) hu
  refine not_mem_support_of_forall k (Base k) x (fun i ↦ ?_) hx
  fin_cases i
  · exact ⟨_, mem_or_two_mul x ht, two_mul_smul_D (A := Base k) (g _ (by simp [baseGens]))⟩
  · refine ⟨1, x.isPrime.one_notMem, ?_⟩
    rw [one_smul]
    exact D_s_eq_zero (g _ (by simp [baseGens])) (g _ (by simp [baseGens]))
  · exact hpair.1
  · exact hpair.2

variable (k) in
/-- **`Supp Ω_{g̃} ⊆ {u = v = 0}`.** -/
theorem support_norm [CharZero k] (x : PrimeSpectrum (Src k))
    (hx : x ∈ Module.support (Src k) Ω[Src k⁄Norm k]) :
    uX k ∈ x.asIdeal ∧ vX k ∈ x.asIdeal := by
  by_contra h
  have g : ∀ f ∈ normGens k, f ∈ Norm k := fun f hf ↦ gen_mem_norm k hf
  have hpair : (∃ r ∉ x.asIdeal, r • KaehlerDifferential.D (Norm k) (Src k) (uX k) = 0) ∧
      ∃ r ∉ x.asIdeal, r • KaehlerDifferential.D (Norm k) (Src k) (vX k) = 0 := by
    by_cases hu : uX k ∈ x.asIdeal
    · obtain ⟨a, b⟩ := pair_killed (A := Norm k) x (vX k) (uX k)
        (g _ (by simp [normGens])) (by rw [mul_comm]; exact g _ (by simp [normGens]))
        (fun hv ↦ h ⟨hu, hv⟩)
      exact ⟨b, a⟩
    · exact pair_killed (A := Norm k) x (uX k) (vX k)
        (g _ (by simp [normGens])) (g _ (by simp [normGens])) hu
  refine not_mem_support_of_forall k (Norm k) x (fun i ↦ ?_) hx
  fin_cases i
  · refine ⟨1, x.isPrime.one_notMem, ?_⟩
    rw [one_smul]
    exact D_eq_zero_of_mem (g _ (by simp [normGens]))
  · refine ⟨1, x.isPrime.one_notMem, ?_⟩
    rw [one_smul]
    exact D_eq_zero_of_mem (g _ (by simp [normGens]))
  · exact hpair.1
  · exact hpair.2

end Differentials

/-! ### `g` is not étale over the node -/

/-- On `𝒪(B)`, the substitutions `s ↦ 1` and `s ↦ -1` agree (both branches of the node). -/
theorem aeval_eN_eq_eN' {b : Src k} (hb : b ∈ Base k) : aeval (eN k) b = aeval (eN' k) b := by
  have : Base k ≤ AlgHom.equalizer (aeval (eN k)) (aeval (eN' k)) := by
    rw [Base_def]
    refine Algebra.adjoin_le fun f hf ↦ ?_
    simp only [baseGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    change aeval (eN k) f = aeval (eN' k) f
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals ring
  exact this hb

variable [CharZero k]

/-- The syzygy `x'·a + y'·b = 0` forces `a` to vanish at `s = 1`: in `k[t,s,u,v]` it says
`a = -s b`, and `a, b` take the same values on the two branches `s = ±1`. -/
theorem syzygy_vanishes {a b : Src k} (ha : a ∈ Base k) (hb : b ∈ Base k)
    (h : (sX k ^ 2 - 1) * a + (sX k ^ 3 - sX k) * b = 0) : aeval (eN k) a = 0 := by
  have hne : (sX k ^ 2 - 1 : Src k) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval fun _ ↦ (0 : k)) h0
    simp at this
  have e : a = -(sX k * b) := by
    have : (sX k ^ 2 - 1) * (a + sX k * b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hne
    · linear_combination h0
  have e1 := congrArg (aeval (eN k)) e
  have e2 := congrArg (aeval (eN' k)) e
  simp only [map_neg, map_mul, aeval_X] at e1 e2
  simp only [Function.update_self, map_one, one_mul, map_neg, neg_mul, neg_neg] at e1 e2
  rw [← aeval_eN_eq_eN' k ha, ← aeval_eN_eq_eN' k hb] at e2
  have h2 : (2 : Src k) * aeval (eN k) a = 0 := by linear_combination e1 + e2
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact absurd h0 (by
      rw [← map_ofNat C 2]
      exact C_ne_zero.mpr two_ne_zero)
  · exact h0

instance : IsNoetherianRing (Base k) := Algebra.FiniteType.isNoetherianRing k (Base k)

instance : Algebra.FinitePresentation (Base k) (Src k) :=
  Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- **`g` is not étale at the generic point of `{s = 1}`** (the node factor is not flat):
the relation `x'·s - y' = 0` is not a trivial relation over `𝒪(B)` near `s = 1`. -/
theorem not_isEtaleAt_xN : ¬ Algebra.IsEtaleAt (Base k) (xN k).asIdeal := by
  intro hE
  obtain ⟨f, hf, hEt⟩ := Algebra.exists_etale_of_isEtaleAt (R := Base k) (xN k).asIdeal
  let M := Localization.Away f
  letI : Algebra (Base k) M := OreLocalization.instAlgebra
  letI : Module (Base k) M := Algebra.toModule
  letI : SMul (Base k) M := Algebra.toSMul
  haveI : Algebra.Smooth (Base k) M :=
    (Algebra.Etale.iff_formallyUnramified_and_smooth.mp hEt).2
  haveI : Module.Flat (Base k) M := Algebra.Smooth.flat _ _
  haveI : IsScalarTower (Base k) (Src k) M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let a : Base k := ⟨sX k ^ 2 - 1, gen_mem_base k (by simp [baseGens])⟩
  let b : Base k := ⟨sX k ^ 3 - sX k, gen_mem_base k (by simp [baseGens])⟩
  let sM : M := algebraMap (Src k) M (sX k)
  obtain ⟨n, c, w, hw, hs⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := Base k)
    (M := M) (f := ![a, b]) (x := ![sM, -1]) (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply (Base k) (Src k) M,
        IsScalarTower.algebraMap_apply (Base k) (Src k) M,
        show (-1 : M) = algebraMap (Src k) M (-1) by simp, ← map_mul, ← map_mul, ← map_add]
      convert map_zero (algebraMap (Src k) M)
      change (sX k ^ 2 - 1) * sX k + (sX k ^ 3 - sX k) * (-1) = 0
      ring)
  have hc : ∀ j, aeval (eN k) (c 0 j : Src k) = 0 := by
    intro j
    have := hs j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact syzygy_vanishes k (c 0 j).2 (c 1 j).2 (congrArg Subtype.val this)
  let K := FractionRing (Src k)
  let φ0 : Src k →+* K := (algebraMap (Src k) K).comp (aeval (eN k)).toRingHom
  have hunit : IsUnit (φ0 f) := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hf ?_
    have : aeval (eN k) f = 0 :=
      (IsFractionRing.injective (Src k) K) (by simpa [φ0] using h0)
    exact this
  let φ : M →+* K := IsLocalization.Away.lift f hunit
  have h0 := congrArg φ (hw 0)
  simp only [Matrix.cons_val_zero, map_sum] at h0
  have hφs : φ sM = 1 := by
    simp [φ, sM, φ0]
  rw [hφs] at h0
  refine one_ne_zero (h0.trans (Finset.sum_eq_zero fun j _ ↦ ?_))
  rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply (Base k) (Src k) M]
  simp only [φ, φ0, IsLocalization.Away.lift_eq, RingHom.coe_comp, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show aeval (eN k) ((algebraMap (Base k) (Src k)) (c 0 j)) = 0 from hc j, map_zero,
    zero_mul]

/-! ### `g` is étale away from `{t = 0} ∪ {s = ±1} ∪ {u = v = 0}` -/

section Chart

variable (cB : Base k)

/-- `𝒪(B)[1/c]`. -/
abbrev Rc : Type u := Localization.Away cB
/-- `k[t,s,u,v][1/c]`. -/
abbrev Sc : Type u := Localization.Away (algebraMap (Base k) (Src k) cB)

local instance (priority := high) instCommRingRc : CommRing (Rc k cB) :=
  inferInstanceAs (CommRing (Localization.Away cB))

local instance (priority := high) instCommRingSc : CommRing (Sc k cB) :=
  inferInstanceAs (CommRing (Localization.Away (algebraMap (Base k) (Src k) cB)))

/-- `𝒪(B)` acts on `k[t,s,u,v][1/c]` through the localization. -/
local instance (priority := high) : Algebra (Base k) (Sc k cB) := OreLocalization.instAlgebra

local instance (priority := high) instAlgRc : Algebra (Base k) (Rc k cB) :=
  OreLocalization.instAlgebra

local instance (priority := high) : SMul (Base k) (Rc k cB) := Algebra.toSMul

local instance (priority := high) : SMul (Base k) (Sc k cB) := Algebra.toSMul

/-- The localized map `𝒪(B)[1/c] → k[t,s,u,v][1/c]`. -/
def psi : Rc k cB →+* Sc k cB :=
  IsLocalization.Away.map (Rc k cB) (Sc k cB) (algebraMap (Base k) (Src k)) cB

instance : Algebra (Rc k cB) (Sc k cB) := (psi k cB).toAlgebra

theorem psi_injective : Function.Injective (psi k cB) :=
  (IsLocalization.Away.map_injective_iff (S := Rc k cB) (Sc k cB) (algebraMap (Base k) (Src k))
    cB).mpr fun b hb ↦ ⟨0, by rw [pow_zero, one_mul]; exact Subtype.ext hb⟩

theorem psi_algebraMap (b : Base k) : algebraMap (Rc k cB) (Sc k cB) (algebraMap (Base k) _ b) =
    algebraMap (Src k) (Sc k cB) b :=
  IsLocalization.map_eq (M := Submonoid.powers cB) (S := Rc k cB)
    (T := Submonoid.powers (algebraMap (Base k) (Src k) cB))
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩) b

instance : IsScalarTower (Base k) (Rc k cB) (Sc k cB) :=
  IsScalarTower.of_algebraMap_eq fun b ↦ (psi_algebraMap k cB b).symm


/-- **Étaleness on a chart.** Let `c = d·w²` in `𝒪(B)` with `w ∈ k[t,s,u,v]`, suppose every
coordinate satisfies `c·Xᵢ ∈ 𝒪(B) + 𝒪(B)·w`, and let `ι` be an involution fixing `𝒪(B)` with
`ι w = -w`. Then `𝒪(B)[1/c] → k[t,s,u,v][1/c]` is the standard étale algebra
`𝒪(B)[1/c][T]/(T² - w²)` (`w²` and `2` are units), so it is étale. -/
theorem formallyEtale_away (d wB : Base k) (w : Src k) (hc : cB = d * wB)
    (hw : (wB : Src k) = w ^ 2)
    (hgen : ∀ i, ∃ b0 b1 : Base k, (cB : Src k) * X i = (b0 : Src k) + (b1 : Src k) * w)
    (ι : Src k →ₐ[k] Src k) (hι : ∀ b ∈ Base k, ι b = b) (hιw : ι w = -w) :
    Algebra.FormallyEtale (Base k) (Sc k cB) := by
  let c : Src k := algebraMap (Base k) (Src k) cB
  let ψ := psi k cB
  have hψ := psi_algebraMap k cB
  haveI : Algebra.FormallyEtale (Base k) (Rc k cB) := .of_isLocalization (Submonoid.powers cB)
  suffices Algebra.Etale (Rc k cB) (Sc k cB) from
    Algebra.FormallyEtale.comp (Base k) (Rc k cB) (Sc k cB)
  have h2k : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr two_ne_zero
  have h2 : IsUnit (2 : (Rc k cB)) := by
    have := h2k.map (algebraMap k (Rc k cB))
    rwa [map_ofNat] at this
  have h2S : IsUnit (2 : (Sc k cB)) := by
    have := h2k.map (algebraMap k (Sc k cB))
    rwa [map_ofNat] at this
  have hwu : IsUnit (algebraMap (Base k) (Rc k cB) wB) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := (Rc k cB)) cB
    have e : algebraMap (Base k) (Rc k cB) cB =
        algebraMap (Base k) (Rc k cB) d * algebraMap (Base k) (Rc k cB) wB := by
      rw [← map_mul, ← hc]
    rw [e] at this
    exact isUnit_of_mul_isUnit_right this
  let a : (Rc k cB)ˣ := hwu.unit
  let sw : (Sc k cB) := algebraMap (Src k) (Sc k cB) w
  have hsq : sw ^ 2 = algebraMap (Rc k cB) (Sc k cB) (a : (Rc k cB)) := by
    rw [IsUnit.unit_spec, hψ, hw, map_pow]
  have hroot : sw * sw = (a : (Rc k cB)) • 1 + (0 : (Rc k cB)) • sw := by
    simp [Algebra.smul_def, ← hsq, pow_two]
  have hswu : IsUnit sw := (isUnit_pow_iff two_ne_zero).mp (hsq ▸ a.isUnit.map _)
  let L := QuadraticAlgebra.lift ⟨sw, hroot⟩
  -- surjectivity: `k[t,s,u,v][1/c]` is generated by `w` over `𝒪(B)[1/c]`
  have hsurj : Function.Surjective L := by
    refine (QuadraticAlgebra.lift_surjective_iff hroot).mpr ?_
    let T := Algebra.adjoin (Rc k cB) {sw}
    have hRc : ∀ r : (Rc k cB), algebraMap (Rc k cB) (Sc k cB) r ∈ T := fun r ↦
      Subalgebra.algebraMap_mem T r
    let inv : (Rc k cB) := IsLocalization.Away.invSelf cB
    have hinv : algebraMap (Src k) (Sc k cB) c * algebraMap (Rc k cB) (Sc k cB) inv = 1 := by
      change algebraMap (Src k) (Sc k cB) (cB : Src k) * _ = 1
      rw [← hψ, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have hX : ∀ i, algebraMap (Src k) (Sc k cB) (X i) ∈ T := by
      intro i
      obtain ⟨b0, b1, h⟩ := hgen i
      have e : algebraMap (Src k) (Sc k cB) (X i) =
          (algebraMap (Rc k cB) (Sc k cB) (algebraMap (Base k) (Rc k cB) b0) +
            algebraMap (Rc k cB) (Sc k cB) (algebraMap (Base k) (Rc k cB) b1) * sw) *
            algebraMap (Rc k cB) (Sc k cB) inv := by
        rw [hψ, hψ]
        calc algebraMap (Src k) (Sc k cB) (X i)
            = algebraMap (Src k) (Sc k cB) (X i) *
                (algebraMap (Src k) (Sc k cB) c * algebraMap (Rc k cB) (Sc k cB) inv) := by
              rw [hinv, mul_one]
          _ = algebraMap (Src k) (Sc k cB) (c * X i) * algebraMap (Rc k cB) (Sc k cB) inv := by
              rw [map_mul]; ring
          _ = _ := by
              rw [show c * X i = (b0 : Src k) + (b1 : Src k) * w from h, map_add, map_mul]
      rw [e]
      exact mul_mem (add_mem (hRc _) (mul_mem (hRc _) (Algebra.subset_adjoin rfl))) (hRc _)
    have himg : ∀ f : Src k, algebraMap (Src k) (Sc k cB) f ∈ T := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C r =>
        have : algebraMap (Src k) (Sc k cB) (C r) =
            algebraMap (Rc k cB) (Sc k cB)
              (algebraMap (Base k) (Rc k cB) (algebraMap k (Base k) r)) := by
          rw [hψ]
          rfl
        rw [this]
        exact hRc _
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX i)
    refine Algebra.eq_top_iff.mpr fun z ↦ ?_
    obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj c z
    have : z = algebraMap (Src k) (Sc k cB) y * algebraMap (Rc k cB) (Sc k cB) inv ^ n := by
      rw [← hy, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
    rw [this]
    exact mul_mem (himg y) (pow_mem (hRc _) n)
  -- injectivity: `1, w` are independent, using the involution `ι`
  have hψinj : Function.Injective ψ := psi_injective k cB
  have hunit : IsUnit (((algebraMap (Src k) (Sc k cB)).comp ι.toRingHom) c) := by
    change IsUnit (algebraMap (Src k) (Sc k cB) (ι (cB : Src k)))
    rw [hι _ cB.2]
    exact IsLocalization.Away.algebraMap_isUnit c
  let ιL : (Sc k cB) →+* (Sc k cB) := IsLocalization.Away.lift c hunit
  have hιL : ∀ f, ιL (algebraMap (Src k) (Sc k cB) f) = algebraMap (Src k) (Sc k cB) (ι f) :=
    fun f ↦
    IsLocalization.Away.lift_eq c hunit f
  have hιRc : ∀ r : (Rc k cB),
      ιL (algebraMap (Rc k cB) (Sc k cB) r) = algebraMap (Rc k cB) (Sc k cB) r := by
    have : ιL.comp ψ = ψ := by
      refine IsLocalization.ringHom_ext (Submonoid.powers cB) (RingHom.ext fun b ↦ ?_)
      change ιL (algebraMap (Rc k cB) (Sc k cB) (algebraMap (Base k) (Rc k cB) b)) =
        algebraMap (Rc k cB) (Sc k cB) (algebraMap (Base k) (Rc k cB) b)
      rw [hψ, hιL, hι _ b.2]
    exact fun r ↦ congrArg (fun φ : (Rc k cB) →+* (Sc k cB) ↦ φ r) this
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L.toRingHom).mpr fun z hz ↦ ?_
    change L z = 0 at hz
    simp only [L, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def, mul_one] at hz
    have hz' := congrArg ιL hz
    rw [map_add, map_mul, hιRc, hιRc, hιL, hιw, map_neg, map_zero] at hz'
    have hre : algebraMap (Rc k cB) (Sc k cB) z.re = 0 := by
      have : (2 : (Sc k cB)) * algebraMap (Rc k cB) (Sc k cB) z.re = 0 := by
        linear_combination hz + hz'
      exact (h2S.mul_right_eq_zero).mp this
    rw [hre, zero_add] at hz
    have him : algebraMap (Rc k cB) (Sc k cB) z.im = 0 := (hswu.mul_left_eq_zero).mp hz
    exact QuadraticAlgebra.ext (hψinj (hre.trans (map_zero ψ).symm))
      (hψinj (him.trans (map_zero ψ).symm))
  let e : QuadraticAlgebra (Rc k cB) (a : (Rc k cB)) 0 ≃ₐ[(Rc k cB)] (Sc k cB) :=
    AlgEquiv.ofBijective L ⟨hinj, hsurj⟩
  have he : e QuadraticAlgebra.omega = sw := by
    change L QuadraticAlgebra.omega = sw
    simp [L]
  let P : StandardEtalePresentation (Rc k cB) (Sc k cB) :=
    { P := Examples.PaperP.QuadricConePuncturedChart.standardQuadraticPair a h2
      x := sw
      hasMap := Examples.PaperP.QuadricConePuncturedChart.standardQuadraticPair_hasMap a h2 sw
        hsq
      lift_bijective :=
        Examples.PaperP.QuadricConePuncturedChart.standardQuadraticPair_lift_bijective a h2 sw
          hsq e he }
  exact Algebra.Etale.of_equiv P.equivRing.symm

end Chart

theorem invol_fix {b : Src k} (hb : b ∈ Base k) : invol k b = b := by
  have : Base k ≤ AlgHom.equalizer (invol k) (AlgHom.id k (Src k)) := by
    rw [Base_def]
    refine Algebra.adjoin_le fun f hf ↦ ?_
    simp only [baseGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    change invol k f = f
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [invol]
  exact this hb

/-- **`g` is étale at every point off `{t = 0} ∪ {s = ±1} ∪ {u = v = 0}`.** -/
theorem isEtaleAt_of (x : PrimeSpectrum (Src k)) (ht : tX k ∉ x.asIdeal)
    (hs : sX k ^ 2 - 1 ∉ x.asIdeal) (huv : uX k ∉ x.asIdeal ∨ vX k ∉ x.asIdeal) :
    Algebra.IsEtaleAt (Base k) x.asIdeal := by
  have m : ∀ f ∈ baseGens k, f ∈ Base k := fun f hf ↦ gen_mem_base k hf
  have ht2 : tX k ^ 2 ∈ Base k := m _ (by simp [baseGens])
  have ht3 : tX k ^ 3 ∈ Base k := m _ (by simp [baseGens])
  have hs1 : sX k ^ 2 - 1 ∈ Base k := m _ (by simp [baseGens])
  have hs3 : sX k ^ 3 - sX k ∈ Base k := m _ (by simp [baseGens])
  have hu2 : uX k ^ 2 ∈ Base k := m _ (by simp [baseGens])
  have huv' : uX k * vX k ∈ Base k := m _ (by simp [baseGens])
  have hv2 : vX k ^ 2 ∈ Base k := m _ (by simp [baseGens])
  let d : Base k := ⟨tX k ^ 2 * (sX k ^ 2 - 1), mul_mem ht2 hs1⟩
  have key : ∀ (w w' : Src k) (hw2 : w ^ 2 ∈ Base k) (hww : w * w' ∈ Base k),
      w ∉ x.asIdeal → invol k w = -w → (∀ i : Fin 4, X i = w ∨ X i = w' ∨ i = 0 ∨ i = 1) →
      Algebra.IsEtaleAt (Base k) x.asIdeal := by
    intro w w' hw2 hww hw hιw hcases
    let wB : Base k := ⟨w ^ 2, hw2⟩
    let cB : Base k := d * wB
    have hcx : algebraMap (Base k) (Src k) cB ∉ x.asIdeal := by
      change tX k ^ 2 * (sX k ^ 2 - 1) * w ^ 2 ∉ x.asIdeal
      intro h
      rcases x.isPrime.mem_or_mem h with h | h
      · rcases x.isPrime.mem_or_mem h with h | h
        · exact ht (x.isPrime.mem_of_pow_mem 2 h)
        · exact hs h
      · exact hw (x.isPrime.mem_of_pow_mem 2 h)
    have hgen : ∀ i, ∃ b0 b1 : Base k, (cB : Src k) * X i = (b0 : Src k) + (b1 : Src k) * w := by
      intro i
      rcases hcases i with h | h | rfl | rfl
      · refine ⟨0, ⟨tX k ^ 2 * (sX k ^ 2 - 1) * w ^ 2, mul_mem d.2 hw2⟩, ?_⟩
        change tX k ^ 2 * (sX k ^ 2 - 1) * w ^ 2 * X i =
          0 + tX k ^ 2 * (sX k ^ 2 - 1) * w ^ 2 * w
        rw [h]; ring
      · refine ⟨0, ⟨tX k ^ 2 * (sX k ^ 2 - 1) * (w * w'), mul_mem d.2 hww⟩, ?_⟩
        change tX k ^ 2 * (sX k ^ 2 - 1) * w ^ 2 * X i =
          0 + tX k ^ 2 * (sX k ^ 2 - 1) * (w * w') * w
        rw [h]; ring
      · refine ⟨⟨tX k ^ 3 * (sX k ^ 2 - 1) * w ^ 2, mul_mem (mul_mem ht3 hs1) hw2⟩, 0, ?_⟩
        change tX k ^ 2 * (sX k ^ 2 - 1) * w ^ 2 * X 0 =
          tX k ^ 3 * (sX k ^ 2 - 1) * w ^ 2 + 0 * w
        ring
      · refine ⟨⟨tX k ^ 2 * (sX k ^ 3 - sX k) * w ^ 2, mul_mem (mul_mem ht2 hs3) hw2⟩, 0, ?_⟩
        change tX k ^ 2 * (sX k ^ 2 - 1) * w ^ 2 * X 1 =
          tX k ^ 2 * (sX k ^ 3 - sX k) * w ^ 2 + 0 * w
        ring
    have hE := formallyEtale_away k cB d wB w rfl rfl hgen (invol k) (fun b hb ↦ invol_fix k hb)
      hιw
    exact (Algebra.basicOpen_subset_etaleLocus_iff (R := Base k)).mpr hE hcx
  rcases huv with hu | hv
  · refine key (uX k) (vX k) hu2 huv' hu (by simp [invol]) fun i ↦ ?_
    fin_cases i <;> simp
  · refine key (vX k) (uX k) hv2 (by rw [mul_comm]; exact huv') hv (by simp [invol]) fun i ↦ ?_
    fin_cases i <;> simp

/-! ### The six loci -/

/-- `Branch₀(g) = g(Supp Ω_g)`. -/
def branch0 : Set (Spec (.of (Base k))) := schemeBranchZeroFull (gMap k)
/-- `Branch₁(g)`: the image of the non-étale locus. -/
def branch1 : Set (Spec (.of (Base k))) := schemeBranchOneFull (gMap k)
/-- `Branch₀^div(g)`: the union of the integral effective divisors in `Branch₀(g)`. -/
def branch0Div : Set (Spec (.of (Base k))) := ⋃₀ divisorsIn (branch0 k)
/-- `Branch₁^div(g)`: the union of the integral effective divisors in `Branch₁(g)`. -/
def branch1Div : Set (Spec (.of (Base k))) := ⋃₀ divisorsIn (branch1 k)
/-- `Branch₀^ν(g) = ν_B(Branch₀(g̃))`, with the explicit normalization and lift of the example. -/
def branch0Nu : Set (Spec (.of (Base k))) := nuMap k '' schemeBranchZeroFull (liftMap k)
/-- `Branch(g) = ν_B(Branch₀^div(g̃))` (the identity stated after `def:branch-loci`). -/
def branchNormalized : Set (Spec (.of (Base k))) :=
  nuMap k '' ⋃₀ divisorsIn (schemeBranchZeroFull (liftMap k))

instance : LocallyOfFinitePresentation (gMap k) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

theorem mem_of_gMap_eq {x y : Spec (.of (Src k))} (h : gMap k x = gMap k y) {b : Src k}
    (hb : b ∈ Base k) (hbx : b ∈ x.asIdeal) : b ∈ y.asIdeal := by
  have : (⟨b, hb⟩ : Base k) ∈ (gMap k x).asIdeal := hbx
  rw [h] at this
  exact this

theorem pC_mem_branch0 : pC k ∈ branch0 k := by
  refine ⟨xC k, (mem_crit0_specMap_iff (xC k)).mpr (mem_support_of_pderiv k (Base k) (xC k) 0
    (Base_def k ▸ pderiv_mem_adjoin k _ 0 _ fun f hf ↦ ?_)), rfl⟩
  simp only [baseGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_kerPt, pderiv_X]

theorem pO_mem_branch0 : pO k ∈ branch0 k := by
  refine ⟨xO k, (mem_crit0_specMap_iff (xO k)).mpr (mem_support_of_pderiv k (Base k) (xO k) 2
    (Base_def k ▸ pderiv_mem_adjoin k _ 2 _ fun f hf ↦ ?_)), rfl⟩
  simp only [baseGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_kerPt, pderiv_X]

theorem pN_not_mem_branch0 : pN k ∉ branch0 k := by
  rintro ⟨x, hx, hgx⟩
  rcases support_base k x ((mem_crit0_specMap_iff x).mp hx) with ht | ⟨hu, -⟩
  · have := mem_of_gMap_eq k hgx (gen_mem_base k (by simp [baseGens]))
      (show tX k ^ 2 ∈ x.asIdeal by rw [pow_two]; exact x.asIdeal.mul_mem_left _ ht)
    simp [mem_kerPt] at this
  · have := mem_of_gMap_eq k hgx (gen_mem_base k (by simp [baseGens]))
      (show uX k ^ 2 ∈ x.asIdeal by rw [pow_two]; exact x.asIdeal.mul_mem_left _ hu)
    simp [mem_kerPt] at this

theorem pN_mem_branch1 : pN k ∈ branch1 k := by
  refine ⟨xN k, ?_, rfl⟩
  change ¬ _
  rw [Examples.PaperP.AffineLociBridge.stalk_formallyEtale_iff]
  exact not_isEtaleAt_xN k

theorem pC_mem_branch0Div : pC k ∈ branch0Div k :=
  ⟨closure {pC k}, ⟨⟨pC k, coheight_pC k⟩, rfl,
    (isClosed_schemeBranchZeroFull (gMap k)).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr (pC_mem_branch0 k))⟩, subset_closure rfl⟩

theorem pN_mem_branch1Div : pN k ∈ branch1Div k :=
  ⟨closure {pN k}, ⟨⟨pN k, coheight_pN k⟩, rfl,
    (isClosed_schemeBranchOneFull (gMap k)).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr (pN_mem_branch1 k))⟩, subset_closure rfl⟩

theorem pO_mem_branch0Nu : pO k ∈ branch0Nu k := by
  refine ⟨liftMap k (xO k), ⟨xO k, (mem_crit0_specMap_iff (xO k)).mpr
    (mem_support_of_pderiv k (Norm k) (xO k) 2
      (Norm_def k ▸ pderiv_mem_adjoin k _ 2 _ fun f hf ↦ ?_)), rfl⟩,
    liftMap_nuMap_apply k _⟩
  simp only [normGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [mem_kerPt, pderiv_X]

theorem pC_not_mem_branch0Nu : pC k ∉ branch0Nu k := by
  rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
  rw [liftMap_nuMap_apply] at hy
  obtain ⟨hu, -⟩ := support_norm k x ((mem_crit0_specMap_iff x).mp hx)
  have := mem_of_gMap_eq k hy (gen_mem_base k (by simp [baseGens]))
    (show uX k ^ 2 ∈ x.asIdeal by rw [pow_two]; exact x.asIdeal.mul_mem_left _ hu)
  simp [mem_kerPt] at this

/-- `Branch(g) = ∅`: `Supp Ω_{g̃} ⊆ {u = v = 0}` has codimension two, so `Branch₀(g̃)`
contains no divisor. -/
theorem branchNormalized_eq_empty : branchNormalized k = ∅ := by
  rw [branchNormalized, Set.image_eq_empty, Set.sUnion_eq_empty]
  rintro _ ⟨E, rfl, hE⟩
  exfalso
  obtain ⟨x, hx, hxE⟩ := hE (subset_closure rfl)
  obtain ⟨hu, hv⟩ := support_norm k x ((mem_crit0_specMap_iff x).mp hx)
  haveI : x.asIdeal.IsPrime := x.isPrime
  have h2 := two_le_height_of_mem k x.asIdeal hu hv
  have h1 : x.asIdeal.height = 1 := by
    rw [← height_liftMap k x]
    have := E.2
    rw [coheight_eq_height, ← hxE] at this
    exact this
  rw [h1] at h2
  exact absurd h2 (by norm_num)

/-- `C × N × {o}` (codimension two) lies in no divisor of `Branch₁(g)`: every height-one prime
below the generic point of `C × N × {o}` has only étale points over it. -/
theorem pO_not_mem_branch1Div : pO k ∉ branch1Div k := by
  rintro ⟨_, ⟨E, rfl, hE⟩, hO⟩
  obtain ⟨x, hx, hxE⟩ := hE (subset_closure rfl)
  have hle : E.1.asIdeal ≤ (pO k).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr (specializes_iff_mem_closure.mpr hO)
  have hbase : ∀ {b : Src k} (hb : b ∈ Base k), b ∈ x.asIdeal → aeval (eO k) b = 0 := by
    intro b hb hbx
    have : (⟨b, hb⟩ : Base k) ∈ E.1.asIdeal := by rw [← hxE]; exact hbx
    exact hle this
  have ht : tX k ∉ x.asIdeal := by
    intro ht
    have := hbase (gen_mem_base k (by simp [baseGens]))
      (show tX k ^ 2 ∈ x.asIdeal by rw [pow_two]; exact x.asIdeal.mul_mem_left _ ht)
    simp at this
  have hs : sX k ^ 2 - 1 ∉ x.asIdeal := by
    intro hs
    have := hbase (gen_mem_base k (by simp [baseGens])) hs
    simp only [map_sub, map_pow, aeval_X, map_one] at this
    have := congrArg (MvPolynomial.eval fun _ ↦ (0 : k)) this
    simp at this
  have huv : uX k ∉ x.asIdeal ∨ vX k ∉ x.asIdeal := by
    by_contra h
    push Not at h
    haveI : x.asIdeal.IsPrime := x.isPrime
    have h2 := two_le_height_of_mem k x.asIdeal h.1 h.2
    have h1 : x.asIdeal.height = 1 := by
      rw [← height_gMap k x]
      have := E.2
      rw [coheight_eq_height, ← hxE] at this
      exact this
    rw [h1] at h2
    exact absurd h2 (by norm_num)
  exact hx ((Examples.PaperP.AffineLociBridge.stalk_formallyEtale_iff (Base k) (Src k) x).mpr
    (isEtaleAt_of k x ht hs huv))

/-! ### Inclusions and the table -/

theorem branch0_subset_branch1 : branch0 k ⊆ branch1 k :=
  schemeBranchZeroFull_subset_one (gMap k)

theorem branch0Div_subset_branch1Div : branch0Div k ⊆ branch1Div k := by
  rintro y ⟨_, ⟨E, rfl, hE⟩, hy⟩
  exact ⟨_, ⟨E, rfl, hE.trans (branch0_subset_branch1 k)⟩, hy⟩

theorem branch0Div_subset_branch0 : branch0Div k ⊆ branch0 k := by
  rintro y ⟨_, ⟨E, rfl, hE⟩, hy⟩
  exact hE hy

theorem branch1Div_subset_branch1 : branch1Div k ⊆ branch1 k := by
  rintro y ⟨_, ⟨E, rfl, hE⟩, hy⟩
  exact hE hy

/-- **The table of `ex:six-loci`, at the three generic points** `pC` (of `{c} × N × W`),
`pN` (of `C × {n} × W`) and `pO` (of `C × N × {o}`). Membership patterns `(pC, pN, pO)`:
`Branch = ∅`; `Branch₀^ν : (0,0,1)`; `Branch₀^div : (1,0,0)`; `Branch₁^div : (1,1,0)`;
`Branch₀ : (1,0,1)`; `Branch₁ : (1,1,1)`. -/
theorem table :
    branchNormalized k = ∅ ∧
    (pC k ∉ branch0Nu k ∧ pN k ∉ branch0Nu k ∧ pO k ∈ branch0Nu k) ∧
    (pC k ∈ branch0Div k ∧ pN k ∉ branch0Div k ∧ pO k ∉ branch0Div k) ∧
    (pC k ∈ branch1Div k ∧ pN k ∈ branch1Div k ∧ pO k ∉ branch1Div k) ∧
    (pC k ∈ branch0 k ∧ pN k ∉ branch0 k ∧ pO k ∈ branch0 k) ∧
    (pC k ∈ branch1 k ∧ pN k ∈ branch1 k ∧ pO k ∈ branch1 k) := by
  refine ⟨branchNormalized_eq_empty k, ⟨pC_not_mem_branch0Nu k, ?_, pO_mem_branch0Nu k⟩,
    ⟨pC_mem_branch0Div k, fun h ↦ pN_not_mem_branch0 k (branch0Div_subset_branch0 k h),
      fun h ↦ pO_not_mem_branch1Div k (branch0Div_subset_branch1Div k h)⟩,
    ⟨branch0Div_subset_branch1Div k (pC_mem_branch0Div k), pN_mem_branch1Div k,
      pO_not_mem_branch1Div k⟩,
    ⟨pC_mem_branch0 k, pN_not_mem_branch0 k, pO_mem_branch0 k⟩,
    ⟨branch0_subset_branch1 k (pC_mem_branch0 k), pN_mem_branch1 k,
      branch0_subset_branch1 k (pO_mem_branch0 k)⟩⟩
  rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
  rw [liftMap_nuMap_apply] at hy
  obtain ⟨hu, -⟩ := support_norm k x ((mem_crit0_specMap_iff x).mp hx)
  have := mem_of_gMap_eq k hy (gen_mem_base k (by simp [baseGens]))
    (show uX k ^ 2 ∈ x.asIdeal by rw [pow_two]; exact x.asIdeal.mul_mem_left _ hu)
  simp [mem_kerPt] at this

/-- **`ex:six-loci`: the six loci are pairwise distinct.** -/
theorem six_loci_pairwise_ne :
    branchNormalized k ≠ branch0Nu k ∧ branchNormalized k ≠ branch0Div k ∧
    branchNormalized k ≠ branch1Div k ∧ branchNormalized k ≠ branch0 k ∧
    branchNormalized k ≠ branch1 k ∧
    branch0Nu k ≠ branch0Div k ∧ branch0Nu k ≠ branch1Div k ∧ branch0Nu k ≠ branch0 k ∧
    branch0Nu k ≠ branch1 k ∧
    branch0Div k ≠ branch1Div k ∧ branch0Div k ≠ branch0 k ∧ branch0Div k ≠ branch1 k ∧
    branch1Div k ≠ branch0 k ∧ branch1Div k ≠ branch1 k ∧
    branch0 k ≠ branch1 k := by
  obtain ⟨hB, ⟨nC, nN, nO⟩, ⟨dC, dN, dO⟩, ⟨eC, eN, eO⟩, ⟨zC, zN, zO⟩, ⟨oC, oN, oO⟩⟩ := table k
  have ne_of : ∀ {S T : Set (Spec (.of (Base k)))} (p : Spec (.of (Base k))),
      p ∈ S → p ∉ T → S ≠ T := fun p hS hT h ↦ hT (h ▸ hS)
  have hemp : ∀ {T : Set (Spec (.of (Base k)))} (p : Spec (.of (Base k))),
      p ∈ T → branchNormalized k ≠ T := fun p hp h ↦ by
    rw [hB] at h
    rw [← h] at hp
    exact hp
  refine ⟨hemp _ nO, hemp _ dC, hemp _ eC, hemp _ zC, hemp _ oC, ne_of _ nO dO, ne_of _ nO eO,
    (ne_of _ zC nC).symm,
    (ne_of _ oC nC).symm, (ne_of _ eN dN).symm, (ne_of _ zO dO).symm, (ne_of _ oO dO).symm,
    ne_of _ eN zN, (ne_of _ oO eO).symm, (ne_of _ oN zN).symm⟩

end Pcf.PaperP.SixLoci

end
