/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.FullLoci
public import Pcf.PaperP.StarPCFClosed
public import Pcf.PaperP.BranchZero
public import Pcf.Examples.CharZeroPaperPinchedUnnormalized
public import Pcf.Examples.PaperP.FrobeniusPinchingPCF

/-!
# Restriction of a `0`-PCF map need not be `0`-PCF (`prop:full-restriction-fails`)

`latex/paper-p.tex`, Proposition `prop:full-restriction-fails`. Let `k` have characteristic
zero, `R = {h ∈ k[z,w] : h(2,0) = h(-2,0)}`, `X = Spec R`, `ν : 𝔸² → X` induced by `R ⊆ k[z,w]`,
`f : X → X` induced by `(z,w) ↦ (z²,w²)`, `B = ν(V(w))` and `g = f|_B`.

* **(2)** `fullRestrictionFails_divisor`: `B` is an integral effective divisor (`bDivisor`, its
  generic point is `ν` of the generic point of `V(w)`), `f(B) = B`; `B` is the image of the closed
  immersion `ι = curveImmersion : Spec R_B → X`, `R_B = k[b,d]/(d² - b(b-4)²)
  ≅ {p ∈ k[z] : p(2) = p(-2)}`, and the map `g = gScheme` (`p(z) ↦ p(z²)`) of the library's
  `ex:pinched` nodal curve satisfies `g ≫ ι = ι ≫ f`. The point `Q` (`z = 4`) is a component of
  `Branch₀(g)` and of `Branch₁(g)` with injective forward orbit, and `g` is neither `0`-PCF nor
  `1`-PCF. The fibre of `g` over `Q` (`fiberQ_not_isReduced`) and the orbit of `Q`
  (`orbitQ_injective`) are reused from `Pcf.Examples.CharZeroPaperPinchedNode`: restricting to
  `w = 0` (here) or to `w = 1` (in `ex:pinched`) gives the same `R_B` and the same `g`.
* **(1)** `fullRestrictionFails_ambient`: `f` is finite and surjective,
  `PC₀(f) = PC₁(f) = Branch₀(f) = Branch₁(f) = ν(V(z)) ∪ ν(V(w))`, the components of this set are
  the two curves, both invariant, and `f` is `0`-PCF and `1`-PCF.

The surface `X` is rebuilt here for the pinch points `(±2, 0)` (the library's `ex:pinched` files
hard-code `(±2, 1)`), following `Pcf.Examples.CharZeroPaperPinchedPlane` and
`…Unnormalized` line by line: generators `w, z², zw, z³ - 4z`, conductor `𝔪_o · k[z,w] ⊆ R`,
`ν` an isomorphism over `D(c)` for `0 ≠ c ∈ 𝔪_o`, and the three localization squares comparing
fibres and stalks of `f` and `f̃` at points `y` (resp. `x` with `f(x) = y`) different from `o`
and `ν(4,0)`. `Branch₀(f) ⊇ ν(V(z)) ∪ ν(V(w))` uses `lem:branch-zero` (a) (non-reduced fibre)
and `planeSquaring_reducedFiberBranch`; `Crit₁(f) ⊆ ν(V(z)) ∪ ν(V(w))` uses
`FrobeniusPinchingPCF.Hs_stalk_formallyEtale` (`f̃` is étale off `V(zw)`); `0`/`1`-PCF follows
from `lem:star-pcf-closed` (`isStarPCF_of_isClosed_schemePostcriticalFull`).

Not imported by `Pcf.lean` (2026-11-10 Lean loop). Build with
`lake build Pcf.PaperP.FullRestrictionFails`.
-/

@[expose] public section
noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Pcf.PaperP

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-! ### Topology: loci all of whose irreducible subsets are points -/

section Topology

variable {α : Type*} [TopologicalSpace α]

/-- If every irreducible subset of `B` is a point, every point of `B` is a component. -/
theorem singleton_mem_componentsOf {B : Set α}
    (hB : ∀ S ⊆ B, IsIrreducible S → ∃ x, S = {x}) {x : α} (hx : x ∈ B) :
    {x} ∈ componentsOf B := by
  refine ⟨⟨Set.singleton_subset_iff.2 hx, isIrreducible_singleton⟩, fun S hS hxS ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hB S hS.1 hS.2
  obtain rfl := Set.singleton_subset_singleton.1 hxS
  exact le_rfl

/-- If every irreducible subset of `B` is a point and `q ∈ B` has an injective forward orbit,
the `*`-PCF condition fails for `B` (`prop:full-restriction-fails` (2), last step). -/
theorem not_starPCF_of_singletons {F : α → α} {B : Set α}
    (hB : ∀ S ⊆ B, IsIrreducible S → ∃ x, S = {x}) {q : α} (hq : q ∈ B)
    (hinj : Function.Injective fun n : ℕ ↦ F^[n] q) :
    ¬ (∀ D ∈ componentsOf B, ∃ E ∈ componentsOf B,
      (Set.range fun m : ℕ ↦ F^[m] '' E).Finite ∧
        ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, F^[n] '' D ⊆ F^[m] '' E) := by
  intro h
  obtain ⟨E, hE, hfin, N, hN⟩ := h {q} (singleton_mem_componentsOf hB hq)
  obtain ⟨e, rfl⟩ := hB E hE.1.1 hE.1.2
  have hT : (⋃₀ Set.range fun m : ℕ ↦ F^[m] '' {e}).Finite :=
    hfin.sUnion (by rintro _ ⟨m, rfl⟩; exact (Set.finite_singleton e).image _)
  refine Set.infinite_range_of_injective (f := fun n : ℕ ↦ F^[N + n] q) ?_ (hT.subset ?_)
  · intro a b hab
    have := hinj hab
    simpa using this
  · rintro _ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hN (N + n) (by omega)
    exact ⟨_, ⟨m, rfl⟩, hm ⟨q, rfl, rfl⟩⟩

end Topology

/-! ### Spectra of one-dimensional domains -/

section OneDim

/-- In the spectrum of a domain of dimension `≤ 1`, every irreducible subset of a proper closed
subset is a closed point. -/
theorem irreducible_subset_eq_singleton {R : Type u} [CommRing R] [IsDomain R]
    [Ring.DimensionLEOne R] {B : Set (PrimeSpectrum R)} (hBc : IsClosed B)
    (hB : B ≠ Set.univ) : ∀ S ⊆ B, IsIrreducible S → ∃ x, S = {x} := by
  intro S hSB hS
  set η := hS.genericPoint
  have hη : closure {η} = closure S := hS.isGenericPoint_genericPoint_closure
  have hηB : η ∈ B := by
    have : η ∈ closure S := hη ▸ subset_closure rfl
    exact hBc.closure_subset_iff.2 hSB this
  have hne : η.asIdeal ≠ ⊥ := by
    intro h0
    apply hB
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hsp : η ⤳ x := (PrimeSpectrum.le_iff_specializes η x).1 (by
      change η.asIdeal ≤ x.asIdeal
      rw [h0]; exact bot_le)
    have : x ∈ closure S := hη ▸ specializes_iff_mem_closure.1 hsp
    exact hBc.closure_subset_iff.2 hSB this
  have hmax : η.asIdeal.IsMaximal := η.isPrime.isMaximal hne
  have hcl : IsClosed ({η} : Set (PrimeSpectrum R)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal η).2 hmax
  refine ⟨η, (hS.nonempty.subset_singleton_iff).1 ?_⟩
  rw [← hcl.closure_eq, hη]
  exact subset_closure

/-- A domain over which a domain of dimension `≤ 1` is integral and faithful has dimension
`≤ 1`. -/
theorem dimensionLEOne_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Ring.DimensionLEOne S] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    Ring.DimensionLEOne R where
  maximalOfPrime {p} hp0 hp := by
    obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S)
      (by
        rw [Ideal.under, Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective R S)]
        exact bot_le)
    have hQ0 : Q ≠ ⊥ := by
      rintro rfl
      apply hp0
      rw [← hQp, Ideal.under, Ideal.comap_bot_of_injective _
        (FaithfulSMul.algebraMap_injective R S)]
    have : Q.IsMaximal := hQ.isMaximal hQ0
    rw [← hQp]
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
      (algebraMap_isIntegral_iff.mpr inferInstance) Q

end OneDim

/-! ### Characteristic zero of residue fields and stalks of `k`-schemes -/

section CharZero

variable (k : Type u) [Field k] [CharZero k] (R : Type u) [CommRing R] [Algebra k R]

/-- The ring map `R → 𝒪_{Spec R, x}`. -/
def toStalkSpec (x : Spec (.of R)) : R →+* (Spec (.of R)).presheaf.stalk x :=
  ((Spec (.of R)).presheaf.germ ⊤ x trivial).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom

include k in
theorem charZero_stalk_Spec (x : Spec (.of R)) :
    CharZero ((Spec (.of R)).presheaf.stalk x) :=
  charZero_of_injective_ringHom ((toStalkSpec R x).comp (algebraMap k R)).injective

include k in
theorem charZero_residueField_Spec (x : Spec (.of R)) :
    CharZero ((Spec (.of R)).residueField x) :=
  charZero_of_injective_ringHom
    (((Spec (.of R)).residue x).hom.comp ((toStalkSpec R x).comp (algebraMap k R))).injective

end CharZero

/-! ### The nodal curve `B` and `g = f|_B` -/

section Nodal

open Pcf.Examples.CharZeroPaperPinched

variable (k : Type u) [Field k] [CharZero k]

instance nodalRing_dimensionLEOne : Ring.DimensionLEOne (NodalRing k) :=
  dimensionLEOne_of_isIntegral (S := Polynomial k)

instance nodal_residueField_charZero (x : nodalCurve k) :
    CharZero ((nodalCurve k).residueField x) :=
  charZero_residueField_Spec k (NodalRing k) x

instance nodal_stalk_charZero (x : nodalCurve k) :
    CharZero ((nodalCurve k).presheaf.stalk x) :=
  charZero_stalk_Spec k (NodalRing k) x

instance gScheme_locallyOfFinitePresentation : LocallyOfFinitePresentation (gScheme k) :=
  inferInstance

/-- **`Q ∈ Branch₀(g)`**: the fibre of `g` over `Q` (`z = 4`) is `Spec k[d]/(d²)`, not
reduced (`lem:branch-zero` (a)). -/
theorem pointQ_mem_schemeBranchZeroFull : pointQ k ∈ schemeBranchZeroFull (gScheme k) :=
  (mem_schemeBranchZeroFull_iff_not_isReduced_fiber (gScheme k) (pointQ k)).2
    (fiberQ_not_isReduced k)

/-- `Q ∈ Branch₁(g)`. -/
theorem pointQ_mem_schemeBranchOneFull : pointQ k ∈ schemeBranchOneFull (gScheme k) :=
  schemeBranchZeroFull_subset_one _ (pointQ_mem_schemeBranchZeroFull k)

theorem nodal_branchZero_irreducible_singleton :
    ∀ S ⊆ schemeBranchZeroFull (gScheme k), IsIrreducible S → ∃ x, S = {x} :=
  irreducible_subset_eq_singleton (R := NodalRing k) (isClosed_schemeBranchZeroFull _)
    (schemeBranchZeroFull_ne_univ _)

theorem nodal_branchOne_irreducible_singleton :
    ∀ S ⊆ schemeBranchOneFull (gScheme k), IsIrreducible S → ∃ x, S = {x} :=
  irreducible_subset_eq_singleton (R := NodalRing k) (isClosed_schemeBranchOneFull _)
    (schemeBranchOneFull_ne_univ _)

/-- `{Q}` is a component of `Branch₀(g)`. -/
theorem pointQ_mem_componentsOf_branchZero :
    {pointQ k} ∈ componentsOf (schemeBranchZeroFull (gScheme k)) :=
  singleton_mem_componentsOf (nodal_branchZero_irreducible_singleton k)
    (pointQ_mem_schemeBranchZeroFull k)

/-- `{Q}` is a component of `Branch₁(g)`. -/
theorem pointQ_mem_componentsOf_branchOne :
    {pointQ k} ∈ componentsOf (schemeBranchOneFull (gScheme k)) :=
  singleton_mem_componentsOf (nodal_branchOne_irreducible_singleton k)
    (pointQ_mem_schemeBranchOneFull k)

/-- `g` on the nodal curve is not `0`-PCF. -/
theorem nodal_not_isStarPCF_branchZero :
    ¬ IsStarPCF (schemeBranchZeroFull (gScheme k)) (gScheme k) :=
  not_starPCF_of_singletons (nodal_branchZero_irreducible_singleton k)
    (pointQ_mem_schemeBranchZeroFull k) (orbitQ_injective k)

/-- `g` on the nodal curve is not `1`-PCF. -/
theorem nodal_not_isStarPCF_branchOne :
    ¬ IsStarPCF (schemeBranchOneFull (gScheme k)) (gScheme k) :=
  not_starPCF_of_singletons (nodal_branchOne_irreducible_singleton k)
    (pointQ_mem_schemeBranchOneFull k) (orbitQ_injective k)

end Nodal

/-! ## The surface `X = Spec R`, `R = {h : h(2,0) = h(-2,0)}` -/

namespace FullRestrictionFails

open MvPolynomial
open Pcf.Examples.CharZeroPaperPinched (PlaneRing plane squaringMap squaringMap_X0
  squaringMap_X1 squaringMap_injective planeSquaring isLocalization_of_conductor
  isPullback_awayMap jP sqRing fP fiber_isReduced_iff_of_isPullback
  stalk_formallyEtale_iff_of_comm mem_range_jP sq3)

section Ring

variable (k : Type u) [Field k]

/-- Evaluation at `p₁ = (2, 0)`. -/
def evalP : PlaneRing k →ₐ[k] k := aeval ![2, 0]

/-- Evaluation at `p₂ = (-2, 0)`. -/
def evalN : PlaneRing k →ₐ[k] k := aeval ![-2, 0]

/-- `R = {h ∈ k[z, w] : h(2, 0) = h(-2, 0)}`. -/
def pinchedAlg : Subalgebra k (PlaneRing k) := AlgHom.equalizer (evalP k) (evalN k)

theorem mem_pinchedAlg_iff {h : PlaneRing k} :
    h ∈ pinchedAlg k ↔ aeval ![(2 : k), 0] h = aeval ![(-2 : k), 0] h := Iff.rfl

/-- `f̃*(h)` takes the value `h(4, 0)` at both `p₁` and `p₂`. -/
theorem squaringMap_mem (h : PlaneRing k) : squaringMap k h ∈ pinchedAlg k := by
  rw [mem_pinchedAlg_iff, Pcf.Examples.CharZeroPaperPinched.squaringMap, ← AlgHom.comp_apply,
    comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp

theorem w_mem : (X 1 : PlaneRing k) ∈ pinchedAlg k := by
  simp [mem_pinchedAlg_iff]

theorem z_sq_mem : (X 0 ^ 2 : PlaneRing k) ∈ pinchedAlg k := by
  simp [mem_pinchedAlg_iff]

theorem z_mul_w_mem : (X 0 * X 1 : PlaneRing k) ∈ pinchedAlg k := by
  simp [mem_pinchedAlg_iff]

theorem z_cubed_sub_mem : (X 0 ^ 3 - 4 * X 0 : PlaneRing k) ∈ pinchedAlg k := by
  simp [mem_pinchedAlg_iff]
  norm_num

/-- The generators `w, z², zw, z³ - 4z`. -/
def generators : Set (PlaneRing k) :=
  {X 1, X 0 ^ 2, X 0 * X 1, X 0 ^ 3 - 4 * X 0}

theorem adjoin_generators_le : Algebra.adjoin k (generators k) ≤ pinchedAlg k := by
  rw [Algebra.adjoin_le_iff]
  rintro h (rfl | rfl | rfl | rfl)
  · exact w_mem k
  · exact z_sq_mem k
  · exact z_mul_w_mem k
  · exact z_cubed_sub_mem k

/-- The ideal `(w, z² - 4)` of `k[z, w]`. -/
def glueIdeal : Ideal (PlaneRing k) := Ideal.span {X 1, X 0 ^ 2 - 4}

/-- Every polynomial is congruent to `a + b z` modulo `(w, z² - 4)`. -/
theorem exists_reduce (h : PlaneRing k) :
    ∃ a b : k, h - (C a + C b * X 0) ∈ glueIdeal k := by
  induction h using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hp⟩ := hp
    obtain ⟨c, d, hq⟩ := hq
    refine ⟨a + c, b + d, ?_⟩
    convert Ideal.add_mem _ hp hq using 1
    simp only [C_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a, b, hp⟩ := hp
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · refine ⟨4 * b, a, ?_⟩
      have h1 : (p - (C a + C b * X 0)) * X 0 ∈ glueIdeal k := Ideal.mul_mem_right _ _ hp
      have h2 : C b * (X 0 ^ 2 - 4) ∈ glueIdeal k :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      convert Ideal.add_mem _ h1 h2 using 1
      simp only [C_mul, map_ofNat]
      ring
    · refine ⟨0, 0, ?_⟩
      have h1 : (p - (C a + C b * X 0)) * X 1 ∈ glueIdeal k := Ideal.mul_mem_right _ _ hp
      have h2 : (C a + C b * X 0) * X 1 ∈ glueIdeal k :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      convert Ideal.add_mem _ h1 h2 using 1
      simp only [map_zero]
      ring

theorem evalP_eq_zero_of_mem {x : PlaneRing k} (hx : x ∈ glueIdeal k) :
    aeval ![(2 : k), 0] x = 0 := by
  obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hx
  simp
  norm_num

theorem evalN_eq_zero_of_mem {x : PlaneRing k} (hx : x ∈ glueIdeal k) :
    aeval ![(-2 : k), 0] x = 0 := by
  obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hx
  simp
  norm_num

/-- The ideal `(w, z² - 4)` lies in the subalgebra generated by the generators. -/
theorem glueIdeal_le_adjoin :
    (glueIdeal k : Set (PlaneRing k)) ⊆ Algebra.adjoin k (generators k) := by
  set A := Algebra.adjoin k (generators k) with hA
  have hw : (X 1 : PlaneRing k) ∈ A := Algebra.subset_adjoin (by simp [generators])
  have hz2 : (X 0 ^ 2 : PlaneRing k) ∈ A := Algebra.subset_adjoin (by simp [generators])
  have hzw : (X 0 * X 1 : PlaneRing k) ∈ A := Algebra.subset_adjoin (by simp [generators])
  have hz3 : (X 0 ^ 3 - 4 * X 0 : PlaneRing k) ∈ A :=
    Algebra.subset_adjoin (by simp [generators])
  have h4 : (4 : PlaneRing k) ∈ A := by exact_mod_cast A.natCast_mem 4
  have hz24 : (X 0 ^ 2 - 4 : PlaneRing k) ∈ A := A.sub_mem hz2 h4
  have key : ∀ p : PlaneRing k,
      p * X 1 ∈ A ∧ p * (X 0 ^ 2 - 4) ∈ A ∧
      p * (X 0 * X 1) ∈ A ∧ p * (X 0 ^ 3 - 4 * X 0) ∈ A := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have ha : (C a : PlaneRing k) ∈ A := A.algebraMap_mem a
      exact ⟨A.mul_mem ha hw, A.mul_mem ha hz24, A.mul_mem ha hzw, A.mul_mem ha hz3⟩
    | add p q hp hq =>
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
      obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
      exact ⟨by rw [add_mul]; exact A.add_mem hp1 hq1, by rw [add_mul]; exact A.add_mem hp2 hq2,
        by rw [add_mul]; exact A.add_mem hp3 hq3, by rw [add_mul]; exact A.add_mem hp4 hq4⟩
    | mul_X p i hp =>
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · convert hp3 using 1; ring
        · convert hp4 using 1; ring
        · convert A.mul_mem hp1 hz2 using 1; ring
        · convert A.mul_mem hp2 hz2 using 1; ring
      · refine ⟨?_, ?_, ?_, ?_⟩
        · exact A.mul_mem hp1 hw
        · convert A.mul_mem hp2 hw using 1; ring
        · convert A.mul_mem hp3 hw using 1; ring
        · convert A.mul_mem hp4 hw using 1; ring
  intro x hx
  obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hx
  exact A.add_mem (key p).1 (key q).2.1

variable [CharZero k]

/-- `R = k + (w, z² - 4)`. -/
theorem sub_C_mem_glueIdeal {h : PlaneRing k} (hh : h ∈ pinchedAlg k) :
    ∃ a : k, h - C a ∈ glueIdeal k := by
  obtain ⟨a, b, hab⟩ := exists_reduce k h
  have e1 := evalP_eq_zero_of_mem k hab
  have e2 := evalN_eq_zero_of_mem k hab
  rw [mem_pinchedAlg_iff] at hh
  simp only [map_sub, map_add, map_mul, aeval_C, aeval_X] at e1 e2
  simp only [Matrix.cons_val_zero] at e1 e2
  have hb : b = 0 := by
    have h4 : (4 : k) * b = 0 := by linear_combination e2 - e1 + hh
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h (by norm_num)
    · exact h
  refine ⟨a, ?_⟩
  simpa [hb] using hab

/-- `R = k[w, z², zw, z³ - 4z]`. -/
theorem adjoin_generators_eq : Algebra.adjoin k (generators k) = pinchedAlg k := by
  refine le_antisymm (adjoin_generators_le k) ?_
  intro h hh
  obtain ⟨a, ha⟩ := sub_C_mem_glueIdeal k hh
  have : h = C a + (h - C a) := by ring
  rw [this]
  exact (Algebra.adjoin k (generators k)).add_mem
      ((Algebra.adjoin k (generators k)).algebraMap_mem a)
    (glueIdeal_le_adjoin k ha)

end Ring

section Structure

variable (k : Type u) [Field k]

/-- The ring `R`, with a single ring structure. -/
def PinchedRing : Type u := ↥(pinchedAlg k)

instance : CommRing (PinchedRing k) := inferInstanceAs (CommRing ↥(pinchedAlg k))
instance pinched_isDomain : IsDomain (PinchedRing k) :=
  inferInstanceAs (IsDomain ↥(pinchedAlg k))
instance : Algebra k (PinchedRing k) := inferInstanceAs (Algebra k ↥(pinchedAlg k))
instance : Algebra (PinchedRing k) (PlaneRing k) :=
  inferInstanceAs (Algebra ↥(pinchedAlg k) (PlaneRing k))
instance : IsScalarTower k (PinchedRing k) (PlaneRing k) :=
  inferInstanceAs (IsScalarTower k ↥(pinchedAlg k) (PlaneRing k))

/-- The underlying polynomial of an element of `R`. -/
abbrev val (r : PinchedRing k) : PlaneRing k := (r : ↥(pinchedAlg k)).1

theorem val_mem (r : PinchedRing k) : val k r ∈ pinchedAlg k := (r : ↥(pinchedAlg k)).2

/-- The element of `R` given by a polynomial in the equalizer. -/
abbrev mk (h : PlaneRing k) (hh : h ∈ pinchedAlg k) : PinchedRing k :=
  (⟨h, hh⟩ : ↥(pinchedAlg k))

theorem val_injective : Function.Injective (val k) :=
  Subtype.val_injective (p := fun h => h ∈ pinchedAlg k)

theorem algebraMap_injective : Function.Injective (algebraMap (PinchedRing k) (PlaneRing k)) :=
  val_injective k

instance pinched_faithfulSMul : FaithfulSMul (PinchedRing k) (PlaneRing k) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (val_injective k)

theorem val_mem_iff (r : PinchedRing k) : evalP k (val k r) = evalN k (val k r) := val_mem k r

/-- `S` is integral over `R`: `h` is a root of
`(T - h(p₁))(T - h(p₂)) - (h - h(p₁))(h - h(p₂))`. -/
instance plane_isIntegral : Algebra.IsIntegral (PinchedRing k) (PlaneRing k) := by
  constructor
  intro h
  let a : k := aeval ![(2 : k), 0] h
  let b : k := aeval ![(-2 : k), 0] h
  let r : PlaneRing k := (h - C a) * (h - C b)
  have hr : r ∈ pinchedAlg k := by
    rw [mem_pinchedAlg_iff]
    simp [r, a, b]
  let c₁ : PinchedRing k := algebraMap k (PinchedRing k) (a + b)
  let c₀ : PinchedRing k := algebraMap k (PinchedRing k) (a * b) - mk k r hr
  refine ⟨Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀, ?_, ?_⟩
  · monicity!
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h1 : algebraMap (PinchedRing k) (PlaneRing k) c₁ = C (a + b) := rfl
    have h0 : algebraMap (PinchedRing k) (PlaneRing k) c₀ = C (a * b) - r := rfl
    rw [h1, h0]
    simp only [r, C_add, C_mul]
    ring

instance plane_moduleFinite : Module.Finite (PinchedRing k) (PlaneRing k) := by
  haveI : Algebra.FiniteType (PinchedRing k) (PlaneRing k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (PinchedRing k) (PlaneRing k)
  exact Algebra.IsIntegral.finite

/-- `R` is a finitely generated `k`-algebra. -/
instance pinched_finiteType [CharZero k] : Algebra.FiniteType k (PinchedRing k) := by
  change Algebra.FiniteType k ↥(pinchedAlg k)
  rw [← Subalgebra.fg_iff_finiteType, ← adjoin_generators_eq k]
  have hfin : (generators k).Finite := by
    unfold generators
    exact Set.toFinite _
  classical
  exact ⟨hfin.toFinset, by simp⟩

instance pinched_isNoetherianRing [CharZero k] : IsNoetherianRing (PinchedRing k) :=
  Algebra.FiniteType.isNoetherianRing k (PinchedRing k)

end Structure

section Conductor

variable (k : Type u) [Field k]

/-- The maximal ideal of `ν(a, 0)`. -/
def mPoint (a : k) : Ideal (PinchedRing k) :=
  RingHom.ker ((aeval ![a, 0]).toRingHom.comp (algebraMap (PinchedRing k) (PlaneRing k)))

theorem mem_mPoint_iff (a : k) (h : PinchedRing k) :
    h ∈ mPoint k a ↔ aeval ![a, 0] (val k h) = 0 := Iff.rfl

instance mPoint_isMaximal (a : k) : (mPoint k a).IsMaximal := by
  unfold mPoint
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  refine ⟨algebraMap k (PinchedRing k) c, ?_⟩
  change aeval ![a, 0] (algebraMap k (PlaneRing k) c) = c
  simp

/-- The maximal ideal `𝔪_o` of the glued point `o = ν(±2, 0)`. -/
abbrev oIdeal : Ideal (PinchedRing k) := mPoint k 2

/-- **The conductor**: an element of `𝔪_o` multiplies `S` into `R`. -/
theorem conductor (h : PinchedRing k) (hh : h ∈ oIdeal k) (s : PlaneRing k) :
    ∃ a : PinchedRing k, algebraMap _ (PlaneRing k) a = algebraMap _ (PlaneRing k) h * s := by
  have h1 : aeval ![(2 : k), 0] (val k h) = 0 := hh
  have h2 := val_mem_iff k h
  refine ⟨mk k (val k h * s) ?_, rfl⟩
  change evalP k _ = evalN k _
  rw [map_mul, map_mul, ← h2]
  change aeval ![(2 : k), 0] (val k h) * _ = aeval ![(2 : k), 0] (val k h) * _
  rw [h1, zero_mul, zero_mul]

/-- For `0 ≠ c ∈ 𝔪_o`, `S_c` is the localization `R_c`. -/
theorem isLocalization_away_of_mem_oIdeal (c : PinchedRing k) (hc : c ∈ oIdeal k)
    (h0 : c ≠ 0) :
    IsLocalization.Away c (Localization.Away (algebraMap (PinchedRing k) (PlaneRing k) c)) := by
  refine isLocalization_of_conductor (algebraMap_injective k) _
    (Submonoid.powers (algebraMap _ (PlaneRing k) c)) _ ?_ ?_ c (conductor k c hc) ?_
  · exact powers_le_nonZeroDivisors_of_noZeroDivisors
      ((map_ne_zero_iff _ (algebraMap_injective k)).mpr h0)
  · rintro m ⟨n, rfl⟩
    exact ⟨n, by simp⟩
  · rintro a u ⟨n, rfl⟩ hu
    refine ⟨n + 1, algebraMap_injective k ?_⟩
    rw [hu, map_pow, pow_succ']

end Conductor

section Schemes

variable (k : Type u) [Field k]

/-- The surface `X = Spec R`. -/
abbrev pinchedPlane : Scheme.{u} := Spec (.of (PinchedRing k))

/-- The map `ν : 𝔸² → X` induced by `R ⊆ k[z, w]`. -/
def nu : plane k ⟶ pinchedPlane k :=
  Spec.map (CommRingCat.ofHom (algebraMap (PinchedRing k) (PlaneRing k)))

instance nu_isFinite : IsFinite (nu k) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

instance nu_surjective : Surjective (nu k) := by
  constructor
  exact (algebraMap_isIntegral_iff.mpr inferInstance :
    (algebraMap (PinchedRing k) (PlaneRing k)).IsIntegral).comap_surjective
      (algebraMap_injective k)

theorem nu_apply_asIdeal (P : plane k) :
    (nu k P).asIdeal = P.asIdeal.comap (algebraMap (PinchedRing k) (PlaneRing k)) := rfl

/-- The base change of `ν` along `Spec R_c → X` is `Spec S_c → Spec R_c`. -/
theorem nu_isPullback_away (c : PinchedRing k) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (algebraMap (PlaneRing k) (Localization.Away (algebraMap _ (PlaneRing k) c)))))
      (Spec.map (CommRingCat.ofHom (Localization.awayMap (algebraMap _ (PlaneRing k)) c)))
      (nu k)
      (Spec.map (CommRingCat.ofHom (algebraMap (PinchedRing k) (Localization.Away c)))) :=
  isPullback_awayMap (algebraMap (PinchedRing k) (PlaneRing k)) c

/-- **`ν` is an isomorphism over `D(c)`** for `0 ≠ c ∈ 𝔪_o`. -/
theorem nu_away_isIso (c : PinchedRing k) (hc : c ∈ oIdeal k) (h0 : c ≠ 0) :
    IsIso (Spec.map (CommRingCat.ofHom
      (Localization.awayMap (algebraMap _ (PlaneRing k)) c))) := by
  haveI := isLocalization_away_of_mem_oIdeal k c hc h0
  let e : Localization.Away c ≃ₐ[PinchedRing k]
      Localization.Away (algebraMap _ (PlaneRing k) c) :=
    IsLocalization.algEquiv (Submonoid.powers c) _ _
  have he : Localization.awayMap (algebraMap _ (PlaneRing k)) c = e.toRingEquiv.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers c)
    ext r
    simp only [RingHom.comp_apply, Localization.awayMap, IsLocalization.Away.map,
      IsLocalization.map_eq]
    change _ = e (algebraMap _ _ r)
    rw [AlgEquiv.commutes]
    exact IsScalarTower.algebraMap_apply _ (PlaneRing k) _ r
  rw [he]
  exact (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso e.toRingEquiv).op).isIso_hom

end Schemes

section Ambient

variable (k : Type u) [Field k]

/-- `f* : R → R`, the restriction of `f̃* : h ↦ h(z², w²)`. -/
def fStar : PinchedRing k →+* PinchedRing k where
  toFun r := mk k (squaringMap k (val k r)) (squaringMap_mem k _)
  map_one' := by apply val_injective; exact map_one (squaringMap k)
  map_mul' a b := by apply val_injective; exact map_mul (squaringMap k) _ _
  map_zero' := by apply val_injective; exact map_zero (squaringMap k)
  map_add' a b := by apply val_injective; exact map_add (squaringMap k) _ _

theorem val_fStar (r : PinchedRing k) : val k (fStar k r) = squaringMap k (val k r) := rfl

/-- The map `f : X → X` induced by `(z, w) ↦ (z², w²)`. -/
def ambientMap : pinchedPlane k ⟶ pinchedPlane k := Spec.map (CommRingCat.ofHom (fStar k))

/-- `f ∘ ν = ν ∘ f̃`. -/
theorem planeSquaring_nu : planeSquaring k ≫ nu k = nu k ≫ ambientMap k := by
  unfold planeSquaring ambientMap nu
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem ambientMap_nu (P : plane k) : ambientMap k (nu k P) = nu k (planeSquaring k P) := by
  rw [← Scheme.Hom.comp_apply, ← planeSquaring_nu, Scheme.Hom.comp_apply]

theorem fStar_injective : Function.Injective (fStar k) := by
  intro a b h
  apply val_injective
  exact squaringMap_injective k (congrArg (val k) h)

theorem fStar_comp_algebraMap :
    (fStar k).comp (algebraMap k (PinchedRing k)) = algebraMap k (PinchedRing k) := by
  ext c
  apply val_injective
  exact (squaringMap k).commutes c

/-- `k[z, w]` is integral over `R` through `f*`: `z⁴ = f*(z²)`, `w² = f*(w)`. -/
theorem plane_isIntegralElem_over_f (p : PlaneRing k) :
    ((algebraMap (PinchedRing k) (PlaneRing k)).comp (fStar k)).IsIntegralElem p := by
  let φ := (algebraMap (PinchedRing k) (PlaneRing k)).comp (fStar k)
  have hX0 : φ.IsIntegralElem (X 0 : PlaneRing k) := by
    refine ⟨Polynomial.X ^ 4 - Polynomial.C (mk k (X 0 ^ 2) (z_sq_mem k)),
      Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change (X 0 : PlaneRing k) ^ 4 - squaringMap k (X 0 ^ 2) = 0
    simp only [map_pow, squaringMap_X0]
    ring
  have hX1 : φ.IsIntegralElem (X 1 : PlaneRing k) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (mk k (X 1) (w_mem k)),
      Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change (X 1 : PlaneRing k) ^ 2 - squaringMap k (X 1) = 0
    simp
  have hC (a : k) : φ.IsIntegralElem (C a) := by
    have h := RingHom.isIntegralElem_map φ (x := algebraMap k (PinchedRing k) a)
    have hφ : φ (algebraMap k (PinchedRing k) a) = C a := by
      change val k (fStar k (algebraMap k (PinchedRing k) a)) = C a
      rw [← RingHom.comp_apply, fStar_comp_algebraMap]
      rfl
    rwa [hφ] at h
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => exact RingHom.IsIntegralElem.add φ hp hq
  | mul_X p i hp =>
      fin_cases i
      · exact RingHom.IsIntegralElem.mul φ hp hX0
      · exact RingHom.IsIntegralElem.mul φ hp hX1

variable [CharZero k]

/-- `f* : R → R` is finite. -/
theorem fStar_finite : (fStar k).Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨?_, ?_⟩
  · intro r
    obtain ⟨P, hP, hev⟩ := plane_isIntegralElem_over_f k (val k r)
    refine ⟨P, hP, ?_⟩
    apply val_injective
    change algebraMap (PinchedRing k) (PlaneRing k) (P.eval₂ (fStar k) r) =
      algebraMap (PinchedRing k) (PlaneRing k) 0
    rw [Polynomial.hom_eval₂, map_zero]
    exact hev
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (PinchedRing k))
    rw [fStar_comp_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- **`f` is finite.** -/
instance ambientMap_isFinite : IsFinite (ambientMap k) :=
  (IsFinite.SpecMap_iff (CommRingCat.ofHom (fStar k))).mpr (fStar_finite k)

/-- **`f` is surjective.** -/
instance ambientMap_surjective : Surjective (ambientMap k) := by
  constructor
  exact (fStar_finite k).to_isIntegral.comap_surjective (fStar_injective k)

instance ambientMap_isDominant : IsDominant (ambientMap k) := inferInstance

end Ambient

/-! ### The localization squares comparing `f` with `f̃` away from `o` -/

section Squares

variable (k : Type u) [Field k] [CharZero k]

theorem fStar_mem_oIdeal {c : PinchedRing k} (hc : c ∈ mPoint k 4) : fStar k c ∈ oIdeal k := by
  change aeval ![(2 : k), 0] (squaringMap k (val k c)) = 0
  have : aeval ![(2 : k), 0] (squaringMap k (val k c)) = aeval ![(4 : k), 0] (val k c) := by
    rw [Pcf.Examples.CharZeroPaperPinched.squaringMap, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval]
    congr 2
    funext i
    fin_cases i <;> norm_num
  rw [this]
  exact hc

/-- `Spec R_c → X`. -/
abbrev jX (c : PinchedRing k) : Spec (.of (Localization.Away c)) ⟶ pinchedPlane k :=
  Spec.map (CommRingCat.ofHom (algebraMap (PinchedRing k) (Localization.Away c)))

/-- `f` over `D(c)`. -/
abbrev fC (c : PinchedRing k) :
    Spec (.of (Localization.Away (fStar k c))) ⟶ Spec (.of (Localization.Away c)) :=
  Spec.map (CommRingCat.ofHom (Localization.awayMap (fStar k) c))

/-- `ν` over `D(c)`. -/
abbrev uC (c : PinchedRing k) :
    Spec (.of (Localization.Away (algebraMap (PinchedRing k) (PlaneRing k) c))) ⟶
      Spec (.of (Localization.Away c)) :=
  Spec.map (CommRingCat.ofHom (Localization.awayMap (algebraMap _ (PlaneRing k)) c))

theorem sq1 (c : PinchedRing k) :
    IsPullback (jX k (fStar k c)) (fC k c) (ambientMap k) (jX k c) :=
  isPullback_awayMap (fStar k) c

theorem sq2_comm (c : PinchedRing k) :
    uC k (fStar k c) ≫ fC k c =
      fP k (algebraMap (PinchedRing k) (PlaneRing k) c) ≫ uC k c := by
  unfold uC fC fP
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers c)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc,
    Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_comp]
  simp only [← RingHom.comp_assoc, IsLocalization.map_comp]
  change _ = ((Localization.awayMap (sqRing k) (algebraMap _ (PlaneRing k) c)).comp
      (Localization.awayMap (algebraMap (PinchedRing k) (PlaneRing k)) c)).comp
          (algebraMap (PinchedRing k) (Localization.Away c))
  simp only [Localization.awayMap, IsLocalization.Away.map]
  conv_rhs => rw [RingHom.comp_assoc, IsLocalization.map_comp, ← RingHom.comp_assoc,
    IsLocalization.map_comp]
  exact RingHom.ext fun r => rfl

theorem sq2 (c : PinchedRing k) (hc : c ∈ oIdeal k) (hfc : fStar k c ∈ oIdeal k)
    (h0 : c ≠ 0) :
    IsPullback (uC k (fStar k c)) (fP k (algebraMap (PinchedRing k) (PlaneRing k) c))
      (fC k c) (uC k c) := by
  have : IsIso (uC k c) := nu_away_isIso k c hc h0
  have : IsIso (uC k (fStar k c)) := nu_away_isIso k _ hfc
    (fun h => h0 (fStar_injective k (h.trans (map_zero _).symm)))
  exact IsPullback.of_horiz_isIso ⟨sq2_comm k c⟩

theorem nu_jP (c : PinchedRing k) :
    jP k (algebraMap (PinchedRing k) (PlaneRing k) c) ≫ nu k = uC k c ≫ jX k c :=
  (nu_isPullback_away k c).w

/-- **Fibres.** If `c ∈ 𝔪_o ∩ 𝔪_{ν(4,0)}` avoids `y`, the fibre of `f` over `y` is reduced iff
the fibre of `f̃` over any `ỹ` with `ν(ỹ) = y` is. -/
theorem fiber_isReduced_iff_plane (y : pinchedPlane k) (y' : plane k) (hy' : nu k y' = y)
    (c : PinchedRing k) (hc2 : c ∈ oIdeal k) (hc4 : c ∈ mPoint k 4) (hcy : c ∉ y.asIdeal) :
    IsReduced ((ambientMap k).fiber y) ↔ IsReduced ((planeSquaring k).fiber y') := by
  have hfc := fStar_mem_oIdeal k hc4
  have h0 : c ≠ 0 := by rintro rfl; exact hcy y.asIdeal.zero_mem
  have hcE' : algebraMap (PinchedRing k) (PlaneRing k) c ∉ y'.asIdeal := by
    intro h; apply hcy; rw [← hy']; exact h
  obtain ⟨z, rfl⟩ := mem_range_jP k _ y' hcE'
  have hE : jX k c (uC k c z) = y := by
    rw [← hy', ← Scheme.Hom.comp_apply, ← nu_jP, Scheme.Hom.comp_apply]
  have h1 := fiber_isReduced_iff_of_isPullback (sq1 k c) (uC k c z)
  have : IsIso (uC k c) := nu_away_isIso k c hc2 h0
  have h2 := fiber_isReduced_iff_of_isPullback (sq2 k c hc2 hfc h0) z
  have h3 := fiber_isReduced_iff_of_isPullback (sq3 k (algebraMap _ (PlaneRing k) c)) z
  rw [hE] at h1
  exact h1.symm.trans (h2.symm.trans h3)

/-- **Stalks.** If `c ∈ 𝔪_o ∩ 𝔪_{ν(4,0)}` and `f*(c) ∉ x`, the stalk map of `f` at `x` is
formally étale iff that of `f̃` at any `x̃` with `ν(x̃) = x` is. -/
theorem stalk_formallyEtale_iff_plane (x : pinchedPlane k) (x' : plane k) (hx' : nu k x' = x)
    (c : PinchedRing k) (hc2 : c ∈ oIdeal k) (hc4 : c ∈ mPoint k 4)
    (hcx : fStar k c ∉ x.asIdeal) :
    ((ambientMap k).stalkMap x).hom.FormallyEtale ↔
      ((planeSquaring k).stalkMap x').hom.FormallyEtale := by
  have hfc := fStar_mem_oIdeal k hc4
  have h0 : c ≠ 0 := by
    rintro rfl; exact hcx (by rw [map_zero]; exact x.asIdeal.zero_mem)
  have hfcD' : sqRing k (algebraMap (PinchedRing k) (PlaneRing k) c) ∉ x'.asIdeal := by
    intro h; apply hcx; rw [← hx']; exact h
  obtain ⟨y, rfl⟩ := mem_range_jP k _ x' hfcD'
  have : IsIso (uC k c) := nu_away_isIso k c hc2 h0
  have : IsIso (uC k (fStar k c)) := nu_away_isIso k _ hfc
    (fun h => h0 (fStar_injective k (h.trans (map_zero _).symm)))
  have e : jP k (sqRing k (algebraMap (PinchedRing k) (PlaneRing k) c)) ≫ nu k =
      uC k (fStar k c) ≫ jX k (fStar k c) := nu_jP k (fStar k c)
  have hD : jX k (fStar k c) (uC k (fStar k c) y) = x := by
    rw [← hx', ← Scheme.Hom.comp_apply, e]
    rfl
  have hA := stalk_formallyEtale_iff_of_comm (sq1 k c).w (uC k (fStar k c) y)
  have hB := stalk_formallyEtale_iff_of_comm (sq2 k c hc2 hfc h0).w y
  have hC := stalk_formallyEtale_iff_of_comm (sq3 k (algebraMap _ (PlaneRing k) c)).w y
  rw [hD] at hA
  exact hA.symm.trans (hB.symm.trans hC)

/-- For a point `y ∉ {o, ν(4,0)}` there is `c ∈ 𝔪_o ∩ 𝔪_{ν(4,0)}` outside `y`. -/
theorem exists_good_element (y : pinchedPlane k) (h2 : ¬ oIdeal k ≤ y.asIdeal)
    (h4 : ¬ mPoint k 4 ≤ y.asIdeal) :
    ∃ c ∈ oIdeal k, c ∈ mPoint k 4 ∧ c ∉ y.asIdeal := by
  obtain ⟨a, ha, haE⟩ := Set.not_subset.mp h2
  obtain ⟨b, hb, hbE⟩ := Set.not_subset.mp h4
  refine ⟨a * b, Ideal.mul_mem_right _ _ ha, Ideal.mul_mem_left _ _ hb, ?_⟩
  intro hab
  rcases y.isPrime.mem_or_mem hab with h | h
  · exact haE h
  · exact hbE h

/-- `w ∈ R`. -/
def wElt : PinchedRing k := mk k (X 1) (w_mem k)

theorem wElt_mem_mPoint (a : k) : wElt k ∈ mPoint k a := by
  change aeval ![a, 0] (X 1 : PlaneRing k) = 0
  simp

end Squares

/-! ### `Branch₀(f) = Branch₁(f) = ν(V(z)) ∪ ν(V(w))` -/

section Branch

open Pcf.Examples.CharZeroPaperPinched (axisDivisor planeSquaring_reducedFiberBranch
  planeSquaring_X_mem)

variable (k : Type u) [Field k] [CharZero k]

instance pinched_residueField_charZero (x : pinchedPlane k) :
    CharZero ((pinchedPlane k).residueField x) :=
  charZero_residueField_Spec k (PinchedRing k) x

instance ambientMap_locallyOfFinitePresentation : LocallyOfFinitePresentation (ambientMap k) :=
  inferInstance

/-- The curve `ν(V(X_i))`: `i = 0` is `ν(V(z))`, `i = 1` is `ν(V(w))`. -/
def lineSet (i : Fin 2) : Set (pinchedPlane k) :=
  nu k '' {P : plane k | (X i : PlaneRing k) ∈ P.asIdeal}

theorem closure_axis (i : Fin 2) :
    closure ({(axisDivisor k i).1} : Set (plane k)) =
      {P : plane k | (X i : PlaneRing k) ∈ P.asIdeal} := by
  ext P
  rw [← specializes_iff_mem_closure]
  refine (PrimeSpectrum.le_iff_specializes (axisDivisor k i).1 P).symm.trans ?_
  change Ideal.span {(X i : PlaneRing k)} ≤ P.asIdeal ↔ _
  rw [Ideal.span_le, Set.singleton_subset_iff]
  rfl

/-- `ν(V(X_i))` is the closure of the image of the generic point of `V(X_i)`. -/
theorem lineSet_eq_closure (i : Fin 2) :
    lineSet k i = closure {nu k (axisDivisor k i).1} := by
  rw [lineSet, ← closure_axis, ← Set.image_singleton,
    (nu k).isClosedMap.closure_image_eq_of_continuous (nu k).continuous]

theorem isClosed_lineSet (i : Fin 2) : IsClosed (lineSet k i) := by
  rw [lineSet_eq_closure]; exact isClosed_closure

theorem isIrreducible_lineSet (i : Fin 2) : IsIrreducible (lineSet k i) := by
  rw [lineSet_eq_closure]; exact isIrreducible_singleton.closure

/-- The element `(z² - 4)(z² - 16)` of `𝔪_o ∩ 𝔪_{ν(4,0)}`. -/
def cElt : PinchedRing k :=
  mk k ((X 0 ^ 2 - 4) * (X 0 ^ 2 - 16)) (by rw [mem_pinchedAlg_iff]; norm_num)

theorem cElt_mem_oIdeal : cElt k ∈ oIdeal k := by
  change aeval ![(2 : k), 0] ((X 0 ^ 2 - 4) * (X 0 ^ 2 - 16) : PlaneRing k) = 0
  simp; norm_num

theorem cElt_mem_mPoint_four : cElt k ∈ mPoint k 4 := by
  change aeval ![(4 : k), 0] ((X 0 ^ 2 - 4) * (X 0 ^ 2 - 16) : PlaneRing k) = 0
  simp; norm_num

theorem cElt_notMem_axis (i : Fin 2) : cElt k ∉ (nu k (axisDivisor k i).1).asIdeal := by
  intro h
  change ((X 0 ^ 2 - 4) * (X 0 ^ 2 - 16) : PlaneRing k) ∈ Ideal.span {(X i : PlaneRing k)}
    at h
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h
  have := congrArg (aeval ![(0 : k), 0]) hq
  fin_cases i <;> simp at this

/-- The generic point of `ν(V(X_i))` lies in `Branch₀(f)`: the fibre of `f` over it is the
fibre of `f̃` over the generic point of `V(X_i)`, which is not reduced. -/
theorem nu_axis_mem_branchZero (i : Fin 2) :
    nu k (axisDivisor k i).1 ∈ schemeBranchZeroFull (ambientMap k) := by
  rw [mem_schemeBranchZeroFull_iff_not_isReduced_fiber,
    fiber_isReduced_iff_plane k _ _ rfl (cElt k) (cElt_mem_oIdeal k) (cElt_mem_mPoint_four k)
      (cElt_notMem_axis k i)]
  have hmem : axisDivisor k i ∈ schemeReducedFiberBranch (planeSquaring k) := by
    rw [planeSquaring_reducedFiberBranch]
    fin_cases i <;> simp
  exact hmem

theorem lineSet_subset_branchZero (i : Fin 2) :
    lineSet k i ⊆ schemeBranchZeroFull (ambientMap k) := by
  rw [lineSet_eq_closure]
  exact (isClosed_schemeBranchZeroFull _).closure_subset_iff.2
    (Set.singleton_subset_iff.2 (nu_axis_mem_branchZero k i))

theorem X_mem_of_planeSquaring (i : Fin 2) (P : plane k)
    (h : (X i : PlaneRing k) ∈ (planeSquaring k P).asIdeal) : (X i : PlaneRing k) ∈ P.asIdeal := by
  change squaringMap k (X i) ∈ P.asIdeal at h
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, squaringMap_X0] at h
    exact P.isPrime.mem_of_pow_mem 2 h
  · simp only [Fin.mk_one, Fin.isValue, squaringMap_X1] at h
    exact P.isPrime.mem_of_pow_mem 2 h

theorem planeSquaring_eq_Hs :
    planeSquaring k = Pcf.Examples.PaperP.FrobeniusPinchingNormalization.Hs k := rfl

/-- **`Crit₁(f) ⊆ ν(V(z)) ∪ ν(V(w))`.** Off the two curves, neither `x` nor `f(x)` is `o` or
`ν(4,0)`, so near `x` the map `f` is `f̃`, which is étale off `V(zw)`. -/
theorem critOne_subset (x : pinchedPlane k) (hx : x ∈ schemeCriticalOneFull (ambientMap k)) :
    x ∈ lineSet k 0 ∪ lineSet k 1 := by
  by_contra h
  rw [Set.mem_union, not_or] at h
  obtain ⟨x', rfl⟩ := (nu k).surjective x
  have hz : (X 0 : PlaneRing k) ∉ x'.asIdeal := fun h0 ↦ h.1 ⟨x', h0, rfl⟩
  have hw : (X 1 : PlaneRing k) ∉ x'.asIdeal := fun h1 ↦ h.2 ⟨x', h1, rfl⟩
  have hwf : wElt k ∉ (ambientMap k (nu k x')).asIdeal := by
    change squaringMap k (X 1) ∉ x'.asIdeal
    rw [squaringMap_X1]
    exact fun h2 ↦ hw (x'.isPrime.mem_of_pow_mem 2 h2)
  obtain ⟨c, hc2, hc4, hcy⟩ := exists_good_element k (ambientMap k (nu k x'))
    (fun hle ↦ hwf (hle (wElt_mem_mPoint k 2))) (fun hle ↦ hwf (hle (wElt_mem_mPoint k 4)))
  apply hx
  rw [stalk_formallyEtale_iff_plane k _ x' rfl c hc2 hc4 hcy, planeSquaring_eq_Hs]
  exact Pcf.Examples.PaperP.FrobeniusPinchingPCF.Hs_stalk_formallyEtale k two_ne_zero x' hz hw

/-- **Both curves are invariant**: `f(ν(V(X_i))) = ν(V(X_i))`. -/
theorem image_lineSet (i : Fin 2) : ambientMap k '' lineSet k i = lineSet k i := by
  ext y
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨planeSquaring k P, planeSquaring_X_mem k i P hP, (ambientMap_nu k P).symm⟩
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨P', rfl⟩ := (planeSquaring k).surjective P
    exact ⟨nu k P', ⟨P', X_mem_of_planeSquaring k i P' hP, rfl⟩, ambientMap_nu k P'⟩

/-- `ν(V(z)) ∪ ν(V(w))`. -/
abbrev lines : Set (pinchedPlane k) := lineSet k 0 ∪ lineSet k 1

theorem isClosed_lines : IsClosed (lines k) := (isClosed_lineSet k 0).union (isClosed_lineSet k 1)

theorem image_lines : ambientMap k '' lines k = lines k := by
  rw [Set.image_union, image_lineSet, image_lineSet]

theorem iterate_image_lines (n : ℕ) : (⇑(ambientMap k))^[n] '' lines k = lines k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ', Set.image_comp, ih, image_lines]

theorem branchOne_subset : schemeBranchOneFull (ambientMap k) ⊆ lines k := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← image_lines]
  exact ⟨x, critOne_subset k x hx, rfl⟩

/-- **`Branch₀(f) = ν(V(z)) ∪ ν(V(w))`.** -/
theorem branchZero_eq : schemeBranchZeroFull (ambientMap k) = lines k :=
  ((schemeBranchZeroFull_subset_one _).trans (branchOne_subset k)).antisymm
    (Set.union_subset (lineSet_subset_branchZero k 0) (lineSet_subset_branchZero k 1))

/-- **`Branch₁(f) = ν(V(z)) ∪ ν(V(w))`.** -/
theorem branchOne_eq : schemeBranchOneFull (ambientMap k) = lines k :=
  (branchOne_subset k).antisymm
    ((branchZero_eq k).symm.subset.trans (schemeBranchZeroFull_subset_one _))

theorem postcritical_lines : schemePostcriticalFull (lines k) (ambientMap k) = lines k := by
  simp only [schemePostcriticalFull, iterate_image_lines, Set.iUnion_const]

/-! #### The two curves are the components -/

/-- The closed point of `𝔸²` at `(a, b)`. -/
def planePt (a b : k) : plane k :=
  ⟨RingHom.ker (aeval ![a, b]).toRingHom, RingHom.ker_isPrime _⟩

theorem X_mem_of_mem_lineSet (i : Fin 2) (P : plane k) (h : nu k P ∈ lineSet k i) :
    (X i : PlaneRing k) ∈ P.asIdeal := by
  obtain ⟨P', hP', hPP'⟩ := h
  have hsq : (X i : PlaneRing k) ^ 2 ∈ pinchedAlg k := by
    fin_cases i
    · exact z_sq_mem k
    · simp [mem_pinchedAlg_iff]
  have h1 : mk k _ hsq ∈ (nu k P').asIdeal := by
    change (X i : PlaneRing k) ^ 2 ∈ P'.asIdeal
    exact P'.asIdeal.pow_mem_of_mem hP' 2 two_pos
  rw [hPP'] at h1
  exact P.isPrime.mem_of_pow_mem 2 h1

theorem lineSet_not_subset {i j : Fin 2} (hij : i ≠ j) : ¬ lineSet k i ⊆ lineSet k j := by
  intro h
  let P : plane k := planePt k (if i = 0 then 0 else 1) (if i = 0 then 1 else 0)
  have hi : (X i : PlaneRing k) ∈ P.asIdeal := by
    change aeval _ (X i : PlaneRing k) = 0
    fin_cases i <;> simp
  have hj := X_mem_of_mem_lineSet k j P (h ⟨P, hi, rfl⟩)
  change aeval _ (X j : PlaneRing k) = 0 at hj
  fin_cases i <;> fin_cases j <;> simp at hj hij

/-- **The components of `ν(V(z)) ∪ ν(V(w))` are the two curves.** -/
theorem componentsOf_lines : componentsOf (lines k) = {lineSet k 0, lineSet k 1} := by
  have hSi : ∀ t ∈ ({lineSet k 0, lineSet k 1} : Set (Set (pinchedPlane k))),
      IsIrreducible t := by
    rintro t (rfl | rfl) <;> exact isIrreducible_lineSet k _
  have hSc : ∀ t ∈ ({lineSet k 0, lineSet k 1} : Set (Set (pinchedPlane k))), IsClosed t := by
    rintro t (rfl | rfl) <;> exact isClosed_lineSet k _
  have hSf : ({lineSet k 0, lineSet k 1} : Set (Set (pinchedPlane k))).Finite :=
    (Set.finite_singleton _).insert _
  have hBS : lines k = ⋃₀ {lineSet k 0, lineSet k 1} := by simp
  refine (componentsOf_subset_of_eq_sUnion hSi hSc hSf hBS).antisymm ?_
  have key : ∀ i j : Fin 2, i ≠ j → lineSet k i ∈ componentsOf (lines k) := by
    intro i j hij
    have hi : lineSet k i ∈ ({lineSet k 0, lineSet k 1} : Set (Set (pinchedPlane k))) := by
      fin_cases i <;> simp
    obtain ⟨D, hD, hiD⟩ := exists_mem_componentsOf_of_eq_sUnion hSi hSc hSf hBS hi
    have hD' := componentsOf_subset_of_eq_sUnion hSi hSc hSf hBS hD
    rcases hD' with rfl | rfl
    · fin_cases i
      · exact hD
      · exact absurd hiD (lineSet_not_subset k (by decide))
    · fin_cases i
      · exact absurd hiD (lineSet_not_subset k (by decide))
      · exact hD
  rintro t (rfl | rfl)
  · exact key 0 1 (by decide)
  · exact key 1 0 (by decide)

instance pinchedPlane_noetherianSpace : TopologicalSpace.NoetherianSpace (pinchedPlane k) :=
  inferInstance

end Branch

/-! ### The invariant divisor `B = ν(V(w))` and `g = f|_B` -/

section Divisor

open Pcf.Examples.CharZeroPaperPinched (NodalRing nodalParam nodalParam_injective
  mem_range_nodalParam_iff nodalParam_eval_two nodalParam_gStar gStar gStar_injective gScheme
  nodalCurve axisDivisor)

variable (k : Type u) [Field k] [CharZero k]

/-- `h ↦ h(z, 0)`. -/
def planeToLine : PlaneRing k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 0]

theorem eval_planeToLine (a : k) (h : PlaneRing k) :
    (planeToLine k h).eval a = aeval ![a, 0] h := by
  change Polynomial.aeval a (aeval _ h) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp

theorem planeToLine_mem_range (h : PinchedRing k) :
    planeToLine k (val k h) ∈ (nodalParam k).range := by
  rw [mem_range_nodalParam_iff, eval_planeToLine, eval_planeToLine]
  exact val_mem k h

/-- The restriction `R → R_B`, `h ↦ h(z, 0)`, with `R_B = k[b,d]/(d² - b(b-4)²)`
identified with `{p ∈ k[z] : p(2) = p(-2)}` by `nodalParam`. -/
def restrB : PinchedRing k →+* NodalRing k :=
  (AlgEquiv.ofInjective (nodalParam k) (nodalParam_injective k)).symm.toRingEquiv.toRingHom.comp
    (((planeToLine k : PlaneRing k →+* Polynomial k).comp
      (algebraMap (PinchedRing k) (PlaneRing k))).codRestrict (nodalParam k).range
        (planeToLine_mem_range k))

theorem nodalParam_restrB (h : PinchedRing k) :
    nodalParam k (restrB k h) = planeToLine k (val k h) := by
  have := (AlgEquiv.ofInjective (nodalParam k) (nodalParam_injective k)).apply_symm_apply
    ⟨planeToLine k (val k h), planeToLine_mem_range k h⟩
  exact congrArg Subtype.val this

/-- Every `p` with `p(2) = p(-2)` is the restriction of `p(z) ∈ R`. -/
theorem restrB_surjective : Function.Surjective (restrB k) := by
  intro n
  let p := nodalParam k n
  have hp : aeval ![(2 : k), 0] (Polynomial.aeval (X 0 : PlaneRing k) p) =
      aeval ![(-2 : k), 0] (Polynomial.aeval (X 0 : PlaneRing k) p) := by
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
    simpa using nodalParam_eval_two k n
  refine ⟨mk k (Polynomial.aeval (X 0 : PlaneRing k) p) hp, nodalParam_injective k ?_⟩
  rw [nodalParam_restrB]
  change planeToLine k (Polynomial.aeval (X 0 : PlaneRing k) p) = p
  rw [← Polynomial.aeval_algHom_apply]
  simp [planeToLine]

theorem restrB_fStar (h : PinchedRing k) : restrB k (fStar k h) = gStar k (restrB k h) := by
  apply nodalParam_injective k
  rw [nodalParam_restrB, nodalParam_gStar, nodalParam_restrB, val_fStar,
    Polynomial.comp_eq_aeval]
  change aeval _ (aeval _ (val k h)) = Polynomial.aeval _ (aeval _ (val k h))
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp

/-- The closed immersion `ι : B → X`. -/
def curveImmersion : nodalCurve k ⟶ pinchedPlane k :=
  Spec.map (CommRingCat.ofHom (restrB k))

instance curveImmersion_isClosedImmersion : IsClosedImmersion (curveImmersion k) :=
  IsClosedImmersion.spec_of_surjective _ (restrB_surjective k)

/-- **`g` is the restriction of `f` to `B`**: `g ≫ ι = ι ≫ f`. -/
theorem gScheme_curveImmersion :
    gScheme k ≫ curveImmersion k = curveImmersion k ≫ ambientMap k := by
  unfold gScheme curveImmersion ambientMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro h
  exact (restrB_fStar k h).symm

/-- The generic point of `B` in `X`. -/
def bPoint : pinchedPlane k := ⟨RingHom.ker (restrB k), RingHom.ker_isPrime _⟩

theorem sub_mem_span_w (h : PlaneRing k) :
    h - Polynomial.aeval (X 0) (planeToLine k h) ∈ Ideal.span {(X 1 : PlaneRing k)} := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [planeToLine]
  | add p q hp hq =>
    convert Ideal.add_mem _ hp hq using 1
    simp only [map_add]; ring
  | mul_X p i hp =>
    fin_cases i
    · convert Ideal.mul_mem_right (X 0) _ hp using 1
      simp [planeToLine]; ring
    · have : planeToLine k (p * X 1) = 0 := by simp [planeToLine]
      rw [Fin.mk_one, this, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem planeToLine_eq_zero_iff (h : PlaneRing k) :
    planeToLine k h = 0 ↔ h ∈ Ideal.span {(X 1 : PlaneRing k)} := by
  constructor
  · intro hh
    have := sub_mem_span_w k h
    rwa [hh, map_zero, sub_zero] at this
  · intro hh
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hh
    simp [planeToLine]

/-- **`B = ν(V(w))`**: the generic point of `B` is the image of the generic point of `V(w)`. -/
theorem nu_axis_one : nu k (axisDivisor k 1).1 = bPoint k := by
  apply PrimeSpectrum.ext
  ext h
  change val k h ∈ Ideal.span {(X 1 : PlaneRing k)} ↔ restrB k h = 0
  rw [← planeToLine_eq_zero_iff, ← nodalParam_restrB,
    map_eq_zero_iff _ (nodalParam_injective k)]

theorem range_curveImmersion : Set.range (curveImmersion k) = closure {bPoint k} := by
  change Set.range (PrimeSpectrum.comap (restrB k)) = _
  rw [range_comap_of_surjective _ _ (restrB_surjective k)]
  change _ = closure ({(show PrimeSpectrum (PinchedRing k) from bPoint k)} :
    Set (PrimeSpectrum (PinchedRing k)))
  rw [PrimeSpectrum.closure_singleton]
  rfl

/-- **`ι(B) = ν(V(w))`.** -/
theorem range_curveImmersion_eq_lineSet : Set.range (curveImmersion k) = lineSet k 1 := by
  rw [range_curveImmersion, lineSet_eq_closure, nu_axis_one]

/-- **`f(B) = B`** (generic point). -/
theorem ambientMap_bPoint : ambientMap k (bPoint k) = bPoint k := by
  apply PrimeSpectrum.ext
  ext h
  change restrB k (fStar k h) = 0 ↔ restrB k h = 0
  rw [restrB_fStar, map_eq_zero_iff _ (gStar_injective k)]

/-- **`B` is an integral effective divisor** (a codimension-one point of `X`). -/
def bDivisor : SchemeDivisorPoint (pinchedPlane k) :=
  ⟨bPoint k, by
    rw [← nu_axis_one]
    let x : PrimeSpectrum (PlaneRing k) := (axisDivisor k 1).1
    have h : x.asIdeal.height = 1 :=
      (idealHeight_eq_coheight (.of (PlaneRing k)) x).trans (axisDivisor k 1).2
    rw [← idealHeight_eq_coheight]
    change (x.asIdeal.under (PinchedRing k)).height = 1
    rw [height_under_eq_of_finite_of_finiteType k]
    exact h⟩

end Divisor

end FullRestrictionFails

/-! ## The statements of `prop:full-restriction-fails` -/

section Main

open FullRestrictionFails
open Pcf.Examples.CharZeroPaperPinched (gScheme pointQ orbitQ_injective axisDivisor)

variable (k : Type u) [Field k] [CharZero k]

/-- **`prop:full-restriction-fails` (2).** For `R = {h ∈ k[z,w] : h(2,0) = h(-2,0)}`,
`X = Spec R`, `f` induced by `(z,w) ↦ (z²,w²)` and `B = ν(V(w))`: `B` is an integral effective
divisor (`bDivisor`) with `f(B) = B`; `B` is the image of the closed immersion
`ι : Spec R_B → X` and `g = gScheme` (`p(z) ↦ p(z²)`) satisfies `g ≫ ι = ι ≫ f`; the point `Q`
(`z = 4`) is a component of `Branch₀(g)` and of `Branch₁(g)` with injective forward orbit, and
`g` is neither `0`-PCF nor `1`-PCF. -/
theorem fullRestrictionFails_divisor :
    (bDivisor k).1 = nu k (axisDivisor k 1).1 ∧
    ambientMap k '' lineSet k 1 = lineSet k 1 ∧
    ambientMap k (bDivisor k).1 = (bDivisor k).1 ∧
    IsClosedImmersion (curveImmersion k) ∧
    Set.range (curveImmersion k) = lineSet k 1 ∧
    gScheme k ≫ curveImmersion k = curveImmersion k ≫ ambientMap k ∧
    {pointQ k} ∈ componentsOf (schemeBranchZeroFull (gScheme k)) ∧
    {pointQ k} ∈ componentsOf (schemeBranchOneFull (gScheme k)) ∧
    Function.Injective (fun n : ℕ ↦ (gScheme k)^[n] (pointQ k)) ∧
    ¬ IsStarPCF (schemeBranchZeroFull (gScheme k)) (gScheme k) ∧
    ¬ IsStarPCF (schemeBranchOneFull (gScheme k)) (gScheme k) :=
  ⟨(nu_axis_one k).symm, image_lineSet k 1, ambientMap_bPoint k, inferInstance,
    range_curveImmersion_eq_lineSet k, gScheme_curveImmersion k,
    pointQ_mem_componentsOf_branchZero k, pointQ_mem_componentsOf_branchOne k,
    orbitQ_injective k, nodal_not_isStarPCF_branchZero k, nodal_not_isStarPCF_branchOne k⟩

/-- **`prop:full-restriction-fails` (1).** `f` is finite and surjective,
`PC₀(f) = PC₁(f) = Branch₀(f) = Branch₁(f) = ν(V(z)) ∪ ν(V(w))`, whose components are the two
curves, both invariant under `f`; and `f` is `0`-PCF and `1`-PCF. -/
theorem fullRestrictionFails_ambient :
    IsFinite (ambientMap k) ∧ Surjective (ambientMap k) ∧
    schemeBranchZeroFull (ambientMap k) = lineSet k 0 ∪ lineSet k 1 ∧
    schemeBranchOneFull (ambientMap k) = lineSet k 0 ∪ lineSet k 1 ∧
    schemePostcriticalFull (schemeBranchZeroFull (ambientMap k)) (ambientMap k) =
      lineSet k 0 ∪ lineSet k 1 ∧
    schemePostcriticalFull (schemeBranchOneFull (ambientMap k)) (ambientMap k) =
      lineSet k 0 ∪ lineSet k 1 ∧
    componentsOf (lineSet k 0 ∪ lineSet k 1) = {lineSet k 0, lineSet k 1} ∧
    ambientMap k '' lineSet k 0 = lineSet k 0 ∧ ambientMap k '' lineSet k 1 = lineSet k 1 ∧
    IsStarPCF (schemeBranchZeroFull (ambientMap k)) (ambientMap k) ∧
    IsStarPCF (schemeBranchOneFull (ambientMap k)) (ambientMap k) := by
  refine ⟨inferInstance, inferInstance, branchZero_eq k, branchOne_eq k, ?_, ?_,
    componentsOf_lines k, image_lineSet k 0, image_lineSet k 1, ?_, ?_⟩
  · rw [branchZero_eq]; exact postcritical_lines k
  · rw [branchOne_eq]; exact postcritical_lines k
  · rw [branchZero_eq]
    exact isStarPCF_of_isClosed_schemePostcriticalFull _ (isClosed_lines k)
      (by rw [postcritical_lines]; exact isClosed_lines k)
  · rw [branchOne_eq]
    exact isStarPCF_of_isClosed_schemePostcriticalFull _ (isClosed_lines k)
      (by rw [postcritical_lines]; exact isClosed_lines k)

end Main

end Pcf.PaperP
