/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.BranchZero
public import Pcf.PaperP.FullDivisorial
public import Pcf.Examples.PaperP.LociComparedTable
public import Pcf.Examples.PaperP.QuadricConeVertex
public import Pcf.Examples.PaperP.QuadricConeDivisorialBranch
public import Pcf.Examples.PaperP.QuadricConeWeightedBranch
public import Pcf.Bounding.Divisors
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.KrullDimension.PID

/-!
# Full versus divisorial loci in Example `ex:loci-compared`

`latex/paper-p.tex`, Example `ex:loci-compared`, the paragraph added on 2026-11-04 (working copy
of 2026-11-11). The older content of the example (Table `tab:loci`) is in
`Pcf.Examples.PaperP.LociComparedTable`. Over a field `k` of characteristic zero this file proves:

* (b) `node_mem_branchOneFull_not_mem_branchZeroFull`: for the normalization of the node
  `t ↦ (t² - 1, t³ - t)`, the node lies in the full `Branch₁` but not in the full `Branch₀`.
* (c) `cone_loci`: for the quotient `g : 𝔸² → 𝔸²/{±1}`, modelled as the actual scheme map
  `Spec k[u,v] → Spec k[x,y,z]/(xz - y²)`, `(x,y,z) ↦ (u², uv, v²)`
  (`QuadricConeAmbientFinite.schemeMap`):
  `g` is étale at every point other than the origin, the fibre ring over the vertex,
  `k[u,v]/(vertex)·k[u,v]`, is not reduced (it is `k[a,b]/(a²,ab,b²)`; only non-reducedness is
  proved), `Branch₀(g) = Branch₁(g) = {vertex}`, and `Branch(g)` (the library's
  `weightedBranchLocus`), `Branch₀^div(g)` and `Branch₁^div(g)` are empty. Hence
  `cone_branchZeroFull_ne_divisorial` and `cone_criticalZeroFull_ne_divisorial`:
  `Branch₀ ≠ Branch₀^div` and `Crit₀ ≠ Crit₀^div`, although the source is normal (regular) and
  `g` is finite and surjective; so regularity of the target in `prop:full-divisorial` cannot be
  dropped; `cone_not_regular` derives from `prop:full-divisorial` itself that the cone is not
  regular.
* (a) `cusp_full_eq_divisorial`, `node_full_eq_divisorial`, `projection_full_eq_divisorial`:
  for the three curve maps of the table, `Branchᵢ = Branchᵢ^div`, `i = 0, 1`.

Conventions: `Branch₀`, `Branch₁` are `schemeBranchZeroFull`, `schemeBranchOneFull`
(`Pcf.PaperP.FullLoci`); `Branchᵢ^div` is `⋃₀ divisorsIn (Branchᵢ)`, the union of the closures
`closure {E}` of the codimension-one points `E` with `closure {E} ⊆ Branchᵢ`
(`Pcf.PaperP.BranchZero`, as in `Pcf.PaperP.SixLoci`); `Crit₀^div` likewise on the source.

Not imported by `Pcf.lean` (2026-11-10 Lean loop). Build with
`lake build Pcf.PaperP.LociComparedFull`.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Pcf.PaperP

open Pcf.Examples.PaperP

/-! ### Generalities -/

/-- The residue fields of `Spec R` for a `k`-algebra `R` have characteristic zero. -/
theorem charZero_residueField_spec (k : Type u) [Field k] [CharZero k] (R : Type u)
    [CommRing R] [Algebra k R] (p : Spec (.of R)) :
    CharZero ((Spec (.of R)).residueField p) :=
  charZero_of_injective_ringHom
    (((Scheme.Spec.residueFieldIso (.of R) p).inv.hom).comp
      ((algebraMap R p.asIdeal.ResidueField).comp (algebraMap k R))).injective

/-- A closed set all of whose points have coheight one is the union of the integral effective
divisors it contains. -/
theorem eq_sUnion_divisorsIn_of_forall_coheight {Y : Scheme.{u}} {B : Set Y} (hB : IsClosed B)
    (h : ∀ y ∈ B, Order.coheight y = 1) : B = ⋃₀ divisorsIn B := by
  apply Set.Subset.antisymm
  · intro y hy
    exact ⟨closure {y}, ⟨⟨y, h y hy⟩, rfl,
      hB.closure_subset_iff.2 (Set.singleton_subset_iff.2 hy)⟩, subset_closure rfl⟩
  · exact Set.sUnion_subset fun D ⟨_, _, hDB⟩ ↦ hDB

/-- In a domain of Krull dimension at most one, a nonzero prime has coheight one. -/
theorem coheight_eq_one_of_ringKrullDim_le_one {R : Type u} [CommRing R] [IsDomain R]
    (hR : ringKrullDim R ≤ 1) (y : Spec (.of R)) (hy : y.asIdeal ≠ ⊥) :
    Order.coheight y = 1 := by
  rw [← idealHeight_eq_coheight]
  have h1 : y.asIdeal.height ≠ 0 := fun h ↦ hy (Ideal.height_eq_zero_iff_eq_bot.mp h)
  have h2 : (y.asIdeal.height : WithBot ℕ∞) ≤ 1 :=
    Ideal.height_le_ringKrullDim_of_isPrime.trans hR
  have h2' : y.asIdeal.height ≤ 1 := by exact_mod_cast h2
  exact le_antisymm h2' (Order.one_le_iff_ne_zero.mpr h1)

theorem ringKrullDim_polynomial_le_one (k : Type u) [Field k] :
    ringKrullDim (Polynomial k) ≤ 1 :=
  (IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k)).le

/-- **(a), general form.** For a finite dominant morphism of integral schemes, with
characteristic-zero generic stalk on the target, if every non-generic point of `Branch₁` has
coheight one then `Branchᵢ = Branchᵢ^div` for `i = 0, 1`. -/
theorem full_eq_divisorial_of_coheight {X Y : Scheme.{u}} (g : X ⟶ Y) [IsFinite g]
    [LocallyOfFinitePresentation g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [CharZero (Y.presheaf.stalk (genericPoint Y))]
    (h : ∀ y ∈ schemeBranchOneFull g, y ≠ genericPoint Y → Order.coheight y = 1) :
    schemeBranchZeroFull g = ⋃₀ divisorsIn (schemeBranchZeroFull g) ∧
      schemeBranchOneFull g = ⋃₀ divisorsIn (schemeBranchOneFull g) := by
  have h1 : ∀ y ∈ schemeBranchOneFull g, Order.coheight y = 1 := fun y hy ↦
    h y hy fun hg ↦ genericPoint_notMem_schemeBranchOneFull g (hg ▸ hy)
  exact ⟨eq_sUnion_divisorsIn_of_forall_coheight (isClosed_schemeBranchZeroFull g)
      fun y hy ↦ h1 y (schemeBranchZeroFull_subset_one g hy),
    eq_sUnion_divisorsIn_of_forall_coheight (isClosed_schemeBranchOneFull g) h1⟩

section Affine

variable (k : Type u) [Field k] (R S : Type u) [CommRing R] [IsDomain R] [CommRing S]
  [IsDomain S] [Algebra R S]

/-- An affine map `Spec S → Spec R` of a finite algebra over a Noetherian ring is locally of
finite presentation. -/
theorem specMap_locallyOfFinitePresentation [IsNoetherianRing R] [Module.Finite R S] :
    LocallyOfFinitePresentation (AffineLociBridge.specMap R S) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  haveI : Algebra.FinitePresentation R S :=
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

/-- If `S` is finite and faithful over `R`, `R` of finite type over `k` and `dim S ≤ 1`, then
every non-generic point in the image of `Spec S → Spec R` has coheight one (heights are
preserved, `Pcf.height_under_eq_of_finite_of_finiteType`). -/
theorem coheight_specMap_eq_one [Algebra k R] [Algebra.FiniteType k R] [Module.Finite R S]
    [FaithfulSMul R S] (hS : ringKrullDim S ≤ 1) (x : Spec (.of S))
    (hx : AffineLociBridge.specMap R S x ≠ genericPoint (Spec (.of R))) :
    Order.coheight (AffineLociBridge.specMap R S x) = 1 := by
  have hx0 : x.asIdeal ≠ ⊥ := by
    intro h0
    apply hx
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R S) x.asIdeal = ⊥
    rw [h0, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R S)
  rw [← idealHeight_eq_coheight]
  change (x.asIdeal.under R).height = 1
  rw [Pcf.height_under_eq_of_finite_of_finiteType k, idealHeight_eq_coheight]
  exact coheight_eq_one_of_ringKrullDim_le_one hS x hx0

end Affine

/-! ### (b) The normalization of the node -/

section Node

variable (k : Type u) [Field k] [CharZero k]

open NodalCubic in
/-- **(b), first half.** The node is not in the full `Branch₀` of the normalization of the node:
its fibre `k × k` is reduced (`NodalCubic.nodeDivisor_not_mem_branchZero`). -/
theorem node_not_mem_branchZeroFull :
    nodePoint k ∉ schemeBranchZeroFull (normalizationSchemeMap k) := by
  have := charZero_residueField_spec k (CoordinateRing k) (nodePoint k)
  rw [mem_schemeBranchZeroFull_iff_not_isReduced_fiber, not_not]
  have h : ¬ ¬ AlgebraicGeometry.IsReduced
      ((normalizationSchemeMap k).fiber (nodeDivisor k).1) := nodeDivisor_not_mem_branchZero k
  exact not_not.mp h

open NodalCubic in
/-- **(b), second half.** The node is in the full `Branch₁` of the normalization of the node
(`NodalCubic.nodeDivisor_mem_branchOne`: the map is not flat over the node). -/
theorem node_mem_branchOneFull :
    nodePoint k ∈ schemeBranchOneFull (normalizationSchemeMap k) := by
  obtain ⟨x, hx, hne⟩ := nodeDivisor_mem_branchOne k
  exact ⟨x, hne, hx⟩

/-- **`ex:loci-compared`, claim (b).** For the normalization of the node
`t ↦ (t² - 1, t³ - t)`, the node lies in `Branch₁` but not in `Branch₀`. -/
theorem node_mem_branchOneFull_not_mem_branchZeroFull :
    NodalCubic.nodePoint k ∈ schemeBranchOneFull (NodalCubic.normalizationSchemeMap k) ∧
      NodalCubic.nodePoint k ∉ schemeBranchZeroFull (NodalCubic.normalizationSchemeMap k) :=
  ⟨node_mem_branchOneFull k, node_not_mem_branchZeroFull k⟩

end Node

/-! ### (c) The quotient `𝔸² → 𝔸²/{±1}` -/

section Cone

variable (k : Type u) [Field k] [CharZero k]

open QuadricConeAmbientFinite QuadricConeDivisorLines QuadricConePuncturedChart

/-- The cone quotient map `g : Spec k[u,v] → Spec k[x,y,z]/(xz - y²)`. -/
local notation "gC" => QuadricConeAmbientFinite.schemeMap k

/-- Evaluation of a plane polynomial at the origin. -/
noncomputable def planeOriginEval : Plane k →ₐ[k] k :=
  (Polynomial.aeval (0 : k)).comp (sourceEvaluation k)

/-- Evaluation of a cone function at the vertex. -/
noncomputable def coneVertexEval : CoordinateRing k →ₐ[k] k :=
  (planeOriginEval k).comp (map k)

theorem planeOrigin_asIdeal : (planeOrigin k).asIdeal = RingHom.ker (planeOriginEval k) := by
  ext f
  change sourceEvaluation k f ∈ QuadricConeRestriction.originIdeal k ↔ _
  rw [RingHom.mem_ker, QuadricConeRestriction.originIdeal, Ideal.mem_span_singleton,
    Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  simp [planeOriginEval]

theorem coneVertex_asIdeal : (coneVertex k).asIdeal = RingHom.ker (coneVertexEval k) := by
  ext a
  change map k a ∈ (planeOrigin k).asIdeal ↔ _
  rw [planeOrigin_asIdeal]
  rfl

instance coneVertex_isMaximal : (coneVertex k).asIdeal.IsMaximal := by
  rw [coneVertex_asIdeal]
  exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap k _ c, AlgHom.commutes _ c⟩

/-- `u ↦ ε`, `v ↦ 0` into the dual numbers. -/
noncomputable def dualEval : Plane k →ₐ[k] DualNumber k :=
  MvPolynomial.aeval ![DualNumber.eps, 0]

theorem dualEval_comp_map :
    (dualEval k).comp (map k) = (Algebra.ofId k (DualNumber k)).comp (coneVertexEval k) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [dualEval, coneVertexEval, planeOriginEval, map, Pcf.Examples.Cusp.coneParam,
      Pcf.Examples.Cusp.coneMap, sourceEvaluation, pow_two, DualNumber.eps_mul_eps]

/-- The fibre ring of `g` over the vertex, `k[u,v]/(vertex)k[u,v] = k[a,b]/(a², ab, b²)`, is not
reduced: `u` is a nonzero nilpotent. -/
theorem coneVertex_fiber_not_isReduced :
    ¬ _root_.IsReduced
      (Plane k ⧸ (coneVertex k).asIdeal.map (algebraMap (CoordinateRing k) (Plane k))) := by
  intro hred
  have hle : (coneVertex k).asIdeal.map (algebraMap (CoordinateRing k) (Plane k)) ≤
      RingHom.ker (dualEval k) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [coneVertex_asIdeal, RingHom.mem_ker] at ha
    change dualEval k (map k a) = 0
    rw [← AlgHom.comp_apply, dualEval_comp_map, AlgHom.comp_apply, ha, map_zero]
  have hx : u k ^ 2 ∈ (coneVertex k).asIdeal.map (algebraMap (CoordinateRing k) (Plane k)) := by
    rw [← map_x]
    refine Ideal.mem_map_of_mem _ ?_
    rw [coneVertex_asIdeal, RingHom.mem_ker]
    simp [coneVertexEval, planeOriginEval]
  have hu0 : Ideal.Quotient.mk _ (u k) = 0 :=
    hred.eq_zero _ ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hx⟩
  have h := hle (Ideal.Quotient.eq_zero_iff_mem.mp hu0)
  rw [RingHom.mem_ker] at h
  have h' := congrArg TrivSqZeroExt.snd h
  simp [dualEval, u] at h'

/-- The vertex lies in the full `Branch₀(g)`: the fibre over it is not reduced. -/
theorem coneVertex_mem_branchZeroFull : coneVertex k ∈ schemeBranchZeroFull gC := by
  have := charZero_residueField_spec k (CoordinateRing k) (coneVertex k)
  have : IsFinite gC := schemeMap_finite k
  rw [mem_schemeBranchZeroFull_iff_not_isReduced_fiber]
  change ¬ AlgebraicGeometry.IsReduced
    ((AffineLociBridge.specMap (CoordinateRing k) (Plane k)).fiber (coneVertex k))
  rw [AffineLociBridge.specFiber_isReduced_iff, AffineLociBridge.fiber_isReduced_iff_quotient]
  exact coneVertex_fiber_not_isReduced k

/-- `Branch₁(g)` lies over the vertex: `g` is étale off the origin. -/
theorem cone_branchOneFull_subset : schemeBranchOneFull gC ⊆ {coneVertex k} := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← vertexLocus_eq_singleton]
  by_contra h
  exact hx (ambient_stalk_formallyEtale_off_vertex k x h)

theorem cone_branchOneFull_eq : schemeBranchOneFull gC = {coneVertex k} :=
  (cone_branchOneFull_subset k).antisymm (Set.singleton_subset_iff.mpr
    (schemeBranchZeroFull_subset_one _ (coneVertex_mem_branchZeroFull k)))

theorem cone_branchZeroFull_eq : schemeBranchZeroFull gC = {coneVertex k} :=
  ((schemeBranchZeroFull_subset_one _).trans (cone_branchOneFull_subset k)).antisymm
    (Set.singleton_subset_iff.mpr (coneVertex_mem_branchZeroFull k))

theorem divisorsIn_mono {Y : Scheme.{u}} {B B' : Set Y} (h : B ⊆ B') :
    divisorsIn B ⊆ divisorsIn B' :=
  fun _ ⟨E, hD, hDB⟩ ↦ ⟨E, hD, hDB.trans h⟩

/-- `Branch₁^div(g) = ∅`: a divisor in `Branch₁` would lie in the library's divisorial
`Branch₁`, which is empty (`ambient_schemeUnnormalizedBranchOne_empty`). -/
theorem cone_branchOneDiv_eq_empty : ⋃₀ divisorsIn (schemeBranchOneFull gC) = ∅ := by
  rw [Set.sUnion_eq_empty]
  rintro D ⟨E, rfl, hE⟩
  obtain ⟨x, hx, hgx⟩ := hE (subset_closure rfl)
  have : E ∈ Pcf.schemeUnnormalizedBranchOne gC := ⟨x, hgx, hx⟩
  rw [ambient_schemeUnnormalizedBranchOne_empty] at this
  exact this.elim

theorem cone_branchZeroDiv_eq_empty : ⋃₀ divisorsIn (schemeBranchZeroFull gC) = ∅ :=
  Set.subset_eq_empty (Set.sUnion_mono (divisorsIn_mono (schemeBranchZeroFull_subset_one _)))
    (cone_branchOneDiv_eq_empty k)

/-- `Crit₀(g)` is the origin. -/
theorem cone_criticalZeroFull_eq : schemeCriticalZeroFull gC = {planeOrigin k} := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [← ambient_fiber_vertex_eq_singleton]
    exact cone_branchZeroFull_eq k ▸ ⟨x, hx, rfl⟩
  · obtain ⟨x, hx, hgx⟩ := coneVertex_mem_branchZeroFull k
    have : x = planeOrigin k := by
      have : x ∈ (gC) ⁻¹' {coneVertex k} := hgx
      rwa [ambient_fiber_vertex_eq_singleton] at this
    exact Set.singleton_subset_iff.mpr (this ▸ hx)

/-- `Crit₀^div(g) = ∅`: no source divisor maps to the vertex. -/
theorem cone_criticalZeroDiv_eq_empty : ⋃₀ divisorsIn (schemeCriticalZeroFull gC) = ∅ := by
  rw [Set.sUnion_eq_empty]
  rintro D ⟨E, rfl, hE⟩
  have hE' : E.1 = planeOrigin k := by
    have := hE (subset_closure rfl)
    rwa [cone_criticalZeroFull_eq] at this
  exfalso
  apply ambient_divisor_avoids_vertex k E
  rw [hE', vertexLocus_eq_singleton]
  rfl

/-- The plane `Spec k[u,v]` is a normal scheme. -/
theorem plane_isNormalScheme : Pcf.IsNormalScheme (Spec (.of (Plane k))) := by
  apply Pcf.isNormalScheme_of_stalk_integrallyClosed
  intro p
  haveI : IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime p.asIdeal)
      p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso (.of (Plane k)) p).symm.commRingCatIsoToRingEquiv

local instance : Pcf.IsNormalScheme (Spec (.of (Plane k))) := plane_isNormalScheme k
local instance : Pcf.IsNormalScheme (Spec (.of (CoordinateRing k))) := cone_isNormalScheme k
local instance : IsFinite gC := schemeMap_finite k
local instance : Surjective gC := QuadricConeInjective.schemeMap_surjective k
local instance : IsIso (Pcf.Palomar.normalizationMap (Spec (.of (CoordinateRing k)))) :=
  Pcf.normalScheme_normalizationMap_isIso _
local instance : IsIso (Pcf.Palomar.normalizationMap (Spec (.of (Plane k)))) :=
  Pcf.normalScheme_normalizationMap_isIso _

/-- **`ex:loci-compared`, claim (c).** For the quotient `g : 𝔸² → 𝔸²/{±1}`
(`(u,v) ↦ (u², uv, v²)` onto the cone): `g` is finite and surjective, the source is normal,
`g` is étale off the origin, the fibre ring over the vertex is not reduced,
`Branch₀(g) = Branch₁(g) = {vertex}`, and `Branch(g)`, `Branch₀^div(g)`, `Branch₁^div(g)` are
empty. -/
theorem cone_loci :
    IsFinite gC ∧ Surjective gC ∧ Pcf.IsNormalScheme (Spec (.of (Plane k))) ∧
    (∀ p, p ≠ planeOrigin k → Pcf.Stacks.IsStacksEtaleAt gC p) ∧
    ¬ _root_.IsReduced
      (Plane k ⧸ (coneVertex k).asIdeal.map (algebraMap (CoordinateRing k) (Plane k))) ∧
    schemeBranchZeroFull gC = {coneVertex k} ∧ schemeBranchOneFull gC = {coneVertex k} ∧
    Pcf.weightedBranchLocus gC = ∅ ∧
    ⋃₀ divisorsIn (schemeBranchZeroFull gC) = ∅ ∧ ⋃₀ divisorsIn (schemeBranchOneFull gC) = ∅ :=
  ⟨schemeMap_finite k, QuadricConeInjective.schemeMap_surjective k, plane_isNormalScheme k,
    ambient_etaleAt_of_ne_origin k, coneVertex_fiber_not_isReduced k,
    cone_branchZeroFull_eq k, cone_branchOneFull_eq k, ambient_weightedBranchLocus_empty k,
    cone_branchZeroDiv_eq_empty k, cone_branchOneDiv_eq_empty k⟩

/-- **(c), the failure of `prop:full-divisorial` without regularity of the target:**
`Branch₀(g) ≠ Branch₀^div(g)`. -/
theorem cone_branchZeroFull_ne_divisorial :
    schemeBranchZeroFull gC ≠ ⋃₀ divisorsIn (schemeBranchZeroFull gC) := by
  rw [cone_branchZeroDiv_eq_empty, cone_branchZeroFull_eq]
  exact Set.singleton_ne_empty _

/-- **(c), source side:** `Crit₀(g) = {origin} ≠ ∅ = Crit₀^div(g)`. -/
theorem cone_criticalZeroFull_ne_divisorial :
    schemeCriticalZeroFull gC ≠ ⋃₀ divisorsIn (schemeCriticalZeroFull gC) := by
  rw [cone_criticalZeroDiv_eq_empty, cone_criticalZeroFull_eq]
  exact Set.singleton_ne_empty _

/-- **(c), regularity is what fails.** The cone is not regular: otherwise
`prop:full-divisorial` (`schemeBranchZeroFull_eq_iUnion_divisors`), whose other hypotheses hold
here, would give `Branch₀(g) = Branch₀^div(g)`, contradicting
`cone_branchZeroFull_ne_divisorial`. -/
theorem cone_not_regular :
    ¬ ∀ y : Spec (.of (CoordinateRing k)),
      IsRegularLocalRing ((Spec (.of (CoordinateRing k))).presheaf.stalk y) := by
  intro hreg
  apply cone_branchZeroFull_ne_divisorial k
  have h := schemeBranchZeroFull_eq_iUnion_divisors gC hreg k
    (Spec.map (CommRingCat.ofHom (algebraMap k (CoordinateRing k))))
  conv_lhs => rw [h]
  rw [sUnion_divisorsIn]
  rfl

end Cone

/-! ### (a) On the three curves, the full loci are divisorial -/

section Curves

variable (k : Type u) [Field k] [CharZero k]

/-- **`ex:loci-compared`, claim (a), the cusp.** For `u ↦ (u², u³)` onto `V(y² - x³)`,
`Branchᵢ = Branchᵢ^div`. -/
theorem cusp_full_eq_divisorial :
    schemeBranchZeroFull (CuspOriginalFibre.schemeMap k) =
        ⋃₀ divisorsIn (schemeBranchZeroFull (CuspOriginalFibre.schemeMap k)) ∧
      schemeBranchOneFull (CuspOriginalFibre.schemeMap k) =
        ⋃₀ divisorsIn (schemeBranchOneFull (CuspOriginalFibre.schemeMap k)) := by
  letI := CuspOriginalFibre.cuspAlgebra k
  haveI : IsFinite (CuspOriginalFibre.schemeMap k) := CuspOriginalFibre.schemeMap_isFinite k
  haveI : IsDominant (CuspOriginalFibre.schemeMap k) :=
    CuspOriginalFibre.cuspSchemeMap_isDominant k
  haveI : LocallyOfFinitePresentation (CuspOriginalFibre.schemeMap k) :=
    specMap_locallyOfFinitePresentation (CuspOriginalFibre.CoordinateRing k) (Polynomial k)
  haveI := charZero_stalk_of_field k
    (Spec.map (CommRingCat.ofHom (algebraMap k (CuspOriginalFibre.CoordinateRing k))))
    (genericPoint (Spec (.of (CuspOriginalFibre.CoordinateRing k))))
  refine full_eq_divisorial_of_coheight _ ?_
  rintro _ ⟨x, -, rfl⟩ hy
  exact coheight_specMap_eq_one k _ _ (ringKrullDim_polynomial_le_one k) x hy

/-- **`ex:loci-compared`, claim (a), the node.** For `t ↦ (t² - 1, t³ - t)` onto the nodal
cubic, `Branchᵢ = Branchᵢ^div`. -/
theorem node_full_eq_divisorial :
    schemeBranchZeroFull (NodalCubic.normalizationSchemeMap k) =
        ⋃₀ divisorsIn (schemeBranchZeroFull (NodalCubic.normalizationSchemeMap k)) ∧
      schemeBranchOneFull (NodalCubic.normalizationSchemeMap k) =
        ⋃₀ divisorsIn (schemeBranchOneFull (NodalCubic.normalizationSchemeMap k)) := by
  haveI : LocallyOfFinitePresentation (NodalCubic.normalizationSchemeMap k) :=
    specMap_locallyOfFinitePresentation (NodalCubic.CoordinateRing k) (Polynomial k)
  haveI := charZero_stalk_of_field k
    (Spec.map (CommRingCat.ofHom (algebraMap k (NodalCubic.CoordinateRing k))))
    (genericPoint (Spec (.of (NodalCubic.CoordinateRing k))))
  refine full_eq_divisorial_of_coheight _ ?_
  rintro _ ⟨x, -, rfl⟩ hy
  exact coheight_specMap_eq_one k _ _ (ringKrullDim_polynomial_le_one k) x hy

/-- **`ex:loci-compared`, claim (a), the projection.** For `N → 𝔸¹`, `(x, y) ↦ x`,
`Branchᵢ = Branchᵢ^div`. -/
theorem projection_full_eq_divisorial :
    schemeBranchZeroFull (NodalCubic.projectionSchemeMap k) =
        ⋃₀ divisorsIn (schemeBranchZeroFull (NodalCubic.projectionSchemeMap k)) ∧
      schemeBranchOneFull (NodalCubic.projectionSchemeMap k) =
        ⋃₀ divisorsIn (schemeBranchOneFull (NodalCubic.projectionSchemeMap k)) := by
  letI := NodalCubic.projectionAlgebra k
  haveI : LocallyOfFinitePresentation (NodalCubic.projectionSchemeMap k) :=
    specMap_locallyOfFinitePresentation (Polynomial k) (NodalCubic.CoordinateRing k)
  haveI := charZero_stalk_of_field k
    (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
    (genericPoint (Spec (.of (Polynomial k))))
  refine full_eq_divisorial_of_coheight _ ?_
  intro y _ hy
  refine coheight_eq_one_of_ringKrullDim_le_one (ringKrullDim_polynomial_le_one k) y ?_
  intro h0
  apply hy
  rw [genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.ext h0

end Curves

end Pcf.PaperP
