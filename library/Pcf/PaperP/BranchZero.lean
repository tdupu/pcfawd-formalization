/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.FullLoci
public import Pcf.Examples.CharZeroPaperPinchedUnnormalized

/-!
# `lem:branch-zero`: the non-reduced fibre locus

`latex/paper-p.tex`, Lemma `lem:branch-zero` (working copy of 2026-11-11), with
`def:branch-loci` and `def:crit-unnormalized`. Part (b) (`Branch₀`, `Branch₁` proper closed) is in
`Pcf.PaperP.FullLoci`. This file proves:

* (a) `mem_schemeBranchZeroFull_iff_not_isReduced_fiber`: for `g` finite and `κ(y)` of
  characteristic zero, `y ∈ Branch₀(g) = g(Supp Ω)` iff the fibre `g.fiber y` is not reduced.
  Ring-level core: the library's `Pcf.finiteFiber_isReduced_iff_forall_unramifiedAt_charZero`
  (Stacks `02GF` (6) on the fibre `κ(p) ⊗_R S`); this file adds the chart transport.
* (c) `divisorsIn_eq_codimOneComponentsOf`: in an irreducible scheme, the integral effective
  divisors contained in a closed set missing the generic point are exactly its codimension-one
  irreducible components; specialized to `Branch₀`, `Branch₁` and to the library's divisorial
  loci `schemeUnnormalizedBranchZero`, `schemeUnnormalizedBranchOne`.

Not imported by `Pcf.lean` (2026-11-10 Lean loop). Build with
`lake build Pcf.PaperP.BranchZero`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Pcf.PaperP

section Scheme

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic fibre of `Spec S → Spec R` over `p` is reduced iff the ring
`κ(p) ⊗_R S` is reduced. -/
theorem isReduced_SpecMap_fiber_iff (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (p : PrimeSpectrum R) :
    IsReduced ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p) ↔
      _root_.IsReduced (p.asIdeal.Fiber S) := by
  let e := Spec.fiberToSpecResidueFieldIso R S p
  constructor
  · intro h
    exact (affine_isReduced_iff _).mp
      (@isReduced_of_isOpenImmersion _ _ e.inv.left inferInstance h)
  · intro h
    let : IsIso e.hom.left := (Arrow.leftFunc.mapIso e).isIso_hom
    have hspec := (affine_isReduced_iff (.of (p.asIdeal.Fiber S))).mpr h
    exact @isReduced_of_isOpenImmersion _ _ e.hom.left (IsOpenImmersion.of_isIso _) hspec

/-- **`lem:branch-zero` (a).** For a finite morphism `g : X → Y` and a point `y` of `Y` whose
residue field has characteristic zero, `y ∈ Branch₀(g) = g(Supp Ω_{X/Y})` iff the
scheme-theoretic fibre `X_y` is not reduced. -/
theorem mem_schemeBranchZeroFull_iff_not_isReduced_fiber (g : X ⟶ Y) [IsFinite g] (y : Y)
    [CharZero (Y.residueField y)] :
    y ∈ schemeBranchZeroFull g ↔ ¬ IsReduced (g.fiber y) := by
  obtain ⟨U, hU, hyU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top y)
  replace hU : IsAffineOpen U := hU
  have hV : IsAffineOpen (g ⁻¹ᵁ U) := hU.preimage g
  obtain ⟨p, rfl⟩ : ∃ p : PrimeSpectrum Γ(Y, U), hU.fromSpec p = y := by
    have : y ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hyU
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  let φ := g.appLE U (g ⁻¹ᵁ U) le_rfl
  let := φ.hom.toAlgebra
  have : Module.Finite Γ(Y, U) Γ(X, g ⁻¹ᵁ U) := by
    have h := g.finite_app U hU
    rw [Scheme.Hom.app_eq_appLE] at h
    exact h
  have : CharZero p.asIdeal.ResidueField :=
    charZero_of_injective_ringHom
      ((hU.fromSpec.residueFieldMap p) ≫ (Scheme.Spec.residueFieldIso _ p).hom).hom.injective
  have hsq : hV.fromSpec ≫ g = Spec.map φ ≫ hU.fromSpec :=
    (hU.SpecMap_appLE_fromSpec g hV le_rfl).symm
  have hpt : ∀ q : Spec Γ(X, g ⁻¹ᵁ U),
      g (hV.fromSpec q) = hU.fromSpec (Spec.map φ q) := fun q ↦ by
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply]
  -- the fibre
  have hpb : IsPullback hV.fromSpec (Spec.map φ) g hU.fromSpec := by
    refine (IsOpenImmersion.isPullback _ _ _ _ hsq ?_).flip
    rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec]
  rw [← Pcf.Examples.CharZeroPaperPinched.fiber_isReduced_iff_of_isPullback hpb p,
    show Spec.map φ = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) Γ(X, g ⁻¹ᵁ U))) from rfl,
    isReduced_SpecMap_fiber_iff, Pcf.finiteFiber_isReduced_iff_forall_unramifiedAt_charZero]
  have hsupp : ∀ (q : PrimeSpectrum Γ(X, g ⁻¹ᵁ U)),
      hV.fromSpec q ∈ schemeCriticalZeroFull g ↔ ¬ Algebra.IsUnramifiedAt Γ(Y, U) q.asIdeal := by
    intro q
    have hq : hV.fromSpec q ∈ g ⁻¹ᵁ U := by
      have : hV.fromSpec q ∈ Set.range hV.fromSpec := ⟨q, rfl⟩
      rwa [hV.range_fromSpec] at this
    have hq' : hV.primeIdealOf ⟨_, hq⟩ = q :=
      hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hq⟩)
    rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff_chart g U hU _ hV le_rfl hq,
      hq', ← Set.notMem_compl_iff, ← Algebra.unramifiedLocus_eq_compl_support]
    rfl
  have hlies : ∀ (q : PrimeSpectrum Γ(X, g ⁻¹ᵁ U)),
      g (hV.fromSpec q) = hU.fromSpec p ↔ q.asIdeal.LiesOver p.asIdeal := by
    intro q
    constructor
    · intro h
      have h3 : Spec.map φ q = p := hU.fromSpec.isOpenEmbedding.injective ((hpt q).symm.trans h)
      exact ⟨(congrArg PrimeSpectrum.asIdeal h3).symm⟩
    · intro h
      have h3 : Spec.map φ q = p := PrimeSpectrum.ext h.over.symm
      exact (hpt q).trans (congrArg hU.fromSpec h3)
  constructor
  · rintro ⟨x, hx, hgx⟩ h
    have hxV : x ∈ g ⁻¹ᵁ U := show g x ∈ U by rw [hgx]; exact hyU
    obtain ⟨q, rfl⟩ : ∃ q : PrimeSpectrum Γ(X, g ⁻¹ᵁ U), hV.fromSpec q = x :=
      ⟨_, hV.fromSpec_primeIdealOf ⟨x, hxV⟩⟩
    exact (hsupp q).1 hx (h ⟨q.asIdeal, q.isPrime, (hlies q).1 hgx⟩)
  · intro h
    push Not at h
    obtain ⟨⟨q, hq, hlo⟩, hun⟩ := h
    exact ⟨hV.fromSpec ⟨q, hq⟩, (hsupp ⟨q, hq⟩).2 hun, (hlies ⟨q, hq⟩).2 hlo⟩

/-! ### `lem:branch-zero` (c): divisors in `Branchᵢ` are its codimension-one components -/

/-- The integral effective divisors of `Y` contained in `B`, as closed subsets: the sets
`closure {E}` for codimension-one points `E` with `closure {E} ⊆ B` (`def:branch-loci` (3)). -/
def divisorsIn (B : Set Y) : Set (Set Y) :=
  {D | ∃ E : SchemeDivisorPoint Y, D = closure {E.1} ∧ D ⊆ B}

/-- The irreducible components of `B` of codimension one: the members of `componentsOf B` with
a generic point of coheight one. -/
def codimOneComponentsOf (B : Set Y) : Set (Set Y) :=
  {D | D ∈ componentsOf B ∧ ∃ η : Y, Order.coheight η = 1 ∧ D = closure {η}}

/-- In an irreducible scheme, a point `ζ` of a closed set `B` missing the generic point which
specializes to a codimension-one point `η` has the same closure as `η`. -/
theorem closure_singleton_eq_of_specializes_of_coheight_eq_one [IrreducibleSpace Y]
    {B : Set Y} (hB : IsClosed B) (hgen : genericPoint Y ∉ B) {η ζ : Y}
    (hη : Order.coheight η = 1) (hζB : ζ ∈ B) (hζη : ζ ⤳ η) :
    closure {ζ} = closure {η} := by
  have hζgen : ζ < genericPoint Y := by
    refine ⟨Scheme.le_iff_specializes.2 ((genericPoint_spec Y).specializes trivial), ?_⟩
    rw [specializes_iff_mem_closure]
    exact fun h ↦ hgen (hB.closure_subset_iff.2 (Set.singleton_subset_iff.2 hζB) h)
  have hηζ : η ⤳ ζ := by
    by_contra h
    have hlt : η < ζ :=
      ⟨Scheme.le_iff_specializes.2 hζη, fun h' ↦ h (Scheme.le_iff_specializes.1 h')⟩
    have h1 := Order.coheight_add_one_le hlt
    have h2 := Order.coheight_add_one_le hζgen
    rw [hη] at h1
    have : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add_left (le_add_self.trans h2) 1).trans h1
    exact absurd this (by norm_num)
  exact (specializes_iff_closure_subset.1 hηζ).antisymm (specializes_iff_closure_subset.1 hζη)

/-- **`lem:branch-zero` (c), set form.** In an irreducible scheme, for a closed set `B` not
containing the generic point, the integral effective divisors contained in `B` are exactly the
irreducible components of `B` of codimension one. -/
theorem divisorsIn_eq_codimOneComponentsOf [IrreducibleSpace Y] {B : Set Y} (hB : IsClosed B)
    (hgen : genericPoint Y ∉ B) : divisorsIn B = codimOneComponentsOf B := by
  ext D
  constructor
  · rintro ⟨E, rfl, hEB⟩
    refine ⟨⟨⟨hEB, isIrreducible_singleton.closure⟩, fun S hS hES ↦ ?_⟩, E.1, E.2, rfl⟩
    have hSc := hS.2.closure
    have hgS := hSc.isGenericPoint_genericPoint_closure
    rw [closure_closure] at hgS
    have hζB : hSc.genericPoint ∈ B :=
      hB.closure_subset_iff.2 hS.1 (hgS.mem)
    have hζη : hSc.genericPoint ⤳ E.1 := by
      rw [specializes_iff_mem_closure, hgS.def]
      exact subset_closure (hES (subset_closure rfl))
    rw [← closure_singleton_eq_of_specializes_of_coheight_eq_one hB hgen E.2 hζB hζη, hgS.def]
    exact subset_closure
  · rintro ⟨hD, η, hη, rfl⟩
    exact ⟨⟨η, hη⟩, rfl, hD.1.1⟩

/-- `⋃₀ divisorsIn B` is the union of `closure {E}` over the divisors `E` with closure in `B`. -/
theorem sUnion_divisorsIn (B : Set Y) :
    ⋃₀ divisorsIn B = ⋃ E ∈ {E : SchemeDivisorPoint Y | closure {E.1} ⊆ B}, closure {E.1} := by
  ext y
  simp only [divisorsIn, Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, ⟨E, rfl, hE⟩, hy⟩
    exact ⟨E, hE, hy⟩
  · rintro ⟨E, hE, hy⟩
    exact ⟨_, ⟨E, rfl, hE⟩, hy⟩

/-- **`lem:branch-zero` (c), `i = 0`.** `Branch₀^div(g)`, the union of the integral effective
divisors contained in `Branch₀(g)`, is the union of the codimension-one components of
`Branch₀(g)`. -/
theorem sUnion_divisorsIn_schemeBranchZeroFull (g : X ⟶ Y) [IsFinite g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y] [CharZero (Y.presheaf.stalk (genericPoint Y))] :
    ⋃₀ divisorsIn (schemeBranchZeroFull g) =
      ⋃₀ codimOneComponentsOf (schemeBranchZeroFull g) := by
  rw [divisorsIn_eq_codimOneComponentsOf (isClosed_schemeBranchZeroFull g)
    (genericPoint_notMem_schemeBranchZeroFull g)]

/-- **`lem:branch-zero` (c), `i = 1`.** `Branch₁^div(g)` is the union of the codimension-one
components of `Branch₁(g)`. -/
theorem sUnion_divisorsIn_schemeBranchOneFull (g : X ⟶ Y) [IsFinite g]
    [LocallyOfFinitePresentation g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [CharZero (Y.presheaf.stalk (genericPoint Y))] :
    ⋃₀ divisorsIn (schemeBranchOneFull g) =
      ⋃₀ codimOneComponentsOf (schemeBranchOneFull g) := by
  rw [divisorsIn_eq_codimOneComponentsOf (isClosed_schemeBranchOneFull g)
    (genericPoint_notMem_schemeBranchOneFull g)]

/-- **`lem:branch-zero` (c), `i = 0`, library form.** The union of the library's divisorial
`Branch₀^div(g)` (`schemeUnnormalizedBranchZero`) is the union of the codimension-one components
of `Branch₀(g)`. -/
theorem iUnion_schemeUnnormalizedBranchZero_eq (g : X ⟶ Y) [IsFinite g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (k : Type u) [Field k] [CharZero k] [∀ U : Y.affineOpens, Algebra k Γ(Y, U)]
    [CharZero (Y.presheaf.stalk (genericPoint Y))] :
    ⋃ E ∈ schemeUnnormalizedBranchZero g, closure {E.1} =
      ⋃₀ codimOneComponentsOf (schemeBranchZeroFull g) := by
  rw [schemeUnnormalizedBranchZero_eq_divisors_in_full g k, ← sUnion_divisorsIn,
    sUnion_divisorsIn_schemeBranchZeroFull]

/-- **`lem:branch-zero` (c), `i = 1`, library form.** The union of the library's divisorial
`Branch₁^div(g)` (`schemeUnnormalizedBranchOne`) is the union of the codimension-one components
of `Branch₁(g)`. -/
theorem iUnion_schemeUnnormalizedBranchOne_eq (g : X ⟶ Y) [IsFinite g]
    [LocallyOfFinitePresentation g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [CharZero (Y.presheaf.stalk (genericPoint Y))] :
    ⋃ E ∈ schemeUnnormalizedBranchOne g, closure {E.1} =
      ⋃₀ codimOneComponentsOf (schemeBranchOneFull g) := by
  rw [schemeUnnormalizedBranchOne_eq_divisors_in_full g, ← sUnion_divisorsIn,
    sUnion_divisorsIn_schemeBranchOneFull]

end Scheme

end Pcf.PaperP
