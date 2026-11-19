/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.FullLoci
public import Pcf.Bounding.NormalSchemePCFComparison
public import Pcf.Bounding.CriticalLoci
public import Pcf.PaperP.Stacks0GS8

/-!
# Normal varieties: `Branch₀^ν = Branch₀ = Branch₁`

`latex/paper-p.tex`, Proposition `prop:normal-two-sets`, second displayed line (working copy of
2026-11-11). The first line (`Branch = Branch₀^div = Branch₁^div`) is formalized elsewhere.

* `schemeBranchZeroNu_eq_schemeBranchZeroFull`: on a normal integral scheme the normalization is
  an isomorphism, so `Branch₀^ν(f) = Branch₀(f)` (stated for endomorphisms, the only case in
  which `schemeBranchZeroNu` is defined).
* `schemeCriticalOneFull_eq_schemeCriticalZeroFull`, `schemeBranchOneFull_eq_schemeBranchZeroFull`:
  `Crit₁ = Crit₀` and `Branch₁ = Branch₀` for a dominant morphism locally of finite type between
  integral schemes with normal target. The key input is Stacks 0GS8 (unramified at `x` over a
  geometrically unibranch target, with a generization of `x` over the generic point, implies
  étale at `x`), isolated as `formallyEtale_stalkMap_of_formallyUnramified_of_isNormalScheme`.

Imported by `Pcf.lean`. The conditional standard-étale local-domain form is proved here;
the geometric-unibranch implication from Stacks 0DQ1 remains separate.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Pcf.PaperP

variable {X Y : Scheme.{u}}

/-- On an integral scheme, an element of a stalk becomes a non-unit at the generic point iff it is
zero: the stalk injects into the function field. -/
theorem mem_maximalIdeal_stalkSpecializes_genericPoint_iff [IsIntegral Y] {y z : Y} (hzy : z ⤳ y)
    (hz : z = genericPoint Y) (a : Y.presheaf.stalk y) :
    (Y.presheaf.stalkSpecializes hzy).hom a ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk z) ↔
      a = 0 := by
  subst hz
  change algebraMap (Y.presheaf.stalk y) Y.functionField a ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not,
    (IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField).eq_iff' (map_zero _)]

/-- Conditional scheme-level Stacks 0GS8: the target stalk satisfies the
standard étale local-domain consequence of geometric unibranchness.
The implication from geometric unibranchness is the separate 0DQ1 input.
Divergence from Stacks: the local-domain property is an extra hypothesis. -/
@[stacks 0GS8 "Conditional form: the target stalk has the standard étale local-domain
property; geometric unibranchness implying this property (0DQ1) remains open."]
theorem formallyEtale_stalkMap_of_formallyUnramified_of_standardEtaleLocalDomain
    (g : X ⟶ Y) [LocallyOfFiniteType g] [IsIntegral Y]
    {x' x : X} (hxx : x' ⤳ x) (hgen : g x' = genericPoint Y)
    (hStd : StandardEtaleLocalDomain (Y.presheaf.stalk (g x)))
    (h : (g.stalkMap x).hom.FormallyUnramified) :
    (g.stalkMap x).hom.FormallyEtale := by
  let := (g.stalkMap x).hom.toAlgebra
  have : Algebra.EssFiniteType (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap g x
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := h
  let Q : Ideal (X.presheaf.stalk x) :=
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x')).comap (X.presheaf.stalkSpecializes hxx).hom
  refine formallyEtale_of_formallyUnramified_of_under_eq_bot_of_standardEtaleLocalDomain
    hStd Q ?_
  ext a
  simp only [Q, Ideal.under, Ideal.mem_comap, Ideal.mem_bot]
  change X.presheaf.stalkSpecializes hxx (g.stalkMap x a) ∈ _ ↔ _
  rw [← g.stalkSpecializes_stalkMap_apply, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_map_iff, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
  exact mem_maximalIdeal_stalkSpecializes_genericPoint_iff _ hgen a

/-- **Stacks 0GS8 with 06DI, 06DM**, special case for a normal target.

Stacks 0GS8 (Lemma 37.37.1): "Let `f : X → Y` be a morphism of schemes. Let `x ∈ X` with image
`y ∈ Y`. Assume `Y` is integral and geometrically unibranch at `y`, `f` is locally of finite
type, there is a specialization `x' ⤳ x` such that `f(x')` is the generic point of `Y`, `f` is
unramified at `x`. Then `f` is étale at `x`." A normal local ring is geometrically unibranch:
its strict henselization is a normal domain (06DI), hence has a unique minimal prime (06DM).

Divergence from Stacks: special case. `Y` is normal (`Pcf.IsNormalScheme`) instead of
geometrically unibranch at `y`; "unramified at `x`" is encoded as the stalk map being formally
unramified (equivalent for `f` locally of finite type, Stacks 02GF), and "étale at `x`" as the
stalk map being formally étale (implied by étaleness at `x`). Proof: reduce to the stalks and
apply the ring-level `formallyEtale_of_formallyUnramified_of_under_eq_bot`; the prime of
`𝒪_{X,x}` over `(0)` is the preimage of the maximal ideal of `𝒪_{X,x'}`. -/
@[stacks 0GS8 "Special case: `Y` normal (06DI, 06DM); unramified/étale at `x` encoded via the \
formally unramified/formally étale stalk map."]
theorem formallyEtale_stalkMap_of_formallyUnramified_of_isNormalScheme (g : X ⟶ Y)
    [LocallyOfFiniteType g] [IsIntegral Y] [IsNormalScheme Y] {x' x : X} (hxx : x' ⤳ x)
    (hgen : g x' = genericPoint Y) (h : (g.stalkMap x).hom.FormallyUnramified) :
    (g.stalkMap x).hom.FormallyEtale := by
  let := (g.stalkMap x).hom.toAlgebra
  have : Algebra.EssFiniteType (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap g x
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := h
  have : IsIntegrallyClosed (Y.presheaf.stalk (g x)) := IsNormalScheme.stalk_integrallyClosed Y _
  let Q : Ideal (X.presheaf.stalk x) :=
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x')).comap (X.presheaf.stalkSpecializes hxx).hom
  refine formallyEtale_of_formallyUnramified_of_under_eq_bot Q ?_
  ext a
  simp only [Q, Ideal.under, Ideal.mem_comap, Ideal.mem_bot]
  change X.presheaf.stalkSpecializes hxx (g.stalkMap x a) ∈ _ ↔ _
  rw [← g.stalkSpecializes_stalkMap_apply, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_map_iff, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
  exact mem_maximalIdeal_stalkSpecializes_genericPoint_iff _ hgen a

/-- `Crit₁ ⊆ Crit₀` for a dominant morphism locally of finite type of integral schemes with
normal target: an unramified point is étale (Stacks 0GS8, via the generic point of `X`). -/
theorem schemeCriticalOneFull_subset_zero (g : X ⟶ Y) [LocallyOfFiniteType g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y] :
    schemeCriticalOneFull g ⊆ schemeCriticalZeroFull g := by
  intro x hx
  rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff]
  intro hu
  exact hx (formallyEtale_stalkMap_of_formallyUnramified_of_isNormalScheme g
    (genericPoint_specializes x) (map_genericPoint_eq_of_isDominant g) hu)

/-- **`prop:normal-two-sets`, second line, `Crit₀ = Crit₁`.** -/
theorem schemeCriticalOneFull_eq_schemeCriticalZeroFull (g : X ⟶ Y) [LocallyOfFiniteType g]
    [IsDominant g] [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y] :
    schemeCriticalOneFull g = schemeCriticalZeroFull g :=
  (schemeCriticalOneFull_subset_zero g).antisymm (schemeCriticalZeroFull_subset_one g)

/-- **`prop:normal-two-sets`, second line, `Branch₀ = Branch₁`.** -/
theorem schemeBranchOneFull_eq_schemeBranchZeroFull (g : X ⟶ Y) [LocallyOfFiniteType g]
    [IsDominant g] [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y] :
    schemeBranchOneFull g = schemeBranchZeroFull g := by
  rw [schemeBranchOneFull, schemeBranchZeroFull,
    schemeCriticalOneFull_eq_schemeCriticalZeroFull g]

/-- Conditional form of the unlabelled paragraph following
prop:normal-two-sets: the full non-étale and non-unramified critical
loci coincide when all target stalks satisfy the standard étale
local-domain property. Stacks 0DQ1 supplies this property from
geometric unibranchness, but that input is not yet formalized. -/
theorem schemeCriticalOneFull_eq_schemeCriticalZeroFull_of_standardEtaleLocalDomain
    (g : X ⟶ Y) [LocallyOfFiniteType g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y]
    (hStd : ∀ y : Y, StandardEtaleLocalDomain (Y.presheaf.stalk y)) :
    schemeCriticalOneFull g = schemeCriticalZeroFull g := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff]
    intro hu
    exact hx (formallyEtale_stalkMap_of_formallyUnramified_of_standardEtaleLocalDomain
      g (genericPoint_specializes x) (map_genericPoint_eq_of_isDominant g)
      (hStd (g x)) hu)
  · exact schemeCriticalZeroFull_subset_one g

/-- Conditional branch-locus equality for a target satisfying the
standard étale local-domain property at every point. The remaining
geometric-unibranch step is Stacks 0DQ1. -/
theorem schemeBranchOneFull_eq_schemeBranchZeroFull_of_standardEtaleLocalDomain
    (g : X ⟶ Y) [LocallyOfFiniteType g] [IsDominant g]
    [IsIntegral X] [IsIntegral Y]
    (hStd : ∀ y : Y, StandardEtaleLocalDomain (Y.presheaf.stalk y)) :
    schemeBranchOneFull g = schemeBranchZeroFull g := by
  rw [schemeBranchOneFull, schemeBranchZeroFull,
    schemeCriticalOneFull_eq_schemeCriticalZeroFull_of_standardEtaleLocalDomain g hStd]

#print axioms formallyEtale_stalkMap_of_formallyUnramified_of_standardEtaleLocalDomain
#print axioms schemeCriticalOneFull_eq_schemeCriticalZeroFull_of_standardEtaleLocalDomain
#print axioms schemeBranchOneFull_eq_schemeBranchZeroFull_of_standardEtaleLocalDomain

/-- If `g ≫ ν = ν ≫ f` with `ν` an isomorphism, then `Crit₀(g) = ν⁻¹(Crit₀(f))`: the stalk maps
of `g` and `f` differ by the isomorphisms `ν_x` and `ν_{g x}`. -/
theorem mem_schemeCriticalZeroFull_iff_of_comp_eq {X' : Scheme.{u}} (ν : X' ⟶ X) [IsIso ν]
    (f : X ⟶ X) (g : X' ⟶ X') (hfg : g ≫ ν = ν ≫ f) (x : X') :
    x ∈ schemeCriticalZeroFull g ↔ ν x ∈ schemeCriticalZeroFull f := by
  rw [schemeCriticalZeroFull, schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff,
    mem_schemeDifferentialSupport_iff, SchemeStalkNotFormallyUnramifiedAt,
    SchemeStalkNotFormallyUnramifiedAt, not_iff_not]
  have hi₁ : IsIso (ν.stalkMap x) := (isIso_iff_isIso_stalkMap ν).mp inferInstance |>.2 x
  have hi₂ : IsIso (ν.stalkMap (g x)) :=
    (isIso_iff_isIso_stalkMap ν).mp inferInstance |>.2 (g x)
  calc
    (g.stalkMap x).hom.FormallyUnramified ↔ ((g ≫ ν).stalkMap x).hom.FormallyUnramified := by
      rw [Scheme.Hom.stalkMap_comp]
      exact (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso _ _).symm
    _ ↔ ((ν ≫ f).stalkMap x).hom.FormallyUnramified := by rw [hfg]
    _ ↔ (f.stalkMap (ν x)).hom.FormallyUnramified := by
      rw [Scheme.Hom.stalkMap_comp]
      exact RingHom.FormallyUnramified.respectsIso.cancel_right_isIso _ _

/-- **`prop:normal-two-sets`, second line, `Branch₀^ν = Branch₀`**, for an endomorphism `f` of a
normal integral scheme: the normalization `ν` is an isomorphism, so `ν(Branch₀(f̃)) = Branch₀(f)`
for the (unique) lift `f̃`. -/
theorem schemeBranchZeroNu_eq_schemeBranchZeroFull [IsIntegral X] [IsNormalScheme X]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] :
    schemeBranchZeroNu f = schemeBranchZeroFull f := by
  have : IsIso (Palomar.normalizationMap X) := normalScheme_normalizationMap_isIso X
  obtain ⟨g₀, hg₀, huniq⟩ := Palomar.existsUnique_isNormalizationLift f
  have heq : schemeBranchZeroNu f = Palomar.normalizationMap X '' schemeBranchZeroFull g₀ := by
    ext y
    simp only [schemeBranchZeroNu, Set.mem_iUnion]
    constructor
    · rintro ⟨g, hg, hy⟩
      rwa [huniq g hg] at hy
    · exact fun hy ↦ ⟨g₀, hg₀, hy⟩
  have hpt (z : Palomar.normalization X) :
      Palomar.normalizationMap X (g₀ z) = f (Palomar.normalizationMap X z) := by
    rw [← Scheme.Hom.comp_apply, hg₀.1, Scheme.Hom.comp_apply]
  rw [heq]
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, (mem_schemeCriticalZeroFull_iff_of_comp_eq _ f g₀ hg₀.1 z).mp hz, (hpt z).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := (Palomar.normalizationMap X).surjective x
    exact ⟨_, ⟨z, (mem_schemeCriticalZeroFull_iff_of_comp_eq _ f g₀ hg₀.1 z).mpr hx, rfl⟩,
      hpt z⟩

end Pcf.PaperP
