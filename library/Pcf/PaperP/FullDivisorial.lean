/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.FullLoci
public import Pcf.Stacks.Purity.Tag0BMBSchemeAPI
public import Pcf.Stacks.Common.RegularNormal
public import Pcf.Bounding.GlobalNormalizationNormal
public import Pcf.Bounding.NormalSchemePCFComparison
public import Pcf.Bounding.SchemeDynamics
public import Pcf.Bounding.InvariantDivisorGeometry

/-!
# The full locus over a regular target is divisorial (`prop:full-divisorial`)

`latex/paper-p.tex`, Proposition `prop:full-divisorial`: for a finite surjective morphism
`g : A → B` of varieties over a field of characteristic zero, with `A` normal and `B` regular,
`Crit₀(g) = Crit₀^div(g)` and `Branch₀(g) = Branch₀^div(g)`.

Encoding. `Crit₀^div(g)` is the union of the integral effective divisors of `A` contained in
`Crit₀(g)`; an integral effective divisor is the closure of a codimension-one point
(`SchemeDivisorPoint`, coheight one). So `Crit₀ = Crit₀^div` is stated as
`Crit₀(g) = ⋃ (P : SchemeDivisorPoint A) (_ : closure {P} ⊆ Crit₀(g)), closure {P}`, and
likewise for `Branch₀` on `B`. Variants use the library's divisor sets
`schemeUnnormalizedCriticalZero` and `schemeUnnormalizedBranchZero`.

Proof (as in the source). If `x ∈ Crit₀` has `dim 𝒪_{A,x} ≥ 1` and every codimension-one
generization of `x` were outside `Crit₀`, purity of the branch locus (Stacks `0BMB`,
`Pcf.Stacks.exists_etale_of_zariskiNagataPurity_of_locallyOfFiniteType`) would make `g` étale at
`x`; `dim 𝒪_{A,x} = dim 𝒪_{B,g x}` since `B` is normal. If `dim 𝒪_{A,x} = 0`, `x` is the generic
point, where `g` is étale in characteristic zero. The `Branch₀` statement follows by taking
images: `g` is closed and preserves coheight.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Pcf.PaperP

variable {X Y : Scheme.{u}}

/-- A scheme all of whose stalks are regular local rings is normal (Stacks `0567`). -/
theorem isNormalScheme_of_isRegularLocalRing_stalk (Y : Scheme.{u}) [IsIntegral Y]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) : IsNormalScheme Y :=
  isNormalScheme_of_stalk_integrallyClosed Y fun y ↦
    have := hreg y
    Stacks.isIntegrallyClosed_of_isRegularLocalRing _

/-- Purity with a generic étaleness hypothesis. Every point `x ∈ Crit₀(g)` has a
codimension-one generization `x'` that still lies in `Crit₀(g)`.

Hypotheses: `X`, `Y` integral, `Y` locally Noetherian, `g` finite and dominant, `X` normal, every
stalk of `Y` a regular local ring, and `g` formally étale at its generic point. -/
theorem exists_coheight_eq_one_specializes_mem_schemeCriticalZeroFull_of_genericEtale
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (hgeneric : (g.stalkMap (genericPoint X)).hom.FormallyEtale)
    {x : X} (hx : x ∈ schemeCriticalZeroFull g) :
    ∃ x' : X, Order.coheight x' = 1 ∧ x' ⤳ x ∧ x' ∈ schemeCriticalZeroFull g := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNormalScheme Y := isNormalScheme_of_isRegularLocalRing_stalk Y hreg
  rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff] at hx
  by_cases hpos : 1 ≤ ringKrullDim (X.presheaf.stalk x)
  · by_contra hne
    push Not at hne
    have := hreg (g x)
    have := IsNormalScheme.stalk_integrallyClosed X x
    have hdim : ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (g x)) := by
      rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
        coheight_apply_eq_of_finite_dominant_normal]
    obtain ⟨W, hxW, hW⟩ :=
      Stacks.exists_etale_of_zariskiNagataPurity_of_locallyOfFiniteType g x
      (g.quasiFiniteAt x) hdim hpos fun x' hx'x hx'1 ↦ by
        have hc : Order.coheight x' = 1 := by
          rw [ringKrullDim_stalk_eq_coheight] at hx'1
          exact_mod_cast hx'1
        have h := hne x' hc hx'x
        rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff,
          SchemeStalkNotFormallyUnramifiedAt, not_not] at h
        exact h
    have h := hW.stalkMap_formallyEtale ⟨x, hxW⟩
    rw [Scheme.Hom.stalkMap_comp W.ι g ⟨x, hxW⟩] at h
    have hfe := (@RingHom.RespectsIso.cancel_right_isIso _ formallyEtale_respectsIso _ _ _
      (g.stalkMap (W.ι ⟨x, hxW⟩)) (W.ι.stalkMap ⟨x, hxW⟩)
      (IsOpenImmersion.instIsIsoCommRingCatStalkMap W.ι ⟨x, hxW⟩)).mp h
    let := (g.stalkMap x).hom.toAlgebra
    have : Algebra.FormallyEtale (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := hfe
    exact hx (inferInstance :
      Algebra.FormallyUnramified (Y.presheaf.stalk (g x)) (X.presheaf.stalk x))
  · exfalso
    have h0 : Order.coheight x = 0 := by
      rw [ringKrullDim_stalk_eq_coheight] at hpos
      have : Order.coheight x < 1 := by exact_mod_cast not_le.mp hpos
      exact Order.lt_one_iff.mp this
    have hle : x ≤ genericPoint X :=
      Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ x))
    obtain rfl : x = genericPoint X :=
      ((Scheme.le_iff_specializes.mp (Order.coheight_eq_zero.mp h0 hle)).antisymm
        (Scheme.le_iff_specializes.mp hle)).eq
    let := (g.stalkMap (genericPoint X)).hom.toAlgebra
    have : Algebra.FormallyEtale (Y.presheaf.stalk (g (genericPoint X)))
        (X.presheaf.stalk (genericPoint X)) := hgeneric
    exact hx (inferInstance : Algebra.FormallyUnramified
      (Y.presheaf.stalk (g (genericPoint X))) (X.presheaf.stalk (genericPoint X)))

/-- **Key step of `prop:full-divisorial`.** The characteristic-zero specialization of the
generic-étale purity lemma, with the manuscript's field hypothesis. -/
theorem exists_coheight_eq_one_specializes_mem_schemeCriticalZeroFull
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (k : Type u) [Field k] [CharZero k] (s : Y ⟶ Spec (.of k))
    {x : X} (hx : x ∈ schemeCriticalZeroFull g) :
    ∃ x' : X, Order.coheight x' = 1 ∧ x' ⤳ x ∧ x' ∈ schemeCriticalZeroFull g := by
  have := charZero_stalk_of_field k s (genericPoint Y)
  exact exists_coheight_eq_one_specializes_mem_schemeCriticalZeroFull_of_genericEtale g
    hreg (formallyEtale_stalkMap_genericPoint_of_cover_charZero g) hx

/-- **`prop:full-divisorial`, `Crit₀ = Crit₀^div`.** `Crit₀(g) = Supp Ω_{A/B}` is the union of
the closures of the codimension-one points `P` of `A` (integral effective divisors) with
`closure {P} ⊆ Crit₀(g)`.

Hypotheses (for a finite surjective morphism of varieties over a field of characteristic zero,
`A` normal, `B` regular): `X`, `Y` integral, `Y` locally Noetherian, `g` finite and dominant,
`X` normal (`IsNormalScheme`), every stalk of `Y` regular, and a structure map `s : Y → Spec k`
with `CharZero k`. Finite type over `k` is not needed. -/
theorem schemeCriticalZeroFull_eq_iUnion_divisors
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (k : Type u) [Field k] [CharZero k] (s : Y ⟶ Spec (.of k)) :
    schemeCriticalZeroFull g =
      ⋃ (P : SchemeDivisorPoint X) (_ : closure {P.1} ⊆ schemeCriticalZeroFull g),
        closure {P.1} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨x', hc, hx'x, hx'⟩ :=
      exists_coheight_eq_one_specializes_mem_schemeCriticalZeroFull g hreg k s hx
    refine Set.mem_iUnion₂.2 ⟨⟨x', hc⟩, ?_, specializes_iff_mem_closure.mp hx'x⟩
    exact (isClosed_schemeCriticalZeroFull g).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hx')
  · exact Set.iUnion₂_subset fun _ h ↦ h

/-- `prop:full-divisorial`, `Crit₀ = Crit₀^div`, with the library's divisorial locus
`schemeUnnormalizedCriticalZero g` (codimension-one points with non-formally-unramified stalk
map): `Crit₀(g) = ⋃_{P ∈ Crit₀^div(g)} closure {P}`. Same hypotheses as
`schemeCriticalZeroFull_eq_iUnion_divisors`. -/
theorem schemeCriticalZeroFull_eq_iUnion_schemeUnnormalizedCriticalZero
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (k : Type u) [Field k] [CharZero k] (s : Y ⟶ Spec (.of k)) :
    schemeCriticalZeroFull g = ⋃ P ∈ schemeUnnormalizedCriticalZero g, closure {P.1} := by
  rw [schemeCriticalZeroFull_eq_iUnion_divisors g hreg k s]
  congr! 3 with P
  rw [(isClosed_schemeCriticalZeroFull g).closure_subset_iff, Set.singleton_subset_iff,
    schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff]
  rfl

/-- **`prop:full-divisorial`, `Branch₀ = Branch₀^div`.** `Branch₀(g) = g(Supp Ω_{A/B})` is the
union of the closures of the codimension-one points `E` of `B` with `closure {E} ⊆ Branch₀(g)`.
Same hypotheses as `schemeCriticalZeroFull_eq_iUnion_divisors`. -/
theorem schemeBranchZeroFull_eq_iUnion_divisors
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (k : Type u) [Field k] [CharZero k] (s : Y ⟶ Spec (.of k)) :
    schemeBranchZeroFull g =
      ⋃ (E : SchemeDivisorPoint Y) (_ : closure {E.1} ⊆ schemeBranchZeroFull g),
        closure {E.1} := by
  have : IsNormalScheme Y := isNormalScheme_of_isRegularLocalRing_stalk Y hreg
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hc, hx'x, hx'⟩ :=
      exists_coheight_eq_one_specializes_mem_schemeCriticalZeroFull g hreg k s hx
    have hc' : Order.coheight (g x') = 1 := by
      rw [coheight_apply_eq_of_finite_dominant_normal]; exact hc
    refine Set.mem_iUnion₂.2 ⟨⟨g x', hc'⟩, ?_,
      specializes_iff_mem_closure.mp (hx'x.map g.continuous)⟩
    exact (isClosed_schemeBranchZeroFull g).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨x', hx', rfl⟩)
  · exact Set.iUnion₂_subset fun _ h ↦ h

/-- `prop:full-divisorial`, `Branch₀ = Branch₀^div`, with the library's divisorial locus
`schemeUnnormalizedBranchZero g` (divisors with non-reduced fibre):
`Branch₀(g) = ⋃_{E ∈ Branch₀^div(g)} closure {E}`. The extra instance family
`∀ U, Algebra k Γ(Y, U)` is what `schemeUnnormalizedBranchZero_eq_divisors_in_full` needs. -/
theorem schemeBranchZeroFull_eq_iUnion_schemeUnnormalizedBranchZero
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormalScheme X]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (k : Type u) [Field k] [CharZero k] (s : Y ⟶ Spec (.of k))
    [∀ U : Y.affineOpens, Algebra k Γ(Y, U)] :
    schemeBranchZeroFull g = ⋃ E ∈ schemeUnnormalizedBranchZero g, closure {E.1} := by
  rw [schemeBranchZeroFull_eq_iUnion_divisors g hreg k s,
    schemeUnnormalizedBranchZero_eq_divisors_in_full g k]
  rfl

end Pcf.PaperP
