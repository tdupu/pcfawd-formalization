/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.LociComparedFull
public import Pcf.PaperP.BranchZero
public import Pcf.Bounding.InvariantDivisorGeometry
public import Pcf.Bounding.DimensionTermination
public import Pcf.PaperP.StarPCFClosed
public import Pcf.Unnormalized.Recursive
public import Pcf.Bounding.PcfAllTheWayDownScheme
public import Pcf.Unnormalized.SchemeNormalUnnormalized
public import Pcf.PaperCharZero.SupportingDimensionOne

/-!
# The full branch locus on an integral curve

`latex/paper-p.tex`, unlabelled paragraph following `q:zero-restriction`:
on an integral curve the full `Branch₀` and its divisorial part agree. This
is a prerequisite for the affirmative dimension-two restriction assertion.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Pcf.PaperP

variable {X Y : Scheme.{u}}

set_option linter.style.haveILetI false

private theorem end_pow_apply_eq_iterate_curve
    {Z : Scheme.{u}} (f : Z ⟶ Z) (m : ℕ) (x : Z) :
    (End.of f ^ m).asHom x = (f : Z → Z)^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [pow_succ', End.mul_asHom, Scheme.Hom.comp_apply,
        Function.iterate_succ_apply', ih]

/-- On an integral scheme whose points have coheight at most one, every point of a proper
closed subset has coheight one. -/
theorem coheight_eq_one_of_mem_proper_closed_of_le_one
    [IsIntegral Y] (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    {B : Set Y} (_hB : IsClosed B) (hgen : genericPoint Y ∉ B)
    {y : Y} (hy : y ∈ B) : Order.coheight y = 1 := by
  have hne : Order.coheight y ≠ 0 := by
    intro hzero
    have hle : y ≤ genericPoint Y :=
      Scheme.le_iff_specializes.mpr ((genericPoint_spec Y).specializes (Set.mem_univ y))
    obtain rfl : y = genericPoint Y :=
      ((Scheme.le_iff_specializes.mp (Order.coheight_eq_zero.mp hzero hle)).antisymm
        (Scheme.le_iff_specializes.mp hle)).eq
    exact hgen hy
  exact le_antisymm (hdim y) (Order.one_le_iff_ne_zero.mpr hne)

/-- The full `Branch₀(g)` on an integral curve is the union of the integral effective
divisors it contains. No normality of the curve is required. -/
theorem schemeBranchZeroFull_eq_sUnion_divisorsIn_of_curve
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [CharZero (Y.presheaf.stalk (genericPoint Y))]
    (hdim : ∀ y : Y, Order.coheight y ≤ 1) :
    schemeBranchZeroFull g = ⋃₀ divisorsIn (schemeBranchZeroFull g) := by
  have hclosed := isClosed_schemeBranchZeroFull g
  have hgen := genericPoint_notMem_schemeBranchZeroFull g
  exact eq_sUnion_divisorsIn_of_forall_coheight hclosed
    (fun _ hy => coheight_eq_one_of_mem_proper_closed_of_le_one hdim hclosed hgen hy)

/-- Dimension form of the preceding result: on any integral scheme of topological
Krull dimension at most one, the full `Branch₀` is divisorial. -/
theorem schemeBranchZeroFull_eq_sUnion_divisorsIn_of_dim_le_one
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [CharZero (Y.presheaf.stalk (genericPoint Y))]
    (hdim : topologicalKrullDim Y ≤ 1) :
    schemeBranchZeroFull g = ⋃₀ divisorsIn (schemeBranchZeroFull g) := by
  have hkrull : Order.krullDim Y ≤ 1 :=
    (scheme_orderKrullDim_eq_topologicalKrullDim (X := Y)).le.trans hdim
  have hcoh : ∀ y : Y, Order.coheight y ≤ 1 := by
    intro y
    have h := (Order.coheight_le_krullDim y).trans hkrull
    exact_mod_cast h
  exact schemeBranchZeroFull_eq_sUnion_divisorsIn_of_curve g hcoh

/-- Pointwise bridge from the full branch locus on a curve to the original
`Branch₀^div` divisor-point set used by `IsSchemeUnnormalizedPCF`. -/
theorem schemeBranchZeroFull_eq_val_image_unnormalized_of_curve
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y]
    (k : Type u) [Field k] [CharZero k]
    [∀ U : Y.affineOpens, Algebra k Γ(Y, U)]
    [CharZero (Y.presheaf.stalk (genericPoint Y))]
    (hdim : ∀ y : Y, Order.coheight y ≤ 1) :
    schemeBranchZeroFull g = Subtype.val '' schemeUnnormalizedBranchZero g := by
  ext y
  constructor
  · intro hy
    have hc : Order.coheight y = 1 :=
      coheight_eq_one_of_mem_proper_closed_of_le_one hdim
        (isClosed_schemeBranchZeroFull g)
        (genericPoint_notMem_schemeBranchZeroFull g) hy
    let E : SchemeDivisorPoint Y := ⟨y, hc⟩
    have hE : E ∈ schemeUnnormalizedBranchZero g :=
      (mem_schemeUnnormalizedBranchZero_iff_mem_image_differentialSupport g k E).2 hy
    exact ⟨E, hE, rfl⟩
  · rintro ⟨E, hE, rfl⟩
    exact (mem_schemeUnnormalizedBranchZero_iff_mem_image_differentialSupport g k E).1 hE

/-- The generic points of the divisorial postcritical set are precisely the
forward iterates of the generic points of the divisorial branch set. -/
theorem val_image_unnormalizedPostcriticalSet_eq_iterates
    (i : Bool) (k : Type u) [Field k]
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : Y ⟶ Y) [IsFinite f] [IsDominant f] :
    Subtype.val '' schemeUnnormalizedPostcriticalSet i k s f =
      ⋃ n : ℕ, (f : Y → Y)^[n] ''
        (Subtype.val '' schemeUnnormalizedBranch i f) := by
  ext x
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨n, E, hE, rfl⟩ := Set.mem_iUnion.mp hD
    refine Set.mem_iUnion.mpr ⟨n, E.1, ⟨E, hE, rfl⟩, ?_⟩
    rw [schemeDivisorIterateOfFiniteType_val]
    exact (end_pow_apply_eq_iterate_curve f n E.1).symm
  · intro hx
    obtain ⟨n, _, ⟨E, hE, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hx
    refine ⟨_, Set.mem_iUnion.mpr ⟨n, E, hE, rfl⟩, ?_⟩
    change (schemeDivisorIterateOfFiniteType k s f n E).1 = (f : Y → Y)^[n] E.1
    exact (schemeDivisorIterateOfFiniteType_val k s f n E).trans
      (end_pow_apply_eq_iterate_curve f n E.1)

/-- If the full and divisorial branch points agree, their pointwise postcritical
sets agree as well. -/
theorem schemePostcriticalFull_eq_val_image_unnormalizedPostcriticalSet
    (k : Type u) [Field k]
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : Y ⟶ Y) [IsFinite f] [IsDominant f]
    (hbranch : schemeBranchZeroFull f =
      Subtype.val '' schemeUnnormalizedBranch false f) :
    schemePostcriticalFull (schemeBranchZeroFull f) f =
      Subtype.val '' schemeUnnormalizedPostcriticalSet false k s f := by
  calc
    schemePostcriticalFull (schemeBranchZeroFull f) f =
        ⋃ n : ℕ, (f : Y → Y)^[n] ''
          (Subtype.val '' schemeUnnormalizedBranch false f) := by
      rw [schemePostcriticalFull, hbranch]
    _ = _ := (val_image_unnormalizedPostcriticalSet_eq_iterates false k s f).symm

/-- A coheight-one point of an integral scheme with all coheights at most one
is closed. -/
theorem isClosed_singleton_of_coheight_one_of_le_one
    [IsIntegral Y] (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    {y : Y} (hy : Order.coheight y = 1) : IsClosed ({y} : Set Y) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_contra hne
  have hle : z ≤ y := specializes_iff_mem_closure.mpr hz
  have hlt : z < y := lt_iff_le_not_ge.mpr ⟨hle, fun hge =>
    hne (Set.mem_singleton_iff.mpr (Specializes.antisymm hge hle).eq)⟩
  have h := Order.coheight_add_one_le hlt
  rw [hy] at h
  exact absurd (h.trans (hdim z)) (by norm_num)

/-- On an integral curve, finite divisorial `0`-postcritical orbit implies the
full `0`-PCF condition. This is the key bridge in the dimension-two paragraph
after `q:zero-restriction`. -/
theorem isStarPCF_branchZeroFull_of_isSchemeUnnormalizedPCF_curve
    (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : Y ⟶ Y) [IsFinite f] [IsDominant f]
    (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    (hpcf : IsSchemeUnnormalizedPCF false k s f) :
    IsStarPCF (schemeBranchZeroFull f) f := by
  letI : CharZero (Y.presheaf.stalk (genericPoint Y)) :=
    charZero_stalk_of_field k s (genericPoint Y)
  letI (U : Y.affineOpens) : Algebra k Γ(Y, U) := schemeAffineAlgebraOfField k s U
  have hbranch : schemeBranchZeroFull f =
      Subtype.val '' schemeUnnormalizedBranch false f := by
    simpa only [schemeUnnormalizedBranch, Bool.false_eq_true, ↓reduceIte] using
      schemeBranchZeroFull_eq_val_image_unnormalized_of_curve f k hdim
  let S : Set Y := Subtype.val '' schemeUnnormalizedPostcriticalSet false k s f
  have hfinite : S.Finite := by
    change (schemeUnnormalizedPostcriticalSet false k s f).Finite at hpcf
    exact hpcf.image _
  have hclosed : IsClosed S := by
    have hS : S = ⋃ y ∈ S, ({y} : Set Y) := by ext y; simp
    rw [hS]
    apply hfinite.isClosed_biUnion
    intro y hy
    obtain ⟨D, _, rfl⟩ := hy
    exact isClosed_singleton_of_coheight_one_of_le_one hdim D.2
  have hpost : schemePostcriticalFull (schemeBranchZeroFull f) f = S :=
    schemePostcriticalFull_eq_val_image_unnormalizedPostcriticalSet k s f hbranch
  exact isStarPCF_of_isClosed_schemePostcriticalFull f
    (isClosed_schemeBranchZeroFull f) (hpost ▸ hclosed)

/-- On an integral curve in characteristic zero, full `0`-PCF is equivalent
to divisorial `0`-PCF. The dimension bound is pointwise coheight at most one;
it holds when `topologicalKrullDim Y = 1`. -/
theorem isStarPCF_branchZeroFull_iff_isSchemeUnnormalizedPCF_curve
    (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : Y ⟶ Y) [IsFinite f] [IsDominant f]
    (hdim : ∀ y : Y, Order.coheight y ≤ 1) :
    IsStarPCF (schemeBranchZeroFull f) f ↔
      IsSchemeUnnormalizedPCF false k s f := by
  constructor
  · intro hstar
    letI : CharZero (Y.presheaf.stalk (genericPoint Y)) :=
      charZero_stalk_of_field k s (genericPoint Y)
    letI (U : Y.affineOpens) : Algebra k Γ(Y, U) := schemeAffineAlgebraOfField k s U
    have hbranch : schemeBranchZeroFull f =
        Subtype.val '' schemeUnnormalizedBranch false f := by
      simpa only [schemeUnnormalizedBranch, Bool.false_eq_true, ↓reduceIte] using
        schemeBranchZeroFull_eq_val_image_unnormalized_of_curve f k hdim
    let P : Set Y := schemePostcriticalFull (schemeBranchZeroFull f) f
    have hpost : P = Subtype.val '' schemeUnnormalizedPostcriticalSet false k s f :=
      schemePostcriticalFull_eq_val_image_unnormalizedPostcriticalSet k s f hbranch
    have hclosed : IsClosed P :=
      isClosed_schemePostcriticalFull_of_isStarPCF f (isClosed_schemeBranchZeroFull f) hstar
    have hgen : genericPoint Y ∉ P := by
      rw [hpost]
      rintro ⟨D, _, hD⟩
      have hzero : Order.coheight (genericPoint Y) = 0 :=
        Order.coheight_eq_zero.mpr (fun y _ => genericPoint_specializes y)
      have hOne : Order.coheight (genericPoint Y) = 1 := hD ▸ D.2
      exact one_ne_zero (hOne.symm.trans hzero)
    have hproper : P ≠ Set.univ := by
      intro heq
      exact hgen (heq ▸ Set.mem_univ (genericPoint Y))
    have hfinite : {D : SchemeDivisorPoint Y | D.1 ∈ P}.Finite :=
      finite_schemeDivisorPoint_mem_of_isClosed hclosed hproper
    change (schemeUnnormalizedPostcriticalSet false k s f).Finite
    exact hfinite.subset fun D hD => by
      change D.1 ∈ P
      rw [hpost]
      exact ⟨D, hD, rfl⟩
  · exact isStarPCF_branchZeroFull_of_isSchemeUnnormalizedPCF_curve k s f hdim

/-- Dimension-theoretic form of the full/divisorial `0`-PCF equivalence on a
curve; valid also for dimension zero. -/
theorem isStarPCF_branchZeroFull_iff_isSchemeUnnormalizedPCF_of_dim_le_one
    (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : Y ⟶ Y) [IsFinite f] [IsDominant f]
    (hdim : topologicalKrullDim Y ≤ 1) :
    IsStarPCF (schemeBranchZeroFull f) f ↔
      IsSchemeUnnormalizedPCF false k s f := by
  have hkrull : Order.krullDim Y ≤ 1 :=
    (scheme_orderKrullDim_eq_topologicalKrullDim (X := Y)).le.trans hdim
  have hcoh : ∀ y : Y, Order.coheight y ≤ 1 := by
    intro y
    exact_mod_cast (Order.coheight_le_krullDim y).trans hkrull
  exact isStarPCF_branchZeroFull_iff_isSchemeUnnormalizedPCF_curve k s f hcoh

/-- A point whose forward iterate is the generic point was already generic, for a
finite self-map of an integral scheme. -/
theorem eq_genericPoint_of_iterate_eq_genericPoint_of_isFinite
    {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (n : ℕ) (x : X)
    (hx : (f : X → X)^[n] x = genericPoint X) : x = genericPoint X := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at hx
      apply ih x
      exact eq_genericPoint_of_map_eq_genericPoint_of_isFinite f _ hx

/-- Full `0`-PCF implies finiteness of the normalized weighted postcritical
generic points in characteristic zero. This supplies the ambient implication
used in the dimension-two paragraph after `q:zero-restriction`. -/
theorem weightedPostcriticalPointSet_finite_of_isStarPCF_branchZeroFull
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hpcf : IsStarPCF (schemeBranchZeroFull f) f) :
    letI : IsFinite (Palomar.normalizationMap X) :=
      schemeGlobalNormalizationMap_isFinite X k s
    (weightedPostcriticalPointSet f).Finite := by
  letI : IsFinite (Palomar.normalizationMap X) :=
    schemeGlobalNormalizationMap_isFinite X k s
  letI : CharZero (X.presheaf.stalk (genericPoint X)) :=
    charZero_stalk_of_field k s (genericPoint X)
  letI (U : X.affineOpens) : Algebra k Γ(X, U) := schemeAffineAlgebraOfField k s U
  let P : Set X := schemePostcriticalFull (schemeBranchZeroFull f) f
  have hclosed : IsClosed P :=
    isClosed_schemePostcriticalFull_of_isStarPCF f
      (isClosed_schemeBranchZeroFull f) hpcf
  have hgen : genericPoint X ∉ P := by
    intro h
    obtain ⟨n, x, hx, hxn⟩ := Set.mem_iUnion.mp h
    have hxgen : x = genericPoint X :=
      eq_genericPoint_of_iterate_eq_genericPoint_of_isFinite f n x hxn
    exact genericPoint_notMem_schemeBranchZeroFull f (hxgen ▸ hx)
  have hfinite : {x : X | x ∈ P ∧ Order.coheight x = 1}.Finite :=
    finite_coheight_one_of_isClosed P hclosed hgen
  have hcoh (n : ℕ) {x : X} (hx : x ∈ weightedBranchPointSet f) :
      Order.coheight ((f : X → X)^[n] x) = 1 := by
    induction n with
    | zero => exact weightedBranchPointSet_coheight_one k s f hx
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact coheight_apply_eq_one_of_finite_of_locallyOfFiniteType k s f ⟨_, ih⟩
  apply hfinite.subset
  intro y hy
  obtain ⟨n, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
  have hxfull : x ∈ schemeBranchZeroFull f := by
    obtain ⟨E, heq, hE⟩ :=
      weightedBranchPointSet_subset_schemeUnnormalizedBranchZero_points f k s s hx
    subst x
    exact (mem_schemeUnnormalizedBranchZero_iff_mem_image_differentialSupport
      f k E).1 hE
  exact ⟨Set.mem_iUnion.mpr ⟨n, x, hxfull, rfl⟩, hcoh n hx⟩

/-- The dimension-two restriction step after `q:zero-restriction`, starting
from normalized-PCF finiteness, as required by the labelled descent
proposition. -/
theorem normalSurface_invariantDivisor_isStarPCF_of_normalizedPCF
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hpcf : (letI : IsFinite (Palomar.normalizationMap X) :=
      schemeGlobalNormalizationMap_isFinite X k s
      (weightedPostcriticalPointSet f).Finite))
    (hdim : topologicalKrullDim X ≤ (2 : WithBot ℕ∞))
    (B : SchemeDivisorPoint X) (hB : f B.1 = B.1) :
    let g := B.invariantClosureMap f hB
    IsStarPCF (schemeBranchZeroFull g) g := by
  let g := B.invariantClosureMap f hB
  let sB := (pointClosureIdealSheaf B.1).subschemeι ≫ s
  have hdimB : topologicalKrullDim (pointClosureIdealSheaf B.1).subscheme ≤ 1 :=
    PaperCharZero.divisorClosure_dimension_le B 1 (by simpa using hdim)
  have hdiv : IsSchemeUnnormalizedPCF false k sB g :=
    (paperP_normalInvariantDivisor_isSchemeUnnormalizedPCF k s f hpcf B hB).2
  exact (isStarPCF_branchZeroFull_iff_isSchemeUnnormalizedPCF_of_dim_le_one
    k sB g hdimB).2 hdiv

/-- The affirmative dimension-two answer after `q:zero-restriction` in
`latex/paper-p.tex`: a finite dominant full `0`-PCF self-map of a normal
integral surface restricts to a full `0`-PCF map on every invariant integral
effective divisor, using its reduced closure as the target curve. -/
theorem normalSurface_invariantDivisor_isStarPCF_of_isStarPCF
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hpcf : IsStarPCF (schemeBranchZeroFull f) f)
    (hdim : topologicalKrullDim X ≤ (2 : WithBot ℕ∞))
    (B : SchemeDivisorPoint X) (hB : f B.1 = B.1) :
    let g := B.invariantClosureMap f hB
    IsStarPCF (schemeBranchZeroFull g) g := by
  exact normalSurface_invariantDivisor_isStarPCF_of_normalizedPCF k s f
    (weightedPostcriticalPointSet_finite_of_isStarPCF_branchZeroFull k s f hpcf)
    hdim B hB

end Pcf.PaperP
