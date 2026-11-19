/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.SixLociCanonical
public import Pcf.PaperP.NuWeightedBridge
public import Pcf.Examples.CharZeroPaperSmoothBranch
public import Pcf.Bounding.AllCodimBlowupMonodromyTransport

/-!
# The valuative branch locus of the six-loci example
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory

namespace Pcf.PaperP.SixLoci

variable (k : Type u) [Field k] [CharZero k]

local instance sourceNormal : Pcf.IsNormalScheme (Spec (.of (Src k))) :=
  Pcf.Examples.CharZeroPaperSmoothBranch.normal_spec (Src k)

local instance sourceNormalizationIso :
    IsIso (Palomar.normalizationMap (Spec (.of (Src k)))) :=
  Pcf.normalScheme_normalizationMap_isIso _

local instance gMapDominant : IsDominant (gMap k) :=
  Pcf.Bounding.AllCodimBlowup.affineSpecMap_isDominant
    (algebraMap (Base k) (Src k)) (by
    intro a b hab
    exact Subtype.ext hab)

local instance nuMapFinite : IsFinite (nuMap k) := by
  have : Algebra.FiniteType (Base k) (Norm k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (Base k) (Norm k)
  have : Module.Finite (Base k) (Norm k) := Algebra.IsIntegral.finite
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

local instance targetNormalizationFinite :
    IsFinite (Palomar.normalizationMap (Spec (.of (Base k)))) := by
  have h : (normalizationIso k).inv ≫ nuMap k =
      Palomar.normalizationMap (Spec (.of (Base k))) := by
    rw [← normalizationIso_comm, Iso.inv_hom_id_assoc]
  rw [← h]
  infer_instance

local instance sourceNormalizationFinite :
    IsFinite (Palomar.normalizationMap (Spec (.of (Src k)))) := inferInstance

local instance sourceLocallyNoetherian :
    IsLocallyNoetherian (Spec (.of (Src k))) := inferInstance

local instance targetLocallyNoetherian :
    IsLocallyNoetherian (Spec (.of (Base k))) := inferInstance

noncomputable def sourceToSpec : Spec (.of (Src k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Src k)))

noncomputable def targetToSpec : Spec (.of (Base k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Base k)))

local instance sourceToSpec_finiteType : LocallyOfFiniteType (sourceToSpec k) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

local instance targetToSpec_finiteType : LocallyOfFiniteType (targetToSpec k) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- Formal unramifiedness is invariant under isomorphisms on both sides. -/
theorem mem_critical_comp_isos {A A' B B' : Scheme.{u}}
    (a : A' ⟶ A) [IsIso a] (g : A ⟶ B) (b : B ⟶ B') [IsIso b]
    (x : A') :
    x ∈ schemeCriticalZeroFull ((a ≫ g) ≫ b) ↔
      a x ∈ schemeCriticalZeroFull g := by
  rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff,
    schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff,
    SchemeStalkNotFormallyUnramifiedAt, SchemeStalkNotFormallyUnramifiedAt, not_iff_not]
  have : IsIso (b.stalkMap ((a ≫ g) x)) :=
    (isIso_iff_isIso_stalkMap b).mp inferInstance |>.2 _
  have : IsIso (a.stalkMap x) :=
    (isIso_iff_isIso_stalkMap a).mp inferInstance |>.2 _
  symm
  calc
    (g.stalkMap (a x)).hom.FormallyUnramified ↔
        ((a ≫ g).stalkMap x).hom.FormallyUnramified := by
      rw [Scheme.Hom.stalkMap_comp]
      exact (RingHom.FormallyUnramified.respectsIso.cancel_right_isIso _ _).symm
    _ ↔ (((a ≫ g) ≫ b).stalkMap x).hom.FormallyUnramified := by
      conv_rhs => rw [Scheme.Hom.stalkMap_comp]
      exact (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso
        (b.stalkMap ((a ≫ g) x)) ((a ≫ g).stalkMap x)).symm

/-- The canonical lift equals the explicit map after identifying the target
normalization and the normal source. -/
theorem canonicalLift_eq_explicit :
    schemeGlobalNormalizationMorphism (gMap k) =
      Palomar.normalizationMap (Spec (.of (Src k))) ≫
        liftMap k ≫ (normalizationIso k).hom := by
  apply (Pcf.eq_schemeGlobalNormalizationMorphism_of_comp (gMap k) _ ?_).symm
  calc
    (Palomar.normalizationMap (Spec (.of (Src k))) ≫
        liftMap k ≫ (normalizationIso k).hom) ≫
        Palomar.normalizationMap (Spec (.of (Base k))) =
      Palomar.normalizationMap (Spec (.of (Src k))) ≫
        (liftMap k ≫ ((normalizationIso k).hom ≫
          Palomar.normalizationMap (Spec (.of (Base k))))) := by simp only [Category.assoc]
    _ = Palomar.normalizationMap (Spec (.of (Src k))) ≫ (liftMap k ≫ nuMap k) := by
      rw [normalizationIso_comm]
    _ = Palomar.normalizationMap (Spec (.of (Src k))) ≫ gMap k := by
      rw [liftMap_comp_nuMap]

/-- No divisor of the canonical normalized source is ramified in the
six-loci example. -/
theorem canonicalLift_not_ramified_divisor
    (p : SchemeDivisorPoint (Palomar.normalization (Spec (.of (Src k))))) :
    ¬ 1 < Palomar.ramificationIndexAt (schemeGlobalNormalizationMorphism (gMap k)) p.1 := by
  intro he
  let F := schemeGlobalNormalizationMorphism (gMap k)
  have : IsFinite F := inferInstance
  have hcrit : p.1 ∈ schemeCriticalZeroFull F :=
    mem_schemeCriticalZeroFull_of_one_lt F p.1 he
  change p.1 ∈ schemeCriticalZeroFull (schemeGlobalNormalizationMorphism (gMap k)) at hcrit
  rw [canonicalLift_eq_explicit, ← Category.assoc] at hcrit
  let ν := Palomar.normalizationMap (Spec (.of (Src k)))
  let x : PrimeSpectrum (Src k) := ν p.1
  have hxcrit : x ∈ schemeCriticalZeroFull (liftMap k) :=
    (mem_critical_comp_isos ν (liftMap k) (normalizationIso k).hom p.1).mp hcrit
  obtain ⟨hu, hv⟩ := support_norm k x ((mem_crit0_specMap_iff x).mp hxcrit)
  haveI : x.asIdeal.IsPrime := x.isPrime
  have hbij : Function.Bijective (ν.stalkMap p.1).hom :=
    ConcreteCategory.bijective_of_isIso (ν.stalkMap p.1)
  have hcodim : Order.coheight (ν p.1) = 1 :=
    (coheight_eq_of_stalkMap_bijective ν p.1 hbij).symm.trans p.2
  have hheight : (ν p.1).asIdeal.height = 1 :=
    (coheight_eq_height (ν p.1)).symm.trans hcodim
  have h2 := two_le_height_of_mem k x.asIdeal hu hv
  change 2 ≤ (ν p.1).asIdeal.height at h2
  rw [hheight] at h2
  exact absurd h2 (by norm_num)

/-- The branch point set from the manuscript's weighted definition is empty. -/
theorem actual_weightedBranchPointSet_empty :
    weightedBranchPointSet (gMap k) = ∅ := by
  rw [weightedBranchPointSet_eq_ramification_image k
    (targetToSpec k) (sourceToSpec k) (gMap k)]
  ext z
  constructor
  · rintro ⟨y, hy1, he, -⟩
    exact False.elim
      (canonicalLift_not_ramified_divisor k ⟨y, hy1⟩ he)
  · exact False.elim

/-- The actual normalized branch locus of the six-loci example is empty. -/
theorem actual_weightedBranchLocus_empty :
    weightedBranchLocus (gMap k) = ∅ := by
  simp [weightedBranchLocus, actual_weightedBranchPointSet_empty]

end Pcf.PaperP.SixLoci
