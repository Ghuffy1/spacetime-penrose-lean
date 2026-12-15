import JSPPenrose.SurfacePrincipalRepresentative
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
A bounded linear family of actual surface principal solutions has a
compact continuous-representative map, by the derived local Holder
bounds and finite-chart Arzela-Ascoli.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace NNReal ENNReal

variable {M S E : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance surfacePrincipalC0Instance0 : MeasurableSpace M := borel M
local instance surfacePrincipalC0Instance1 : BorelSpace M := ⟨rfl⟩
local instance surfacePrincipalC0Instance2 : MeasurableSpace S := borel S
local instance surfacePrincipalC0Instance3 : BorelSpace S := ⟨rfl⟩

theorem H1.exists_compact_continuous_principal_lift (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (solution : E →L[ℝ] H1 surface data)
    (source : E →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data))
    (hequation : ∀ value test, H1.dirichletForm surface data (solution value) test =
      inner ℝ (source value) (H1.valueMap surface data test)) :
    ∃ representative : E →L[ℝ] C(S, ℝ), IsCompactOperator representative ∧
      ∀ value, (representative value : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
        (H1.valueMap surface data (solution value) : S → ℝ) := by
  classical
  let : IsFiniteMeasure (surface.inducedAreaMeasure data) :=
    ⟨surface.inducedAreaMeasure_univ_lt_top data⟩
  let : Measure.IsOpenPosMeasure (surface.inducedAreaMeasure data) :=
    surface.inducedAreaMeasure_isOpenPosMeasure data
  let representative : E → C(S, ℝ) := fun value => Classical.choose
    (H1.exists_continuous_principal_representative surface data (solution value)
      (source value) (hequation value))
  have hrepresentative (value : E) :
      (representative value : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
        (H1.valueMap surface data (solution value) : S → ℝ) :=
    Classical.choose_spec (H1.exists_continuous_principal_representative surface data
      (solution value) (source value) (hequation value))
  let inclusion := ContinuousMap.toLp (E := ℝ) 2 (surface.inducedAreaMeasure data) ℝ
  have hinclusion (value : E) : inclusion (representative value) =
      H1.valueMap surface data (solution value) := by
    apply Lp.ext
    exact Filter.EventuallyEq.trans
      (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (surface.inducedAreaMeasure data) (representative value))
      (hrepresentative value)
  have hinjective : Function.Injective inclusion :=
    ContinuousMap.toLp_injective (surface.inducedAreaMeasure data)
  let linear : E →ₗ[ℝ] C(S, ℝ) :=
    { toFun := representative
      map_add' := fun first second => by
        apply hinjective
        rw [map_add, hinclusion, hinclusion, hinclusion, map_add, map_add]
      map_smul' := fun scalar value => by
        apply hinjective
        rw [map_smul, hinclusion, hinclusion, map_smul, map_smul]
        rfl }
  have hlocal (center : S) := H1.principal_representative_local_bounds surface data center
  choose radius hradius constant hconstant holder htarget hlocalBounds using hlocal
  have hcover : (univ : Set S) ⊆ ⋃ center : S, chartBall center (radius center) := by
    intro point _
    exact mem_iUnion.mpr ⟨point, mem_chartBall_self point (hradius point)⟩
  obtain ⟨indices, hindices⟩ := isCompact_univ.elim_finite_subcover
    (fun center : S => chartBall center (radius center))
    (fun center => chartBall_isOpen center (radius center)) hcover
  let bound : ℝ := (∑ center ∈ indices, constant center) * (‖solution‖ + ‖source‖)
  have hbound : 0 ≤ bound := mul_nonneg (Finset.sum_nonneg (fun center _ => hconstant center))
    (add_nonneg (norm_nonneg solution) (norm_nonneg source))
  have hnorm (value : E) : ‖linear value‖ ≤ bound * ‖value‖ := by
    apply (ContinuousMap.norm_le (linear value) (mul_nonneg hbound (norm_nonneg value))).mpr
    intro point
    obtain ⟨center, hcenter, hpoint⟩ := mem_iUnion₂.mp (hindices (mem_univ point))
    have hpointBound := (hlocalBounds center (solution value) (source value)
      (representative value) (hequation value) (hrepresentative value)).1 point hpoint
    have hconstantBound : constant center ≤ ∑ other ∈ indices, constant other :=
      Finset.single_le_sum (fun other _ => hconstant other) hcenter
    calc
      ‖linear value point‖ ≤ constant center * (‖solution value‖ + ‖source value‖) := hpointBound
      _ ≤ (∑ other ∈ indices, constant other) *
          ((‖solution‖ + ‖source‖) * ‖value‖) :=
        mul_le_mul hconstantBound
          (by nlinarith [solution.le_opNorm value, source.le_opNorm value])
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.sum_nonneg (fun other _ => hconstant other))
      _ = bound * ‖value‖ := by dsimp [bound]; ring
  let continuousLinear := linear.mkContinuous bound hnorm
  have hcontinuousLinear (value : E) : continuousLinear value = representative value := rfl
  have hequicontinuous : Equicontinuous
      (fun value : (closedBall (0 : E) 1) => (continuousLinear value.val : S → ℝ)) := by
    intro center
    let chart := extChartAt (𝓡 2) center
    let modulus : S → ℝ := fun point =>
      (holder center : ℝ) * (‖solution‖ + ‖source‖) * dist (chart center) (chart point) ^ (1 / 2 : ℝ)
    have hchart : ContinuousAt chart center := continuousAt_extChartAt center
    have hmodulus : Tendsto modulus (𝓝 center) (𝓝 0) := by
      have hdistance : ContinuousAt (fun point => dist (chart center) (chart point)) center :=
        continuousAt_const.dist hchart
      have hpower := hdistance.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      have h := hpower.const_mul ((holder center : ℝ) * (‖solution‖ + ‖source‖))
      simpa only [dist_self, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] using h.tendsto
    apply Metric.equicontinuousAt_of_continuity_modulus modulus hmodulus
    filter_upwards [(chartBall_isOpen center (radius center)).mem_nhds
      (mem_chartBall_self center (hradius center))] with point hpoint value
    have hnormValue : ‖value.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using value.property
    have hsum : ‖solution value.val‖ + ‖source value.val‖ ≤ ‖solution‖ + ‖source‖ := by
      have hfirst := (solution.le_opNorm value.val).trans
        (mul_le_of_le_one_right (norm_nonneg solution) hnormValue)
      have hsecond := (source.le_opNorm value.val).trans
        (mul_le_of_le_one_right (norm_nonneg source) hnormValue)
      exact add_le_add hfirst hsecond
    have hpointBound := (hlocalBounds center (solution value.val) (source value.val)
      (representative value.val) (hequation value.val) (hrepresentative value.val)).2
        center (mem_chartBall_self center (hradius center)) point hpoint
    exact hpointBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (holder center).coe_nonneg)
      (Real.rpow_nonneg dist_nonneg _))
  let equivalence := ContinuousMap.linearIsometryBoundedOfCompact S ℝ ℝ
  let family : Set (BoundedContinuousFunction S ℝ) := equivalence '' (continuousLinear '' closedBall (0 : E) 1)
  have hequicontinuousFamily : Equicontinuous ((↑) : family → S → ℝ) := by
    have hfamilyWitness : ∀ member : family, ∃ value : E,
        value ∈ closedBall (0 : E) 1 ∧ equivalence (continuousLinear value) = member.val := by
      intro member
      rcases member.property with ⟨function, ⟨value, hvalue, rfl⟩, heq⟩
      exact ⟨value, hvalue, heq⟩
    choose value hvalue hfamily using hfamilyWitness
    have h := hequicontinuous.comp (fun member : family => (⟨value member, hvalue member⟩ : closedBall (0 : E) 1))
    have hfunctions :
        (fun member : family => (continuousLinear (value member) : S → ℝ)) =
          ((↑) : family → S → ℝ) := by
      funext member point
      rw [← hfamily member]
      rfl
    change Equicontinuous (fun member : family => (continuousLinear (value member) : S → ℝ)) at h
    rwa [hfunctions] at h
  have hcompact : IsCompact (closure family) := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : ℝ) bound) (isCompact_closedBall _ _) family
    (fun function point hfunction => by
      rcases hfunction with ⟨continuousFunction, ⟨value, hvalue, rfl⟩, rfl⟩
      have hnormValue : ‖value‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hvalue
      change dist (continuousLinear value point) 0 ≤ bound
      rw [dist_zero_right]
      simpa only [Real.norm_eq_abs] using
        (ContinuousMap.norm_coe_le_norm (continuousLinear value) point).trans
          ((hnorm value).trans (mul_le_of_le_one_right hbound hnormValue)))
    hequicontinuousFamily
  have himageCompact : IsCompact (equivalence.symm '' closure family) :=
    hcompact.image equivalence.symm.continuous
  have hsubset : continuousLinear '' closedBall (0 : E) 1 ⊆ equivalence.symm '' closure family := by
    rintro function ⟨value, hvalue, rfl⟩
    exact ⟨equivalence (continuousLinear value), subset_closure ⟨continuousLinear value,
      ⟨value, hvalue, rfl⟩, rfl⟩, equivalence.symm_apply_apply _⟩
  have hcompactOperator : IsCompactOperator continuousLinear :=
    (isCompactOperator_iff_image_closedBall_subset_compact continuousLinear.toLinearMap zero_lt_one).mpr
      ⟨equivalence.symm '' closure family, himageCompact, hsubset⟩
  exact ⟨continuousLinear, hcompactOperator, hrepresentative⟩

end

end JSPPenrose.SurfaceEnergy
