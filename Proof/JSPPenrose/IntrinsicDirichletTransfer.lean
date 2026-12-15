module
public import JSPPenrose.OneSidedDirichletGradient
public import JSPPenrose.ManifoldHalfRegularity
public import ManifoldInteriorGradient
public import JSPPenrose.IntrinsicWithinGradient
import all ManifoldInteriorGradient

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian
open FlatDirichlet CoupledWarp Bundle
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem mem_closure_positive_patch {U : Set SpatialPoint} (hU : IsOpen U) {x : SpatialPoint}
    (hx : x∈U) (hp : 0≤x 0) : x∈closure (U∩spatialPositiveSide 0) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t,ht,hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let s := min ε t / 2
  have hs : 0<s := half_pos (lt_min hε ht)
  have hslt : s<t := (half_lt_self (lt_min hε ht)).trans_le (min_le_right _ _)
  have hsε : s<ε := (half_lt_self (lt_min hε ht)).trans_le (min_le_left _ _)
  let y := x + s • spatialDirection (0:SpatialIndex)
  have hd : dist y x=s := by simp [y,dist_eq_norm,norm_smul,Real.norm_eq_abs,hs.le,spatialDirection]
  have hyp : y∈spatialPositiveSide 0 := by
    change 0 < (x+s • spatialDirection (0:SpatialIndex)) 0
    simpa [spatialDirection] using add_pos_of_nonneg_of_pos hp hs
  exact ⟨y,⟨hB (mem_ball.mpr (hd ▸ hslt)),hyp⟩,by rwa [dist_comm,hd]⟩

theorem upper_le_of_positive {U : Set SpatialPoint} (hU : IsOpen U) {g f : SpatialPoint → ℝ}
    (hg : ContinuousOn g (U∩FlatSeeley.upper)) (hf : ContinuousOn f (U∩FlatSeeley.upper))
    (h : ∀ x∈U∩spatialPositiveSide 0, g x≤f x) {x : SpatialPoint} (hx : x∈U) (hp : 0≤x 0) : g x≤f x :=
  ContinuousWithinAt.closure_le (mem_closure_positive_patch hU hx hp)
    ((hg x ⟨hx,hp⟩).mono (fun (y : SpatialPoint) hy => ⟨hy.1,(show 0<y 0 from hy.2).le⟩))
    ((hf x ⟨hx,hp⟩).mono (fun (y : SpatialPoint) hy => ⟨hy.1,(show 0<y 0 from hy.2).le⟩)) h

/-- The geometric, value and height budgets on the face follow by limits of
their actual positive-side values for ambient C² representatives. -/
theorem representative_upper_profile_budgets
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (D : Set M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0<scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (F Z : M → ℝ) (a s : ℝ)
    (pair : InteriorTracePair D data scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty F Z a s)
    (U : Set SpatialPoint) (g w : SpatialPoint → ℝ) (hU : IsOpen U) (ht : U⊆c.chart.target)
    (hd : ∀ y∈U∩spatialPositiveSide 0, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M)
    (hg : ContDiffOn ℝ 2 g U) (hw : ContDiffOn ℝ 2 w U)
    (eg : EqOn g (F ∘ c.chart.symm) (U∩spatialPositiveSide 0))
    (ew : EqOn w (Z ∘ c.chart.symm) (U∩spatialPositiveSide 0)) :
    ∀ y∈U, 0≤y 0 → floor≤c.profileHeightInChart data scale hs w g y ∧
      w y≤ceiling ∧ |τ*g y|≤cap := by
  let O := U∩spatialPositiveSide 0
  have ho : IsOpen O := hU.inter (isOpen_lt continuous_const FlatSeeley.coord.continuous)
  have height (y) (hy : y∈O) : floor≤c.profileHeightInChart data scale hs w g y := by
    have ef : g =ᶠ[𝓝 y] F ∘ c.chart.symm := by filter_upwards [ho.mem_nhds hy] with t h using eg h
    have hpoint := (hd y hy)
    have ht' := (c.profileHeightInChart_eq_intrinsic_height data scale hs Z F (ht hy.1)
      ((pair.first_regular _ hpoint).mdifferentiableAt (by norm_num))).symm ▸ pair.height _ hpoint
    simpa only [profileHeightInChart, profileSlopeSquareInChart, _root_.gradient,ef.fderiv_eq,ew hy] using ht'
  have htc := (c.profileHeightInChart_contDiffOn data scale hs hU ht (hw.of_le (by norm_num)) hg).continuousOn
  intro y hy hyp
  refine ⟨upper_le_of_positive hU continuousOn_const (htc.mono inter_subset_left) height hy hyp,?_,?_⟩
  · apply upper_le_of_positive hU (hw.continuousOn.mono inter_subset_left) continuousOn_const _ hy hyp
    intro x hx
    simpa only [ew hx,Function.comp_apply] using pair.value _ (hd x hx)
  · apply upper_le_of_positive hU ((continuousOn_const.mul hg.continuousOn).abs.mono inter_subset_left) continuousOn_const _ hy hyp
    intro x hx
    change |τ*g x|≤cap
    simpa only [eg hx,Function.comp_apply] using pair.capillarity _ (hd x hx)

/-- Extend the ordinary-coordinate gradient bound to the intrinsic within-gradient
at every point of the closed half-patch, without any regularity of the exterior. -/
theorem intrinsic_within_gradient_on_upper_patch
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (D : Set M) (Z : M → ℝ)
    (U : Set SpatialPoint) (hU : IsOpen U) (ht : U⊆c.chart.target)
    (hmem : ∀ y∈U, 0≤y 0 → c.chart.symm y∈D)
    (hpos : ∀ y∈U, 0<y 0 → c.chart.symm y∈interior D)
    (hunique : UniqueMDiffOn (𝓡∂ 3) D) (hz : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 Z D)
    (w : SpatialPoint → ℝ) (agree : EqOn w (Z ∘ c.chart.symm) (U∩spatialPositiveSide 0))
    (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hpr : ∀ y∈U, ‖coordinatePrincipal (c.metricInCoordinates data) y‖≤B)
    (hgrad : ∀ y∈U∩spatialPositiveSide 0, ‖_root_.gradient w y‖≤C) :
    ∀ y∈U, 0≤y 0 → data.tangentNorm (c.chart.symm y) (data.gradientWithin D Z (c.chart.symm y)) ≤ Real.sqrt B*C := by
  let O := U∩spatialPositiveSide 0
  have ho : IsOpen O := hU.inter (isOpen_lt continuous_const FlatSeeley.coord.continuous)
  let n := fun p => data.tangentNorm p (data.gradientWithin D Z p)
  have hn : ContinuousOn n D := by
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
      ⟨data.metric.inner,data.metric.contMDiff,fun _ _ _ => rfl⟩
    have hgrad := data.gradientWithin_contMDiffOn_zero hunique (hz.of_le (m:=1) (by norm_num))
    intro y hy
    exact ((hgrad y hy).inner_bundle (hgrad y hy)).continuousWithinAt.sqrt
  have hcont : ContinuousOn (n ∘ c.chart.symm) (U∩FlatSeeley.upper) :=
    hn.comp (c.chart.continuousOn_symm.mono (inter_subset_left.trans ht)) (fun y hy => hmem y hy.1 hy.2)
  apply fun y hy hp => upper_le_of_positive hU hcont continuousOn_const ?_ hy hp
  intro x hx
  have hD := hpos x hx.1 hx.2
  have ef : w =ᶠ[𝓝 x] Z ∘ c.chart.symm := by filter_upwards [ho.mem_nhds hx] with t h using agree h
  have hi := intrinsic_gradient_from_chart c data Z (ht hx.1)
    ((contMDiffAt_of_truncation_regularity hz hD).mdifferentiableAt (by norm_num)) hB hC (hpr x hx.1) (by
      simpa only [_root_.gradient,ef.fderiv_eq] using hgrad x hx)
  simpa only [Function.comp_apply,n,data.gradientWithin_eq_gradient_of_mem_interior D Z hD] using hi

end JSPPenrose.FixedAxisFreezing
