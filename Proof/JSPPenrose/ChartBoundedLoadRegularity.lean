module

public import JSPPenrose.NonlinearLocalC1
public import JSPPenrose.CoupledSpatialCoefficient
public import JSPPenrose.HilbertSchaefer

/-! Interior regularity for the first metric flux with a bounded measurable right hand side.
Only the coefficients on the chart ball enter the weak equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans JSPPenrose.HilbertFixedPoint

theorem coordinate_profile_C1_of_bounded_load
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (base : TensorField) (density prescribed : SpatialPoint → ℝ)
    (hbase : ∀ point ∈ closedBall center radius, ContDiffAt ℝ ∞ base point)
    (hpositive : ∀ point ∈ closedBall center radius, (base point).PosDef)
    (hdensity : ContDiffOn ℝ 1 density (closedBall center radius))
    (hdensityPos : ∀ point ∈ closedBall center radius, 0 < density point)
    (hprescribed : ContDiffOn ℝ 1 prescribed (closedBall center radius))
    (scale viscosity : ℝ) (hscale : 0 < scale) (hviscosity : 0 < viscosity)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius)) (bound : ℝ) (hbound : 0 ≤ bound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball center radius), |forcing point| ≤ bound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ
        (metricViscousProfileFlux scale hscale (fun point => positiveMatrixFrame ((base point)⁻¹))
          density prescribed viscosity point (vectorOfClasses (fun index => graph index.succ) point))
        (gradient test point)) = ∫ point in ball center radius, forcing point * test point) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball center (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 8))] graph 0) ∧
      (∀ direction, (partialD direction representative)
        =ᵐ[volume.restrict (ball center (radius / 8))] graph direction.succ) ∧
      ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 8), ∀ y ∈ ball center (radius / 8),
          |partialD direction representative y - partialD direction representative x| ≤
            constant * dist y x ^ exponent := by
  let K := closedBall center radius
  let matrix := fun point => (base point)⁻¹
  let frame := fun point => positiveMatrixFrame (matrix point)
  let flux := metricViscousProfileFlux scale hscale frame density prescribed viscosity
  have hcompact : IsCompact K := isCompact_closedBall _ _
  have hnonempty : K.Nonempty := ⟨center, mem_closedBall_self hradius.le⟩
  have hinverse : ContDiffOn ℝ 1 matrix K := fun point hp =>
    ((contDiffAt_tensor_inverse (hbase point hp) (hpositive point hp).det_pos.ne').of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffWithinAt
  have hframe : ContinuousOn frame K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact positiveMatrixFrame_continuous _ hinverse.continuousOn.domRestrict
      (fun point => (hpositive point point.property).inv.posSemidef)
  obtain ⟨minPoint, hminPoint, hmin⟩ := hcompact.exists_isMinOn hnonempty hdensity.continuousOn
  obtain ⟨lower, hlower, hquad⟩ := coordinatePrincipal_uniformlyElliptic_on_compact
    base K hcompact hnonempty hbase hpositive
  have hcoercive (point : SpatialPoint) (hp : point ∈ K) (v : SpatialPoint) :
      lower * ‖v‖ ^ 2 ≤ inner ℝ v (Elliptic.matrixCLM (matrix point) v) := by
    rw [real_inner_comm]
    exact hquad.coercive point hp v
  obtain ⟨a, ha⟩ := hcompact.exists_bound_of_continuousOn hframe
  obtain ⟨d, hd⟩ := hcompact.exists_bound_of_continuousOn hdensity.continuousOn
  let ellipticity := density minPoint * viscosity * lower
  let lip := max d 0 * (Real.exp 1 + |viscosity|) * max a 0 ^ 2
  have he : 0 < ellipticity := mul_pos (mul_pos (hdensityPos _ hminPoint) hviscosity) hlower
  have hlip : 0 ≤ lip := by dsimp [lip]; positivity
  obtain ⟨spatial, hspatial, hvariation⟩ := exists_metric_viscous_spatial_bound matrix density
    prescribed K hcompact (convex_closedBall _ _) hinverse hdensity hprescribed
    (fun point hp => (hpositive point hp).inv) lower hlower hcoercive scale viscosity hscale hviscosity.le
  have hmon (x : SpatialPoint) (hx : x ∈ K) (u v : SpatialPoint) :
      ellipticity * ‖u-v‖ ^ 2 ≤ inner ℝ (flux x u - flux x v) (u-v) := by
    apply metricViscousProfileFlux_strongly_monotone scale hscale frame density prescribed
      viscosity (density minPoint) lower hviscosity.le (hdensityPos _ hminPoint).le x (hmin hx)
    intro w
    change lower * ‖w‖ ^ 2 ≤ ‖positiveMatrixFrame (matrix x) w‖ ^ 2
    rw [positiveMatrixFrame_norm_sq _ (hpositive x hx).inv.posSemidef]
    exact hcoercive x hx w
  have hvec (x : SpatialPoint) (hx : x ∈ K) (u v : SpatialPoint) :
      ‖flux x u - flux x v‖ ≤ lip * ‖u - v‖ := by
    have hxDensity : |density x| ≤ max d 0 := by
      simpa only [Real.norm_eq_abs] using ((hd x hx).trans (le_max_left d 0))
    exact metricViscousProfileFlux_lipschitz_bound scale hscale frame density prescribed viscosity
      (max a 0) (max d 0) (le_max_right _ _) (le_max_right _ _) x
      ((ha x hx).trans (le_max_left _ _)) hxDensity u v
  let project (point : SpatialPoint) := center + radialRetraction radius (point - center)
  have hproj : Continuous project :=
    continuous_const.add ((radialRetraction_continuous radius hradius).comp (continuous_id.sub continuous_const))
  have hmem (x : SpatialPoint) : project x ∈ K := by
    simpa only [project, K, mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using
      radialRetraction_mem_closedBall radius hradius (x - center)
  have hfix (x : SpatialPoint) (hx : x ∈ K) : project x = x := by
    have hn : ‖x - center‖ ≤ radius := by simpa only [K, mem_closedBall, dist_eq_norm] using hx
    dsimp only [project]
    rw [radialRetraction_eq_self radius hradius hn]
    abel
  let extended := fun x : SpatialPoint => flux (project x)
  have hcontinuous : Continuous (Function.uncurry extended) :=
    metricViscousProfileFlux_continuous scale hscale (frame ∘ project)
      (hframe.comp_continuous hproj hmem) (density ∘ project) (prescribed ∘ project)
      (hdensity.continuousOn.comp_continuous hproj hmem)
      (hprescribed.continuousOn.comp_continuous hproj hmem) viscosity
  have heq (x : SpatialPoint) (hx : x ∈ K) : extended x = flux x := by
    change flux (project x) = flux x
    rw [hfix x hx]
  apply exists_C1_representative_of_local_nonlinear_weak_equation center radius hradius extended
    hcontinuous.measurable _ ellipticity lip spatial he hlip hspatial _ _ _ graph hgraph forcing bound hbound hforcing
  · intro test htest
    refine Eq.trans (integral_congr_ae ?_) (hequation test htest)
    filter_upwards [ae_restrict_mem (isOpen_ball (x := center) (ε := radius)).measurableSet] with x hx
    rw [heq x (ball_subset_closedBall hx)]
  · intro x hx
    rw [heq x hx]
    exact metricViscousProfileFlux_zero scale hscale frame density prescribed viscosity x
  · intro x hx u v
    rw [heq x hx]
    exact hmon x hx u v
  · intro x hx u v
    rw [heq x hx]
    exact hvec x hx u v
  · intro x hx y hy v
    rw [heq x hx, heq y hy]
    exact hvariation viscosity hviscosity.le le_rfl x hx y hy v

end

end JSPPenrose.CoupledWarp
