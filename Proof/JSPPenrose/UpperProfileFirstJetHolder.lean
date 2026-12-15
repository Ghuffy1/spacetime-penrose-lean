module

public import JSPPenrose.ProfileWithinFirstJet
public import JSPPenrose.WithinFirstJetHolder
public import JSPPenrose.UpperProfileFields

/-! C1 prescribed data with Holder first derivatives give the actual upper profile coefficients. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open FiniteJetCalculus VectorWeakChain NeumannReflection

theorem exists_upper_profile_first_jet_holder
    (normal : SpatialIndex) (center : SpatialPoint) (hcenter : center ∈ closedUpperHalfSpace normal)
    (outerRadius : ℝ) (houter : 0 < outerRadius)
    (scale : ℝ) (hscale : 0 < scale) (matrix tensor : TensorField)
    (density prescribed scalar : SpatialPoint → ℝ) (viscosity capillarity : ℝ)
    (hmatrix : ∀ point ∈ ball center outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) point)
    (htensor : ContDiffWithinAt ℝ ∞ tensor (closedUpperHalfSpace normal) center)
    (hdensity : ∀ point ∈ ball center outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ density (closedUpperHalfSpace normal) point)
    (hprescribed : ∀ point ∈ ball center outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 prescribed (closedUpperHalfSpace normal) point)
    (hscalar : ContDiffOn ℝ 1 scalar (ball center outerRadius))
    (hpositive : ∀ point ∈ ball center outerRadius ∩ closedUpperHalfSpace normal, (matrix point).PosDef)
    (prescribedConstant scalarConstant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hprescribedHolder : HolderOnWith prescribedConstant exponent
      (gradientWithin prescribed (closedUpperHalfSpace normal))
      (closedBall center outerRadius ∩ closedUpperHalfSpace normal))
    (hscalarHolder : HolderOnWith scalarConstant exponent (gradient scalar) (ball center outerRadius)) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ ∃ constant : ℝ≥0,
      HolderOnWith constant exponent
        (upperJointFluxPrincipal normal
          (upperProfileJointFlux scale hscale matrix density prescribed viscosity) scalar)
        (closedBall center radius ∩ closedUpperHalfSpace normal) ∧
      ∀ direction, HolderOnWith constant exponent
        (fun point => upperJointFluxSpatial normal
          (upperProfileJointFlux scale hscale matrix density prescribed viscosity) scalar direction point +
          upperProfileSource normal scale hscale matrix tensor density prescribed capillarity scalar point •
            spatialDirection direction)
        (closedBall center radius ∩ closedUpperHalfSpace normal) := by
  let half := closedUpperHalfSpace normal
  let small := outerRadius / 2
  have hsmall : 0 < small := half_pos houter
  have hsmallOuter : small < outerRadius := half_lt_self houter
  have hinside (point : SpatialPoint) (hp : point ∈ closedBall center small ∩ half) :
      point ∈ ball center outerRadius ∩ half := ⟨closedBall_subset_ball hsmallOuter hp.1, hp.2⟩
  have hcenterIn : center ∈ ball center outerRadius ∩ half := ⟨mem_ball_self houter, hcenter⟩
  have hpositiveNear (point : SpatialPoint) (hp : point ∈ ball center outerRadius ∩ half) :
      ∀ᶠ other in 𝓝[half] point, (matrix other).PosDef := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hp.1), self_mem_nhdsWithin]
      with other hball hhalf
    exact hpositive other ⟨hball, hhalf⟩
  have hscalarWithin (point : SpatialPoint) (hp : point ∈ ball center outerRadius ∩ half) :
      gradientWithin scalar half point = gradient scalar point :=
    (firstJetGradient_withinJetOf normal scalar point).symm.trans
      (firstJetGradient_withinJetOf_eq_gradient normal scalar hp.2
        ((hscalar.contDiffAt (isOpen_ball.mem_nhds hp.1)).differentiableAt one_ne_zero))
  have hscalarWithinHolder : HolderOnWith scalarConstant exponent (gradientWithin scalar half)
      (closedBall center small ∩ half) := by
    intro first hf second hs
    rw [hscalarWithin first (hinside first hf), hscalarWithin second (hinside second hs)]
    exact hscalarHolder first (hinside first hf).1 second (hinside second hs).1
  let formula := profileWithinCoefficientJetFormula normal scale hscale matrix tensor density viscosity capillarity
  have hformula := profileWithinCoefficientJetFormula_contDiffWithinAt normal scale hscale
    matrix tensor density viscosity capillarity
    (withinJetOf normal 1 prescribed center, withinJetOf normal 1 scalar center)
    hcenter (hmatrix center hcenterIn) htensor (hdensity center hcenterIn)
    (hpositiveNear center hcenterIn)
  obtain ⟨radius, hradius, hradii, constant, hholder⟩ :=
    exists_two_within_first_jets_composition_holder normal center hcenter small hsmall prescribed scalar
      (hprescribed center hcenterIn)
      ((hscalar.contDiffAt (isOpen_ball.mem_nhds hcenterIn.1)).contDiffWithinAt)
      prescribedConstant scalarConstant exponent hexponent hexponentOne
      (hprescribedHolder.mono (fun point hp => ⟨closedBall_subset_closedBall hsmallOuter.le hp.1, hp.2⟩))
      hscalarWithinHolder formula (hformula.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have hactual (point : SpatialPoint) (hp : point ∈ closedBall center radius ∩ half) :
      formula (withinJetOf normal 1 prescribed point, withinJetOf normal 1 scalar point) =
        (upperJointFluxPrincipal normal
          (upperProfileJointFlux scale hscale matrix density prescribed viscosity) scalar point,
          fun direction => upperJointFluxSpatial normal
            (upperProfileJointFlux scale hscale matrix density prescribed viscosity) scalar direction point +
            upperProfileSource normal scale hscale matrix tensor density prescribed capillarity scalar point •
              spatialDirection direction) := by
    have hpoint := hinside point ⟨closedBall_subset_closedBall hradii.le hp.1, hp.2⟩
    exact profileWithinCoefficientJetFormula_actual normal scale hscale matrix tensor density prescribed scalar
      viscosity capillarity hp.2 (hmatrix point hpoint) (hdensity point hpoint) (hprescribed point hpoint)
      ((hscalar.contDiffAt (isOpen_ball.mem_nhds hpoint.1)).differentiableAt one_ne_zero)
      (hpositiveNear point hpoint)
  refine ⟨radius, hradius, hradii.trans hsmallOuter, constant, ?_, fun direction => ?_⟩
  · rw [← Real.toNNReal_coe (r := constant)]
    apply CompactFlatHessian.holderOnWith_of_real_distance_bound (constant : ℝ) constant.coe_nonneg exponent
    intro first hf second hs
    have h := hholder.dist_le hf hs
    simp only [hactual first hf, hactual second hs, Prod.dist_eq] at h
    exact (le_max_left _ _).trans h
  · rw [← Real.toNNReal_coe (r := constant)]
    apply CompactFlatHessian.holderOnWith_of_real_distance_bound (constant : ℝ) constant.coe_nonneg exponent
    intro first hf second hs
    have h := hholder.dist_le hf hs
    simp only [hactual first hf, hactual second hs, Prod.dist_eq] at h
    exact (dist_le_pi_dist _ _ direction).trans ((le_max_right _ _).trans h)

end

end JSPPenrose.CoupledWarp
