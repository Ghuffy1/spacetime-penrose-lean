import PhysicalPowerFlux

/-! The signed exponential-work identity in any fixed interior ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter Set Metric MeasureTheory Manifold SmoothCoordinateChart CoupledWarp ManifoldMixedGraph
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

set_option maxHeartbeats 500000 in
/-- The original weak solution gives a zero integral of the physical power
work in a fixed chart. The chart Jacobian is present, and the entire signed
integrand is absolutely integrable. -/
theorem physical_power_balance_on_ball {D : Set M} (data : SmoothInitialData M) (p : OriginalProfileInput M)
    (sol : RegularVariationalCut data p D) (c : SmoothCoordinateChart M) (hint : c.chart.source ⊆ (𝓡∂ 3).interior M)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U⊆c.chart.target) (hD : MapsTo c.chart.symm U (interior D))
    (center : SpatialPoint) (r : ℝ) (hc : closedBall center r⊆U)
    (hρ : Continuous p.sourceWeight) (h₀ : Continuous p.penaltyZero) (h₁ : Continuous p.penaltyOne)
    (hp : Continuous p.penalty) (k : ℝ) (η : SpatialPoint → ℝ)
    (hη : ContDiff ℝ 1 η) (hk : HasCompactSupport η) (hs : tsupport η⊆ball center r) :
    let work := fun y => c.volumeDensity data y * physicalPowerWork data p k (η ∘ c.chart) (c.chart.symm y)
    IntegrableOn work (ball center r) ∧ (∫ y in ball center r, work y)=0 := by
  intro work
  let n := p.scale
  let F := p.function
  let Z := p.prescribed
  let f := F ∘ c.chart.symm
  let z := Z ∘ c.chart.symm
  let hand := η ∘ c.chart
  let H := IntrinsicFixedProfileSecondMap.height data Z F n p.hscale
  let t := c.profileHeightInChart data n p.hscale z f
  let J := fun y => originalSecondCoefficient c data n p.hscale f z y (_root_.gradient z y)+
    originalSecondDrift c data n p.homotopy p.hscale f z (c.tensorInCoordinates data) y
  let S := canonicalCoordinateBulk c data n p.homotopy p.delta p.capillarity p.epsilon p.penaltySize
    p.hscale f z (c.tensorInCoordinates data) (p.sourceWeight ∘ c.chart.symm) (p.penaltyZero ∘ c.chart.symm)
    (p.penaltyOne ∘ c.chart.symm) p.penalty
  let weight := fun y => Real.exp (2*k*z y)/(Real.exp (2*t y)*profileLapse n (t y))
  let left := fun y => weight y * (2*η y*fderiv ℝ η y (J y)+(η y)^2*
    (2*k*fderiv ℝ z y (J y)-(profileSlope n (t y)+2)*fderiv ℝ t y (J y)))
  let right := fun y => S y*profilePowerTest n k (η y) (z y) (t y)
  have hf (y) (hy : y∈U) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y) :=
    (sol.first_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy))
  have hz (y) (hy : y∈U) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm y) :=
    (sol.second_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy))
  have fC : ContDiffOn ℝ 2 f U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (hu hy) (hf y hy)).contDiffWithinAt
  have zC : ContDiffOn ℝ 1 z U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_one Z (hu hy) (hz y hy)).contDiffWithinAt
  have tC := c.profileHeightInChart_contDiffOn data n p.hscale ho hu zC fC
  have cmp (y) (hy : y∈U) : t y=H (c.chart.symm y) := physical_height_value_in_chart c data F Z n p.hscale y
    (hu hy) ((hf y hy).mdifferentiableAt (by norm_num))
  have pull (y) (hy : y∈U) : hand (c.chart.symm y)=η y := congrArg η (c.chart.right_inv (hu hy))
  have identity (y) (hy : y∈U) : work y=left y+right y := by
    let q := c.chart.symm y
    let flux := fun V => physicalFluxPair data F Z n p.homotopy p.hscale V q
    let weight₀ := c.volumeDensity data y
    have dF := (hf y hy).mdifferentiableAt (by norm_num)
    have dZ := (hz y hy).mdifferentiableAt (by norm_num)
    have frm (V : M → ℝ) (v : SpatialPoint → ℝ) (hm : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) V q)
        (near : V ∘ c.chart.symm=ᶠ[𝓝 y] v) : fderiv ℝ v y (J y)=weight₀*flux V := by
      rw [←near.fderiv_eq]
      exact physical_flux_in_chart c data F Z V n p.homotopy p.hscale y (hu hy) dF dZ hm
    have hηm : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) hand q := (hη.differentiable one_ne_zero _).mdifferentiableAt.comp q
      ((c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds (c.chart.map_target (hu hy)))).mdifferentiableAt (by simp))
    have dη := frm hand η hηm (by filter_upwards [ho.mem_nhds hy] with v hv using pull v hv)
    have dz := frm Z z dZ Filter.EventuallyEq.rfl
    have dt := frm H t ((IntrinsicFixedProfileSecondMap.height_contMDiffAt_one data Z F n p.hscale
      (hz y hy) (hf y hy)).mdifferentiableAt one_ne_zero) (by filter_upwards [ho.mem_nhds hy] with v hv using (cmp v hv).symm)
    have sc := original_chart_scalar_bulk c data F Z n p.homotopy p.delta p.capillarity p.epsilon p.penaltySize
      p.hscale p.sourceWeight p.penaltyZero p.penaltyOne p.penalty y (hu hy) (hf y hy) (hz y hy)
    let field := IntrinsicFixedProfileSecondMap.scalarLoad data Z F n p.hscale p.homotopy p.delta p.capillarity
      p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
    change S y=weight₀*field q at sc
    change weight₀*(Real.exp (2*k*z y)/(Real.exp (2*H q)*profileLapse n (H q))*
      (2*hand q*flux hand+(hand q)^2*(2*k*flux Z-(profileSlope n (H q)+2)*flux H))+
      profilePowerTest n k (hand q) (z y) (H q)*field q)=_
    have he : hand q=η y := pull y hy
    have ht : H q=t y := (cmp y hy).symm
    simp only [left,right,weight,he,ht,dη,dz,dt,sc]
    ring
  have hj : ContinuousOn J U := by
    have pair := original_second_coefficients_continuous c data n p.homotopy p.hscale ho hu f z fC zC
    have gz : ContinuousOn (_root_.gradient z) U := fun y hy =>
      ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp
        (((zC.contDiffAt (ho.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt)).continuousWithinAt
    exact (pair.1.clm_apply gz).add pair.2
  have hS : ContinuousOn S U := by
    have hK : ContinuousOn (c.tensorInCoordinates data) U := continuousOn_pi.mpr fun i =>
      continuousOn_pi.mpr fun l => fun y hy => (chart_prepared_tensor_regular c data y (hu hy) i l).continuousAt.continuousWithinAt
    have cs (g : M → ℝ) (h : Continuous g) : ContinuousOn (g ∘ c.chart.symm) U := h.comp_continuousOn (c.chart.continuousOn_symm.mono hu)
    exact canonical_coordinate_bulk_continuousOn c data n p.homotopy p.delta p.capillarity p.epsilon p.penaltySize p.hscale
      ho hu f z _ fC zC hK _ _ _ p.penalty (cs _ hρ) (cs _ h₀) (cs _ h₁) hp
  have tc : ContinuousOn t U := tC.continuousOn
  have ec : ContinuousOn (fun y => Real.exp (2*k*z y)) U := Real.continuous_exp.comp_continuousOn (continuousOn_const.mul zC.continuousOn)
  have denom : ContinuousOn (fun y => Real.exp (2*t y)*profileLapse n (t y)) U :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul tc)).mul ((profileLapse_contDiff n).continuous.comp_continuousOn tc)
  have pos (y : SpatialPoint) : Real.exp (2*t y)*profileLapse n (t y)≠0 := (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)).ne'
  have d (v : SpatialPoint → ℝ) (h : ContDiffOn ℝ 1 v U) : ContinuousOn (fun y => fderiv ℝ v y (J y)) U :=
    (fun y hy => (((h.contDiffAt (ho.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt.clm_apply
      (hj.continuousAt (ho.mem_nhds hy))).continuousWithinAt)
  have slope : ContinuousOn (fun y => profileSlope n (t y)) U := (profileSlope_contDiff n).continuous.comp_continuousOn tc
  have leftC : ContinuousOn left U := (ec.div denom (fun y _ => pos y)).mul
    (((continuousOn_const.mul hη.continuous.continuousOn).mul (d η hη.contDiffOn)).add
      ((hη.continuous.continuousOn.pow 2).mul ((continuousOn_const.mul (d z zC)).sub
        ((slope.add continuousOn_const).mul (d t tC)))))
  have rightC : ContinuousOn right U := hS.mul (((hη.continuous.continuousOn.pow 2).mul ec).div denom (fun y _ => pos y))
  have int (v : SpatialPoint → ℝ) (reg : ContinuousOn v U) : IntegrableOn v (ball center r) :=
    ((reg.mono hc).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have il := int left leftC
  have ir := int right rightC
  have aeq : work=ᵐ[volume.restrict (ball center r)] fun y => left y+right y :=
    (ae_restrict_mem measurableSet_ball).mono fun y hy => identity y (hc (ball_subset_closedBall hy))
  have balance := variational_height_power_identity data p sol c hint ho hu hD center r hc hρ h₀ h₁ hp k η hη hk hs
  change (∫ y in ball center r, left y)=∫ y in ball center r, -S y*profilePowerTest n k (η y) (z y) (t y) at balance
  simp only [neg_mul,integral_neg] at balance
  exact ⟨(il.add ir).congr aeq.symm,by rw [integral_congr_ae aeq,integral_add il ir,balance]; exact neg_add_cancel _⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.physical_power_balance_on_ball
