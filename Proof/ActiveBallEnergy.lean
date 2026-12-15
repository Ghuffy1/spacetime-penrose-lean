import PhysicalPowerCoercivity

/-! The Caccioppoli inequality on a fixed coordinate ball of the actual solution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter MeasureTheory Metric Manifold SmoothCoordinateChart CoupledWarp ManifoldMixedGraph ClosedFloorEstimates
open scoped ContDiff Manifold Topology RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem active_path_original_data (data : SmoothInitialData M) {s : ℝ} (hs : s≤1) : ProfileHomotopy.dataAt data s=data := by
  have h : (ProfileHomotopy.dataAt data s).secondFundamentalForm=data.secondFundamentalForm := by
    funext q
    rw [ProfileHomotopy.dataAt_tensor,ProfileHomotopy.tensorFactor_eq_one_of_le_one hs,one_smul]
  have equal (a b : SmoothInitialData M) (g : a.metric=b.metric) (k : a.secondFundamentalForm=b.secondFundamentalForm) : a=b := by
    cases a
    cases b
    cases g
    cases k
    rfl
  exact equal _ _ rfl h

omit [T2Space M] in
private theorem gradient_in_near_chart (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : M → ℝ)
    (y : SpatialPoint) (hy : y∈c.chart.target) (hV : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) V (c.chart.symm y))
    (near : ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤1/2) :
    let v := ‖fderiv ℝ (V ∘ c.chart.symm) y‖^2
    let N := (data.tangentNorm (c.chart.symm y) (data.gradient V (c.chart.symm y)))^2
    v/2≤N ∧ N≤2*v := by
  intro v N
  let A := Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹
  let d := _root_.gradient (V ∘ c.chart.symm) y
  have e : N=inner ℝ d (A d) := (c.profileSlopeSquareInChart_eq_tangentNorm_sq data V hy hV).symm
  have dn : ‖d‖=‖fderiv ℝ (V ∘ c.chart.symm) y‖ := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
  have gap : |N-v|≤(1/2)*v := by
    rw [e,show v=‖d‖^2 from congrArg (·^2) dn.symm,show inner ℝ d (A d)-‖d‖^2=inner ℝ d ((A-1) d) by simp [inner_sub_right]]
    calc _ ≤ ‖d‖*‖(A-1) d‖ := abs_real_inner_le_norm _ _
         _ ≤ ‖d‖*(‖A-1‖*‖d‖) := mul_le_mul_of_nonneg_left ((A-1).le_opNorm _) (norm_nonneg _)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right near (sq_nonneg ‖d‖)]
  have bounds := abs_le.mp gap
  constructor <;> linarith only [bounds.1,bounds.2,show 0≤v from sq_nonneg _]

def ballPowerEnergy (k : ℝ) (z X η : SpatialPoint → ℝ) (y : SpatialPoint) : ℝ :=
  Real.exp (2*k*z y)*X y*(η y)^2*(X y+k*((X y)^2)⁻¹*‖fderiv ℝ z y‖^2)

def ballPowerError (k : ℝ) (z X η : SpatialPoint → ℝ) (y : SpatialPoint) : ℝ :=
  Real.exp (2*k*z y)*X y*(‖fderiv ℝ η y‖^2+k*(η y)^2)

private theorem transfer_energy {a C u X E k z η nz nη l J W G : ℝ}
    (ha : 0<a) (hC : 0<C) (hx : 0<X) (he : 0≤E) (hk : 0≤k) (hz : 0≤z) (hη : 0≤η)
    (lo : z/2≤nz) (hi : nη≤2*η) (hl : 1/2≤l) (hu : l≤2)
    (signed : a*(E*u^2*(X+k*(X^2)⁻¹*nz))≤W+C*(E*(nη+k*u^2)))
    (ener : J=E*u^2*(X+k*(X^2)⁻¹*z)) (err : G=E*(η+k*u^2)) :
    (a/4)*J≤l*W+(4*C)*G := by
  have coef : 0≤k*(X^2)⁻¹ := by positivity
  have common : 0≤E*u^2 := mul_nonneg he (sq_nonneg u)
  have hlow : X+k*(X^2)⁻¹*z ≤ 2*(X+k*(X^2)⁻¹*nz) := by linarith only [mul_le_mul_of_nonneg_left lo coef,hx.le]
  have phys : 0≤a*(E*u^2*(X+k*(X^2)⁻¹*nz)) :=
    mul_nonneg ha.le (mul_nonneg common (add_nonneg hx.le (mul_nonneg coef ((by positivity : 0≤z/2).trans lo))))
  have lpos : 0≤l := by linarith
  have herr : nη+k*u^2≤2*(η+k*u^2) := by linarith only [hi,mul_nonneg hk (sq_nonneg u)]
  have last := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr he) (mul_nonneg lpos hC.le)
  have excess : 0≤C*(E*(η+k*u^2)) := mul_nonneg hC.le (mul_nonneg he (add_nonneg hη (mul_nonneg hk (sq_nonneg u))))
  rw [ener,err]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow common) ha.le,
    mul_le_mul_of_nonneg_right hl phys,mul_le_mul_of_nonneg_left signed lpos,last,mul_le_mul_of_nonneg_right hu excess]

set_option maxHeartbeats 650000 in
/-- One constant controls the active-path power energy on every normalized
interior ball. It precedes the solution, test, exponent and ball. The
normalization bounds concern only the fixed initial metric. -/
theorem active_ball_power_energy (data : SmoothInitialData M) (core : Set M) (hsup : IsCompact core)
    (support : ∀ q∉core, data.secondFundamentalForm q=0)
    (n δ τ ε size : ℝ) (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ) (hzs : 0≤size)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (hpr : ∀ v, penalty v≤1) :
    ∃ B>(0:ℝ), ∀ (s k : ℝ), s∈Icc (0:ℝ) 1 → 1≤k → 5*(n+2)^2≤k*δ →
      ∀ (D : Set M) (F Z ρ P₀ P₁ : M → ℝ), Continuous ρ → Continuous P₀ → Continuous P₁ →
      (∀ q∈D, 0≤ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1) →
      let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      ∀ (c : SmoothCoordinateChart M) (U : Set SpatialPoint), c.chart.source⊆(𝓡∂ 3).interior M → IsOpen U →
      U⊆c.chart.target → MapsTo c.chart.symm U (interior D) → ∀ (x : SpatialPoint) (r : ℝ), closedBall x r⊆U →
      (∀ y∈ball x r, c.volumeDensity data y∈Icc (1/2:ℝ) 2 ∧ ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤1/2) →
      ∀ η : SpatialPoint → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → tsupport η⊆ball x r →
      let z := Z ∘ c.chart.symm
      let t := c.profileHeightInChart data n hn z (F ∘ c.chart.symm)
      let X := fun y => Real.exp (4*(z y-t y))
      let L := ballPowerEnergy k z X η
      let R := ballPowerError k z X η
      IntegrableOn L (ball x r) ∧ IntegrableOn R (ball x r) ∧ (∫ y in ball x r, L y) ≤ B*(∫ y in ball x r, R y) := by
  obtain ⟨a,ha,C,hC,point⟩ := physical_pointwise_power_energy data core hsup support n δ τ ε size hn hδ hτ hzs penalty hpr
  refine ⟨16*C/a,by positivity,?_⟩
  intro s k path hk large D F Z ρ P₀ P₁ hρ h₀ h₁ weights p sol c U hint ho hu hD x r hc normed η hη hcη hsη z t X L R
  rw [active_path_original_data data path.2] at sol
  let hand := η ∘ c.chart
  let work := fun y => c.volumeDensity data y*physicalPowerWork data p k hand (c.chart.symm y)
  obtain ⟨wi,wz⟩ := physical_power_balance_on_ball data p sol c hint ho hu hD x r hc hρ h₀ h₁ hp k η hη hcη hsη
  change IntegrableOn work (ball x r) at wi
  change (∫ y in ball x r, work y)=0 at wz
  have f (y) (hy : y∈U) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y) :=
    (sol.first_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy))
  have zc (y) (hy : y∈U) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm y) :=
    (sol.second_regular _ (interior_subset (hD hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hD hy))
  have fC : ContDiffOn ℝ 2 (F ∘ c.chart.symm) U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (hu hy) (f y hy)).contDiffWithinAt
  have zC : ContDiffOn ℝ 1 z U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_one Z (hu hy) (zc y hy)).contDiffWithinAt
  have tc : ContinuousOn t U := (c.profileHeightInChart_contDiffOn data n hn ho hu zC fC).continuousOn
  have xc : ContinuousOn X U := Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (zC.continuousOn.sub tc))
  have ec := (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul zC.continuousOn) :
    ContinuousOn (fun y => Real.exp (2*k*z y)) U).mul xc
  have dc : ContinuousOn (fun y => ‖fderiv ℝ z y‖) U := fun y hy =>
    ((zC.contDiffAt (ho.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt.norm.continuousWithinAt
  have pos (y) : 0<X y := Real.exp_pos _
  have lc : ContinuousOn L U := (ec.mul (hη.continuous.continuousOn.pow 2)).mul (xc.add
    ((continuousOn_const.mul ((xc.pow 2).inv₀ (fun y _ => pow_ne_zero 2 (pos y).ne'))).mul (dc.pow 2)))
  have rc : ContinuousOn R U := ec.mul (((hη.continuous_fderiv (by simp)).norm.continuousOn.pow 2).add
    (continuousOn_const.mul (hη.continuous.continuousOn.pow 2)))
  have il : IntegrableOn L (ball x r) := ((lc.mono hc).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have ir : IntegrableOn R (ball x r) := ((rc.mono hc).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have compare (y) (hy : y∈ball x r) : (a/4)*L y≤work y+(4*C)*R y := by
    let q := c.chart.symm y
    have u := hc (ball_subset_closedBall hy)
    have df := (f y u).mdifferentiableAt (by norm_num)
    have dz := (zc y u).mdifferentiableAt (by norm_num)
    have dh : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) hand q := (hη.differentiable one_ne_zero _).mdifferentiableAt.comp q
      ((c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds (c.chart.map_target (hu u)))).mdifferentiableAt (by simp))
    have pull (w) (hw : w∈U) : hand (c.chart.symm w)=η w := congrArg η (c.chart.right_inv (hu hw))
    have germ : hand ∘ c.chart.symm=ᶠ[𝓝 y] η := by filter_upwards [ho.mem_nhds u] with w hw using pull w hw
    obtain ⟨jac,near⟩ := normed y hy
    have zlow := (gradient_in_near_chart c data Z y (hu u) dz near).1
    have etaHigh := (gradient_in_near_chart c data hand y (hu u) dh near).2
    rw [germ.fderiv_eq] at etaHigh
    obtain ⟨ρp,p0,p1⟩ := weights q (interior_subset (hD u))
    have signed := point s k ⟨path.1,path.2.trans (by norm_num)⟩ hk large F Z ρ P₀ P₁ hand q
      (hint (c.chart.map_target (hu u))) (f y u) (zc y u) dh ρp p0 p1
    let den := IntrinsicFixedProfileSecondMap.denominator data Z F n hn q
    have height := physical_height_value_in_chart c data F Z n hn y (hu u) df
    have root : Real.sqrt den=X y := by
      have e := profileRootDenominator_eq_exp (IntrinsicFixedProfileSecondMap.slopeNormSq_nonneg data F q)
        (IntrinsicFixedProfileSecondMap.height_equation data Z F n hn q)
      change Real.sqrt den=Real.exp (4*(z y-IntrinsicFixedProfileSecondMap.height data Z F n hn q)) at e
      change t y=IntrinsicFixedProfileSecondMap.height data Z F n hn q at height
      exact e.trans (congrArg (fun v => Real.exp (4*(z y-v))) height.symm)
    have square : (X y)^2=den := root ▸ Real.sq_sqrt (IntrinsicFixedProfileSecondMap.denominator_pos data Z F n hn q).le
    let E := Real.exp (2*k*z y)*X y
    change a*(Real.exp (2*k*z y)*Real.sqrt den*(hand q)^2*(Real.sqrt den+
      k*den⁻¹*(data.tangentNorm q (data.gradient Z q))^2))≤physicalPowerWork data p k hand q+
      C*(Real.exp (2*k*z y)*Real.sqrt den*((data.tangentNorm q (data.gradient hand q))^2+k*(hand q)^2)) at signed
    rw [root,←square,show hand q=η y from pull y u] at signed
    exact transfer_energy ha hC (pos y) (mul_nonneg (Real.exp_pos _).le (pos y).le) (zero_le_one.trans hk)
      (sq_nonneg _) (sq_nonneg _) zlow etaHigh jac.1 jac.2 signed rfl rfl
  have est := integral_mono_ae (il.const_mul (a/4)) (wi.add (ir.const_mul (4*C))) ((ae_restrict_mem measurableSet_ball).mono compare)
  change (∫ y in ball x r, (a/4)*L y)≤∫ y in ball x r, work y+(4*C)*R y at est
  rw [integral_const_mul,integral_add wi (ir.const_mul (4*C)),wz,zero_add,integral_const_mul] at est
  refine ⟨il,ir,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [est]

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.active_ball_power_energy
