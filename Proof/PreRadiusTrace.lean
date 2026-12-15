module
public import ScaleUniformInteriorValues
public import InteriorTraceRegularity
import all ProofAffine.GradientAffine

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open CompactFlatHessian ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

omit [T2Space M] in
private theorem flat_energy_at_common_distortion
    (scale floor ceiling matrixBound : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound) :
    ∃ distortion > (0:ℝ), ∀ α L h : ℝ, α ≤ 1 → 0 ≤ L → 0 ≤ h → ∃ C ≥ (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Z f : SpatialPoint → ℝ)
      (K : TensorField) (a τ : ℝ) (U : Set SpatialPoint) (center : SpatialPoint)
      (r : ℝ) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center (2*r) ⊆ U →
      0 < r → r ≤ 1 → |a| ≤ 1 → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y ∈ closedBall center (2*r),
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
        floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
        (∀ i j, |K y i j| ≤ h) ∧ |τ * f y| ≤ h ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
        ChartTraceEquation c data scale τ a hs Z f K y ∧ |f y - (p y + b)| ≤ L*(2*r)^(1+α)) →
      (∫ y in closedBall center r, hessianSquare f y) ≤ C*r^(1+2*α) := by
  obtain ⟨δ,hδ,E,hE,S,hS,henergy⟩ := chart_hessian_from_affine_values (M:=M)
    scale floor ceiling matrixBound hs hM
  refine ⟨δ,hδ,?_⟩
  intro α L h hα1 hL hh
  let V := 8 * (Real.pi * 4 / 3)
  refine ⟨E*V*((S*h)^2 + L^2*(2:ℝ)^(2+2*α)), by dsimp only [V]; positivity, ?_⟩
  intro c data Z f K a τ U center r p b hU htarget hOU hr hr1 ha hZ hf hchart
  have hmain := henergy c data Z f K a τ h U center r (2*r) (L*(2*r)^(1+α)) p b
    hU htarget hOU hr.le (by linarith) (by positivity) ha hh hZ hf hchart
  have hvol : volume.real (closedBall center (2*r)) = V*r^(3:ℕ) := by
    simp only [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
    dsimp only [V]
    ring
  have hscaled : ((2*r)^(1+α))^(2:ℕ) = (2:ℝ)^(2+2*α)*r^(2+2*α) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le, mul_pow,
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul_natCast hr.le]
    rw [show (1+α)*(2:ℕ)=(2:ℝ)+2*α by ring]
  have hpow : r^(3:ℕ)*((2*r)^(1+α))^(2:ℕ)/r^(4:ℕ) =
      (2:ℝ)^(2+2*α)*r^(1+2*α) := by
    rw [hscaled,Real.rpow_add hr 2 (2*α),Real.rpow_add hr 1 (2*α),Real.rpow_two,Real.rpow_one]
    field_simp [hr.ne']
  have hsmall : r^(3:ℕ) ≤ r^(1+2*α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1+2*α ≤ (3:ℝ) by linarith)
  rw [hvol,show 2*r-r=r by ring,mul_pow] at hmain
  calc
    _ ≤ _ := hmain
    _ = E*V*((S*h)^2*r^(3:ℕ)+L^2*(r^(3:ℕ)*((2*r)^(1+α))^(2:ℕ)/r^(4:ℕ))) := by ring
    _ ≤ E*V*((S*h)^2*r^(1+2*α)+L^2*((2:ℝ)^(2+2*α)*r^(1+2*α))) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)) le_rfl) (by dsimp only [V]; positivity)
    _ = _ := by ring

private theorem intrinsic_energy_at_common_distortion
    (scale floor ceiling matrixBound : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound) :
    ∃ distortion > (0:ℝ), ∀ α L h : ℝ, α ≤ 1 → 0 ≤ L → 0 ≤ h →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
    IsCompact V → V ⊆ c.chart.target → ∃ C ≥ (0:ℝ),
    ∀ (Z : SpatialPoint → ℝ) (F : M → ℝ) (K : TensorField) (a τ : ℝ)
      (U : Set SpatialPoint) (center : SpatialPoint) (r : ℝ) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ),
      let f := F ∘ c.chart.symm
      IsOpen U → U ⊆ c.chart.target → closedBall center (2*r) ⊆ U → closedBall center (2*r) ⊆ V →
      0 < r → r ≤ 1 → |a| ≤ 1 → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y ∈ closedBall center (2*r),
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
        floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
        (∀ i j, |K y i j| ≤ h) ∧ |τ * f y| ≤ h ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
        ChartTraceEquation c data scale τ a hs Z f K y ∧ |f y - (p y + b)| ≤ L*(2*r)^(1+α) ∧
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm y)) →
      (∫⁻ y in closedBall center r, ENNReal.ofReal (c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y))) ≤
        ENNReal.ofReal (C*r^(1+2*α)) := by
  obtain ⟨δ,hδ,energy⟩ := flat_energy_at_common_distortion (M:=M) scale floor ceiling matrixBound hs hM
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),?_⟩
  intro α L h hα1 hL hh c data V hV hVt
  obtain ⟨E,hE,henergy⟩ := energy α L h hα1 hL hh
  obtain ⟨G,hG,hgrad⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨T,hT,hcov⟩ := c.exists_compact_intrinsicHessianNormSq_bound data V hV hVt
  obtain ⟨D,hD⟩ := hV.exists_bound_of_continuousOn ((c.volumeDensity_continuousOn data).mono hVt)
  let A := max 0 D * T
  have hA : 0 ≤ A := mul_nonneg (le_max_left _ _) hT.le
  let ν := Real.pi*4/3
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  refine ⟨A*(E+ν*G^2),by positivity,?_⟩
  intro Z F K a τ U center r p b f hU ht hOU hOV hr hr1 ha hZ hf hchart
  let I := closedBall center r
  have hIO : I ⊆ closedBall center (2*r) := closedBall_subset_closedBall (by linarith)
  have he := henergy c data Z f K a τ U center r p b hU ht hOU hr hr1 ha hZ hf (by
    intro y hy
    obtain ⟨hg,hd,hfl,hce,hK,hcap,hΓ,ht,hflat,_⟩ := hchart y hy
    exact ⟨hg.trans (min_le_left _ _),hd,hfl,hce,hK,hcap,hΓ,ht,hflat⟩)
  have hpt (y : SpatialPoint) (hy : y ∈ I) :
      c.volumeDensity data y * data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y) ≤
        A*(hessianSquare f y+G^2) := by
    obtain ⟨hg,_,hfl,hce,_,_,_,_,_,hF⟩ := hchart y (hIO hy)
    have hyV := hOV (hIO hy)
    have hg' := hgrad c data Z f y (hVt hyV) (hg.trans (min_le_right _ _)) hfl hce
    have hhess := hcov F y hyV hF
    have hv : c.volumeDensity data y ≤ max 0 D := (le_abs_self _).trans ((hD y hyV).trans (le_max_right _ _))
    have hvs : 0 ≤ c.volumeDensity data y := c.volumeDensity_nonneg data y
    calc
      _ ≤ c.volumeDensity data y * (T*(hessianSquare f y+G^2)) :=
        mul_le_mul_of_nonneg_left (hhess.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hg' 2)) hT.le)) hvs
      _ ≤ max 0 D * (T*(hessianSquare f y+G^2)) :=
        mul_le_mul_of_nonneg_right hv (mul_nonneg hT.le (add_nonneg (hessianSquare_nonnegative _ _) (sq_nonneg _)))
      _ = _ := by dsimp only [A]; ring
  have hi := ((GradientAffine.hessianSquare_continuousOn hU hf).mono (hIO.trans hOU)).integrableOn_compact
    (μ:=volume) (isCompact_closedBall center r)
  let _ : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hc := integrable_const (μ:=volume.restrict I) (G^2)
  have hind := (hi.add hc).const_mul A
  have hn (y : SpatialPoint) : 0 ≤ A*(hessianSquare f y+G^2) :=
    mul_nonneg hA (add_nonneg (hessianSquare_nonnegative _ _) (sq_nonneg _))
  have hvol : volume.real I = ν*r^(3:ℕ) := by
    dsimp only [I,ν]
    rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hsmall : r^(3:ℕ) ≤ r^(1+2*α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1+2*α ≤ (3:ℝ) by linarith)
  calc
    _ ≤ ∫⁻ y in I, ENNReal.ofReal (A*(hessianSquare f y+G^2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=I) isClosed_closedBall.measurableSet] with y hy
      exact ENNReal.ofReal_le_ofReal (hpt y hy)
    _ = ENNReal.ofReal (∫ y in I, A*(hessianSquare f y+G^2)) :=
      (ofReal_integral_eq_lintegral_ofReal hind (Eventually.of_forall hn)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul,integral_add hi hc,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,hvol]
      calc
        _ ≤ A*(E*r^(1+2*α)+ν*r^(1+2*α)*G^2) :=
          mul_le_mul_of_nonneg_left (add_le_add he (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsmall hν) (sq_nonneg _))) hA
        _ = _ := by ring

/-- The metric distortion is chosen before both the chart and its radius. -/
theorem pre_radius_first_trace_regularities
    (scale floor ceiling M₀ G ν Vmax h : ℝ) (hs : 0 < scale) (hM : 0 ≤ M₀)
    (hG : 0 ≤ G) (hν : 0 < ν) (hVmax : 0 ≤ Vmax) (hh : 0 < h) :
    ∃ α > (0:ℝ), α < 1 ∧ ∃ e > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ R, 0 < R → R ≤ r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
      IsCompact V → V ⊆ c.chart.target →
    ∃ H ≥ (0:ℝ), ∃ E ≥ (0:ℝ), ∃ P ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a τ : ℝ) (U : Set SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      (∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
      IsOpen U → U ⊆ c.chart.target →
      (∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → |a| ≤ 1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y ∈ U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      (∀ x y, closedBall x R ⊆ U → closedBall y R ⊆ U → 2*dist x y ≤ R →
        ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ H*(dist x y)^α) ∧
      let density := fun y => c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
      let μ := volume.withDensity (fun y => ENNReal.ofReal (density y))
      ∀ center, closedBall center R ⊆ U → closedBall center R ⊆ V →
        ∀ r, 0 < r → 2*r ≤ R →
        (∫⁻ y in closedBall center r, ENNReal.ofReal (density y)) ≤ ENNReal.ofReal (E*r^(1+2*α)) ∧
        (∫⁻ y in ball center r, ENNReal.ofReal ((dist center y)⁻¹) ∂μ) ≤ ENNReal.ofReal (P*r^(2*α)) := by
  obtain ⟨α,hα,hα1,d,hd,s₀,hs₀,K,hK,values⟩ := relative_interior_affine_values (M:=M)
    scale floor ceiling M₀ G ν Vmax h hs hM hG hν hVmax hh
  obtain ⟨e,he,energyData⟩ := intrinsic_energy_at_common_distortion (M:=M) scale floor ceiling M₀ hs hM
  refine ⟨α,hα,hα1,min d e,lt_min hd he,min 1 s₀,lt_min one_pos hs₀,?_⟩
  intro R hR hRs c data V hV hVt
  let C := K/R^α
  have hC : 0≤C := div_nonneg hK (Real.rpow_nonneg hR.le _)
  have decay := values R hR (hRs.trans (min_le_right _ _))
  obtain ⟨E,hE,energy⟩ := energyData α C h hα1.le hC hh.le c data V hV hVt
  have hgap : 0 < 1-(1/2:ℝ)^α := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  have hgap' : 0 < 1-(1/2:ℝ)^(2*α) := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨2*(6*C/(1-(1/2:ℝ)^α))+4*C*(2:ℝ)^(1+α),by positivity,
    E,hE,2*E/(1-(1/2:ℝ)^(2*α)),by positivity,?_⟩
  intro D F Z a τ U f z hint hU htarg hdom hF hz ha hfirst hg
  have hf : ContDiffOn ℝ 2 f U := fun y hy => (hfirst c y (htarg hy) (hdom y hy)).1.contDiffWithinAt
  have hcenter (x) (hx : closedBall x R ⊆ U) : hasAffineValueBounds f x R C α :=
    decay c data D F Z a τ U x hint hU htarg hx hdom hF hz ha hfirst (fun y hy =>
      ⟨(hg y (hx hy)).1.trans (min_le_left _ _),(hg y (hx hy)).2⟩)
  constructor
  · intro x y hx hy hxy
    apply derivative_holder_of_affine_values f x y hC hα hxy _ _ (hcenter x hx) (hcenter y hy)
    · exact (hf.contDiffAt (hU.mem_nhds (hx (mem_closedBall_self hR.le)))).differentiableAt (by norm_num)
    · exact (hf.contDiffAt (hU.mem_nhds (hy (mem_closedBall_self hR.le)))).differentiableAt (by norm_num)
  intro density μ center hOU hOV
  have hm (s : ℝ) (hs' : 0 < s) (hsR : s ≤ R/2) :
      μ (closedBall center s) ≤ ENNReal.ofReal (E*s^(1+2*α)) := by
    have hR1 : R ≤ 1 := hRs.trans (min_le_left _ _)
    have h2 : 2*s ≤ R := by linarith
    have hsub : closedBall center (2*s) ⊆ closedBall center R := closedBall_subset_closedBall h2
    obtain ⟨p,b,hpb⟩ := hcenter center hOU (2*s) (by positivity) h2
    rw [show μ = volume.withDensity _ by rfl, withDensity_apply _ isClosed_closedBall.measurableSet]
    apply energy z F (c.tensorInCoordinates data) a τ U center s p b hU htarg (hsub.trans hOU)
      (hsub.trans hOV) hs' (by linarith) ha hz hf
    intro y hy
    have hyU := hOU (hsub hy)
    obtain ⟨hg',hd,_,_,_,hfl,hce,hK,hcap,hΓ,_⟩ := hg y hyU
    exact ⟨hg'.trans (min_le_right _ _),hd,hfl,hce,hK,hcap,hΓ,
      chart_trace_equation_of_classical_solution D data F Z a scale τ hs hfirst c y (htarg hyU) (hdom y hyU),
      hpb y hy,hF y hyU⟩
  intro r hr hrR
  have hr' : r ≤ R/2 := by linarith
  constructor
  · simpa only [μ,withDensity_apply _ isClosed_closedBall.measurableSet] using hm r hr hr'
  · have hp := newtonian_potential_le_of_morrey_radius μ center (R/2) E (2*α)
      (half_pos hR) hE (by positivity) hm hr hr'
    convert hp using 2
    ring

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.pre_radius_first_trace_regularities

