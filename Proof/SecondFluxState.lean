module

public import UniformFrozenTrace
public import ProfileEstimates.InteriorProfileFlux
import all Mathlib.Analysis.Normed.Operator.Basic

/-! The principal coefficient and tensor drift of the second equation as functions
of the chart point, the value of the second field, and the first derivative of
the first field. Smoothness at a vanishing first derivative uses the implicit
equation for the squared slope. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Filter Set Metric Manifold Matrix SmoothCoordinateChart CoupledWarp CompactFlatHessian
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise

abbrev SecondFluxState := SpatialPoint × ℝ × (SpatialPoint →L[ℝ] ℝ)

def fieldFluxState (f z : SpatialPoint → ℝ) (y : SpatialPoint) : SecondFluxState :=
  (y,z y,fderiv ℝ f y)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def stateSquare (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (u : SecondFluxState) : ℝ :=
  let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm u.2.2
  inner ℝ v (Elliptic.matrixCLM ((c.metricInCoordinates data u.1)⁻¹) v)

def stateHeight (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (u : SecondFluxState) : ℝ :=
  profileHeight scale hs (u.2.1,Real.sqrt (stateSquare c data u))

def stateAxial (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (u : SecondFluxState) (i k : SpatialIndex) : ℝ :=
  let t := stateHeight c data scale hs u
  let q := stateSquare c data u
  let l := profileLapse scale t
  let v := jetGradient (c.metricInCoordinates data) u.1 u.2.2
  (c.metricInCoordinates data u.1)⁻¹ i k -
    ((profileSlope scale t + 4) / normSquareResponse (profileLapse scale) t q *
      (l^2 / (1+l^2*q))) * v i * v k

/-- Density-weighted principal entries, and drift for unit tensor multiplier. -/
def secondFluxStateMaps (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (u : SecondFluxState) : CovariantTensor × CartesianPoint :=
  let t := stateHeight c data scale hs u
  let q := stateSquare c data u
  let l := profileLapse scale t
  let A := stateAxial c data scale hs u
  let ρ := c.volumeDensity data u.1
  let v := jetGradient (c.metricInCoordinates data) u.1 u.2.2
  (fun i k => 4*(ρ*(Real.exp (2*t)*l*Real.sqrt (1+l^2*q)))*A i k,
    fun k => ∑ i, (ρ*Real.exp (2*t)*l^2 * ∑ m, A m k*c.tensorInCoordinates data u.1 i m) * v i)

theorem second_flux_state_matches (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0 < scale) (f z : SpatialPoint → ℝ) (y : SpatialPoint) (k : SpatialIndex) :
    let P := secondFluxStateMaps c data scale hs (fieldFluxState f z y)
    (∀ i, P.1 i k = 4*chartFluxWeight c data scale hs z f y*chartHeightAxial c data scale hs z f y i k) ∧
      max (1-s) 0 * P.2 k = chartDriftFlux c data scale s hs z f (c.tensorInCoordinates data) k y := by
  refine ⟨fun _ => rfl,?_⟩
  unfold chartDriftFlux chartDriftMatrix chartTraceMultiplier
  dsimp only [secondFluxStateMaps,fieldFluxState]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let w := chartTraceMultiplier c data scale hs z f y
  let a := ∑ m, chartHeightAxial c data scale hs z f y m k * c.tensorInCoordinates data y i m
  let v := jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) i
  change max (1-s) 0 * (w*a*v) = w*max (1-s) 0*a*v
  ring

private theorem state_square_nonneg (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (u : SecondFluxState) (hu : u.1 ∈ c.chart.target) : 0 ≤ stateSquare c data u := by
  unfold stateSquare Elliptic.matrixCLM
  rw [Matrix.inner_toEuclideanCLM]
  simpa only [star_trivial] using
    (c.metricInCoordinates_posDef data hu).inv.posSemidef.dotProduct_mulVec_nonneg
      ((InnerProductSpace.toDual ℝ SpatialPoint).symm u.2.2).ofLp

theorem second_flux_state_smooth (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (u : SecondFluxState) (hu : u.1 ∈ c.chart.target) :
    ContDiffAt ℝ 1 (secondFluxStateMaps c data scale hs) u := by
  let O : Set SecondFluxState := Prod.fst ⁻¹' c.chart.target
  have ho : IsOpen O := c.chart.open_target.preimage continuous_fst
  have hux : u ∈ O := hu
  let G := fun v : SecondFluxState => (c.metricInCoordinates data v.1)⁻¹
  let p := fun v : SecondFluxState => v.2.2
  let V := fun v : SecondFluxState => jetGradient (c.metricInCoordinates data) v.1 v.2.2
  let t := stateHeight c data scale hs
  let q := stateSquare c data
  let l := fun v => profileLapse scale (t v)
  let a := fun v => profileSlope scale (t v)
  let D := fun v => 1+(l v)^2*q v
  let R := fun v => normSquareResponse (profileLapse scale) (t v) (q v)
  have hG : ContDiffAt ℝ 1 G u := ((contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data hu)
    (c.metricInCoordinates_posDef data hu).det_pos.ne').of_le (m:=1) (by simp)).comp u contDiffAt_fst
  have hcell (i k : SpatialIndex) := contDiffAt_pi.mp (contDiffAt_pi.mp hG i) k
  have hp : ContDiffAt ℝ 1 p u := contDiffAt_snd.comp u contDiffAt_snd
  have hgrad : ContDiffAt ℝ 1 (fun v : SecondFluxState => (InnerProductSpace.toDual ℝ SpatialPoint).symm (p v)) u :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.contDiff.contDiffAt.comp u hp
  have hq : ContDiffAt ℝ 1 q u := hgrad.inner ℝ
    ((RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp u hG).clm_apply hgrad)
  have hV (i : SpatialIndex) : ContDiffAt ℝ 1 (fun v => V v i) u :=
    ContDiffAt.sum fun k _ => (hcell i k).mul (hp.clm_apply contDiffAt_const)
  have ht : ContDiffAt ℝ 1 t u := by
    apply ContDiffWithinAt.contDiffAt (s:=O) _ (ho.mem_nhds hux)
    apply contDiffWithinAt_one_height_of_normSquare_equation (profileLapse scale) (profileLapse_contDiff scale)
      (profileLapse_pos _) (profileLapse_monotone hs.le) t (fun v : SecondFluxState => v.2.1) q hux
      (contDiffAt_fst.comp u contDiffAt_snd).contDiffWithinAt hq.contDiffWithinAt
    · exact eventually_of_mem self_mem_nhdsWithin (fun v hv => state_square_nonneg c data v hv)
    · apply eventually_of_mem self_mem_nhdsWithin
      intro v hv
      simpa only [t,q,stateHeight,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (state_square_nonneg c data v hv)] using
        profileHeight_equation scale hs (v.2.1,Real.sqrt (stateSquare c data v))
  have hl : ContDiffAt ℝ 1 l u := ((profileLapse_contDiff scale).contDiffAt.of_le (by simp)).comp u ht
  have ha : ContDiffAt ℝ 1 a u := ((profileSlope_contDiff scale).contDiffAt.of_le (by simp)).comp u ht
  have hqu : 0 ≤ q u := state_square_nonneg c data u hu
  have hD : ContDiffAt ℝ 1 D u := contDiffAt_const.add ((hl.pow 2).mul hq)
  have hDu : 0 < D u := by dsimp only [D]; positivity
  have hR : ContDiffAt ℝ 1 R u := by
    simpa only [R,normSquareResponse,logarithmicSlope_profileLapse,a,l,D] using
      (contDiffAt_const.add (ha.mul (contDiffAt_const.sub (hD.inv hDu.ne'))) :
        ContDiffAt ℝ 1 (fun v => 4+a v*(1-(D v)⁻¹)) u)
  have hRu : 0 < R u := normSquareResponse_pos _ (profileLapse_pos _) (profileLapse_monotone hs.le) (t u) (q u) hqu
  have hcorr := ((ha.add (contDiffAt_const (c:=(4:ℝ)))).div hR hRu.ne').mul ((hl.pow 2).div hD hDu.ne')
  have hA (i k : SpatialIndex) : ContDiffAt ℝ 1 (fun v => stateAxial c data scale hs v i k) u :=
    (hcell i k).sub ((hcorr.mul (hV i)).mul (hV k))
  have hρ : ContDiffAt ℝ 1 (fun v : SecondFluxState => c.volumeDensity data v.1) u :=
    ((c.volumeDensity_contDiffAt data hu).of_le (m:=1) (by simp)).comp u contDiffAt_fst
  have he : ContDiffAt ℝ 1 (fun v => Real.exp (2*t v)) u :=
    Real.contDiff_exp.contDiffAt.comp u (contDiffAt_const.mul ht)
  have hK (i m : SpatialIndex) : ContDiffAt ℝ 1 (fun v : SecondFluxState => c.tensorInCoordinates data v.1 i m) u :=
    (chart_prepared_tensor_regular c data u.1 hu i m).comp u contDiffAt_fst
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    exact fun k => (contDiffAt_const.mul (hρ.mul ((he.mul hl).mul (hD.sqrt hDu.ne')))).mul (hA i k)
  · apply contDiffAt_pi.mpr
    intro k
    exact ContDiffAt.sum fun i _ => (((hρ.mul he).mul (hl.pow 2)).mul
      (ContDiffAt.sum fun m _ => (hA m k).mul (hK i m))).mul (hV i)

private theorem field_state_derivative_bound (f z : SpatialPoint → ℝ) (y : SpatialPoint)
    (hf : ContDiffAt ℝ 2 f y) (hz : DifferentiableAt ℝ z y) :
    ‖fderiv ℝ (fieldFluxState f z) y‖ ≤ 1+‖_root_.gradient z y‖+‖iteratedFDeriv ℝ 2 f y‖ := by
  let D := fderiv ℝ f
  have hD : DifferentiableAt ℝ D y := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hF := (hasFDerivAt_id y).prodMk (hz.hasFDerivAt.prodMk hD.hasFDerivAt)
  have hnorm : ‖fderiv ℝ D y‖ = ‖iteratedFDeriv ℝ 2 f y‖ := by
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
  have hb : 0 ≤ 1+‖_root_.gradient z y‖+‖iteratedFDeriv ℝ 2 f y‖ := by positivity
  change ‖fderiv ℝ (fun x => (id x,z x,D x)) y‖ ≤ _
  rw [hF.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro v
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,Prod.norm_mk,max_le_iff]
  have hzv := (fderiv ℝ z y).le_opNorm v
  rw [norm_fderiv_eq_norm_gradient] at hzv
  have hDv := (fderiv ℝ D y).le_opNorm v
  rw [hnorm] at hDv
  let T := 1+‖_root_.gradient z y‖+‖iteratedFDeriv ℝ 2 f y‖
  have h1 : 1 ≤ T := by dsimp [T]; linarith only [norm_nonneg (_root_.gradient z y),norm_nonneg (iteratedFDeriv ℝ 2 f y)]
  have h2 : ‖_root_.gradient z y‖ ≤ T := by dsimp [T]; linarith only [norm_nonneg (iteratedFDeriv ℝ 2 f y)]
  have h3 : ‖iteratedFDeriv ℝ 2 f y‖ ≤ T := by dsimp [T]; linarith only [norm_nonneg (_root_.gradient z y)]
  exact ⟨(one_mul ‖v‖).symm.le.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)),
    hzv.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)),hDv.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))⟩

private theorem bound_compact_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : E → F) {K : Set E} (hK : IsCompact K)
    (hc : ∀ v ∈ K, ContDiffAt ℝ 1 p v) : ∃ C : ℝ, ∀ v ∈ K, ‖fderiv ℝ p v‖ ≤ C := by
  apply hK.exists_bound_of_continuousOn
  intro v hv
  exact ((hc v hv).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt

/-- All derivatives of the density-weighted principal matrix and the unit
drift obey the same linear growth bound. The constant depends on the compact
chart and the zeroth-order state bounds, before either field is selected. -/
theorem uniform_original_flux_derivative (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (V : Set SpatialPoint) (hV : IsCompact V) (ht : V ⊆ c.chart.target)
    (B : ℝ) : ∃ C ≥ (0:ℝ), ∀ (f z : SpatialPoint → ℝ) (y : SpatialPoint), y ∈ V →
      |z y| ≤ B → ‖_root_.gradient f y‖ ≤ B → ContDiffAt ℝ 2 f y → DifferentiableAt ℝ z y →
      ‖fderiv ℝ (secondFluxStateMaps c data scale hs ∘ fieldFluxState f z) y‖ ≤
        C*(1+‖_root_.gradient z y‖+‖iteratedFDeriv ℝ 2 f y‖) := by
  let P := secondFluxStateMaps c data scale hs
  let K : Set SecondFluxState := V ×ˢ closedBall 0 B
  have hK : IsCompact K := hV.prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := bound_compact_derivative P hK (fun u hu => second_flux_state_smooth c data scale hs u (ht hu.1))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro f z y hy hz hf hfr hzr
  let I := fieldFluxState f z
  have hi : I y ∈ K := by
    refine ⟨hy,?_⟩
    rw [mem_closedBall,dist_zero_right]
    change max ‖z y‖ ‖fderiv ℝ f y‖ ≤ B
    simpa only [Real.norm_eq_abs,norm_fderiv_eq_norm_gradient,max_le_iff] using And.intro hz hf
  have hI : DifferentiableAt ℝ I y := differentiableAt_id.prodMk
    (hzr.prodMk ((hfr.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero))
  have hP := (second_flux_state_smooth c data scale hs (I y) (ht hy)).differentiableAt one_ne_zero
  rw [fderiv_comp y hP hI]
  have hCb : ‖fderiv ℝ P (I y)‖ ≤ C := by simpa using hC _ hi
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hCb.trans (le_max_left _ _))
    (field_state_derivative_bound f z y hfr hzr) (norm_nonneg _) (le_max_right _ _))

end JSPPenrose.FixedProfileJet
