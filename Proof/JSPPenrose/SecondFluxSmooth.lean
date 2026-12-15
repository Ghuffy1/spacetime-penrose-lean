import JSPPenrose.ExhaustionFluxState
import JSPPenrose.PrincipalStatePositive


/-! Smoothness of the second flux in all of its finite-dimensional arguments, including zero slope. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

  [IsManifold (𝓡∂ 3) ∞ M]

private theorem state_sq_nonneg (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (u : SecondFluxState) (hu : u.1 ∈ c.chart.target) : 0 ≤ stateSquare c data u := by
  unfold stateSquare Elliptic.matrixCLM
  rw [Matrix.inner_toEuclideanCLM]
  simpa only [star_trivial] using
    (c.metricInCoordinates_posDef data hu).inv.posSemidef.dotProduct_mulVec_nonneg
      ((InnerProductSpace.toDual ℝ SpatialPoint).symm u.2.2).ofLp

theorem second_flux_state_contDiffAt (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (u : SecondFluxState) (hu : u.1 ∈ c.chart.target) :
    ContDiffAt ℝ (⊤:ℕ∞) (secondFluxStateMaps c data scale hs) u := by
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
  have hG : ContDiffAt ℝ (⊤:ℕ∞) G u := ((contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data hu)
    (c.metricInCoordinates_posDef data hu).det_pos.ne')).comp u contDiffAt_fst
  have hcell (i k : SpatialIndex) := contDiffAt_pi.mp (contDiffAt_pi.mp hG i) k
  have hp : ContDiffAt ℝ (⊤:ℕ∞) p u := contDiffAt_snd.comp u contDiffAt_snd
  have hgrad : ContDiffAt ℝ (⊤:ℕ∞) (fun v : SecondFluxState => (InnerProductSpace.toDual ℝ SpatialPoint).symm (p v)) u :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.contDiff.contDiffAt.comp u hp
  have hq : ContDiffAt ℝ (⊤:ℕ∞) q u := hgrad.inner ℝ
    ((RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp u hG).clm_apply hgrad)
  have hV (i : SpatialIndex) : ContDiffAt ℝ (⊤:ℕ∞) (fun v => V v i) u :=
    ContDiffAt.sum fun k _ => (hcell i k).mul (hp.clm_apply contDiffAt_const)
  have ht : ContDiffAt ℝ (⊤:ℕ∞) t u := by
    apply contDiffAt_height_of_normSquare_equation (profileLapse scale) (profileLapse_contDiff scale)
      (profileLapse_pos _) (profileLapse_monotone hs.le) t (fun v : SecondFluxState => v.2.1) q
      (contDiffAt_fst.comp u contDiffAt_snd) hq
    · exact eventually_of_mem (ho.mem_nhds hux) (fun v hv => state_sq_nonneg c data v hv)
    · apply eventually_of_mem (ho.mem_nhds hux)
      intro v hv
      simpa only [t,q,stateHeight,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (state_sq_nonneg c data v hv)] using
        profileHeight_equation scale hs (v.2.1,Real.sqrt (stateSquare c data v))
  have hl : ContDiffAt ℝ (⊤:ℕ∞) l u := ((profileLapse_contDiff scale).contDiffAt).comp u ht
  have ha : ContDiffAt ℝ (⊤:ℕ∞) a u := ((profileSlope_contDiff scale).contDiffAt).comp u ht
  have hqu : 0 ≤ q u := state_sq_nonneg c data u hu
  have hD : ContDiffAt ℝ (⊤:ℕ∞) D u := contDiffAt_const.add ((hl.pow 2).mul hq)
  have hDu : 0 < D u := by
    dsimp only [D]
    positivity
  have hR : ContDiffAt ℝ (⊤:ℕ∞) R u := by
    simpa only [R,normSquareResponse,logarithmicSlope_profileLapse,a,l,D] using
      (contDiffAt_const.add (ha.mul (contDiffAt_const.sub (hD.inv hDu.ne'))) :
        ContDiffAt ℝ (⊤:ℕ∞) (fun v => 4+a v*(1-(D v)⁻¹)) u)
  have hRu : 0 < R u := normSquareResponse_pos _ (profileLapse_pos _) (profileLapse_monotone hs.le) (t u) (q u) hqu
  have hcorr := ((ha.add (contDiffAt_const (c:=(4:ℝ)))).div hR hRu.ne').mul ((hl.pow 2).div hD hDu.ne')
  have hA (i k : SpatialIndex) : ContDiffAt ℝ (⊤:ℕ∞) (fun v => stateAxial c data scale hs v i k) u :=
    (hcell i k).sub ((hcorr.mul (hV i)).mul (hV k))
  have hρ : ContDiffAt ℝ (⊤:ℕ∞) (fun v : SecondFluxState => c.volumeDensity data v.1) u :=
    ((c.volumeDensity_contDiffAt data hu)).comp u contDiffAt_fst
  have he : ContDiffAt ℝ (⊤:ℕ∞) (fun v => Real.exp (2*t v)) u :=
    Real.contDiff_exp.contDiffAt.comp u (contDiffAt_const.mul ht)
  have hK (i m : SpatialIndex) : ContDiffAt ℝ (⊤:ℕ∞) (fun v : SecondFluxState => c.tensorInCoordinates data v.1 i m) u :=
    (contDiffAt_pi.mp (contDiffAt_pi.mp (c.tensorInCoordinates_contDiffAt data hu) i) m).comp u contDiffAt_fst
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    exact fun k => (contDiffAt_const.mul (hρ.mul ((he.mul hl).mul (hD.sqrt hDu.ne')))).mul (hA i k)
  · apply contDiffAt_pi.mpr
    intro k
    exact ContDiffAt.sum fun i _ => (((hρ.mul he).mul (hl.pow 2)).mul
      (ContDiffAt.sum fun m _ => (hA m k).mul (hK i m))).mul (hV i)

end JSPPenrose.FixedProfileJet.ExhaustionData
