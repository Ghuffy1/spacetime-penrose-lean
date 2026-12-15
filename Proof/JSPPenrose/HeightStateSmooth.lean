import JSPPenrose.ExhaustionFirstC3
import JSPPenrose.PrincipalStatePositive


/-! Smoothness of the implicit height in all of its finite-dimensional arguments, including zero slope. -/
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

private theorem height_square_nonneg (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (u : SecondFluxState) (hu : u.1 ∈ c.chart.target) : 0 ≤ stateSquare c data u := by
  unfold stateSquare Elliptic.matrixCLM
  rw [Matrix.inner_toEuclideanCLM]
  simpa only [star_trivial] using
    (c.metricInCoordinates_posDef data hu).inv.posSemidef.dotProduct_mulVec_nonneg
      ((InnerProductSpace.toDual ℝ SpatialPoint).symm u.2.2).ofLp

theorem state_height_contDiffAt (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (u : SecondFluxState) (hu : u.1 ∈ c.chart.target) :
    ContDiffAt ℝ (⊤:ℕ∞) (stateHeight c data scale hs) u := by
  let O : Set SecondFluxState := Prod.fst ⁻¹' c.chart.target
  have ho : IsOpen O := c.chart.open_target.preimage continuous_fst
  have hux : u ∈ O := hu
  let G := fun v : SecondFluxState => (c.metricInCoordinates data v.1)⁻¹
  let p := fun v : SecondFluxState => v.2.2
  let t := stateHeight c data scale hs
  let q := stateSquare c data
  have hG : ContDiffAt ℝ (⊤:ℕ∞) G u := ((contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data hu)
    (c.metricInCoordinates_posDef data hu).det_pos.ne')).comp u contDiffAt_fst
  have hp : ContDiffAt ℝ (⊤:ℕ∞) p u := contDiffAt_snd.comp u contDiffAt_snd
  have hgrad : ContDiffAt ℝ (⊤:ℕ∞) (fun v : SecondFluxState => (InnerProductSpace.toDual ℝ SpatialPoint).symm (p v)) u :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.contDiff.contDiffAt.comp u hp
  have hq : ContDiffAt ℝ (⊤:ℕ∞) q u := hgrad.inner ℝ
    ((RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp u hG).clm_apply hgrad)
  have ht : ContDiffAt ℝ (⊤:ℕ∞) t u := by
    apply contDiffAt_height_of_normSquare_equation (profileLapse scale) (profileLapse_contDiff scale)
      (profileLapse_pos _) (profileLapse_monotone hs.le) t (fun v : SecondFluxState => v.2.1) q
      (contDiffAt_fst.comp u contDiffAt_snd) hq
    · exact eventually_of_mem (ho.mem_nhds hux) (fun v hv => height_square_nonneg c data v hv)
    · apply eventually_of_mem (ho.mem_nhds hux)
      intro v hv
      simpa only [t,q,stateHeight,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (height_square_nonneg c data v hv)] using
        profileHeight_equation scale hs (v.2.1,Real.sqrt (stateSquare c data v))
  exact ht

end JSPPenrose.FixedProfileJet.ExhaustionData
