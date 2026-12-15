module

public import InteriorEnergy
public import BoundaryValues
import all ChartFreezing
import all Freezing.FromValues

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set CompactFlatHessian SmoothCoordinateChart CoupledWarp
open FixedProfileJet ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- On an ambient chart cut by a Dirichlet plane, the physical first equation
gives a value-only Hessian bound on the positive half-ball. Neither the PDE
nor geometric inequalities are assumed on the negative half. -/
theorem positive_chart_hessian_from_affine_values
    (scale floor ceiling matrixBound : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound) :
    ∃ distortion > (0:ℝ), ∃ d ≥ (0:ℝ), d < 1 ∧ ∃ S ≥ (0:ℝ), ∃ cutoff ≥ (1:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Z f : SpatialPoint → ℝ)
      (K : TensorField) (a τ h : ℝ) (U : Set SpatialPoint) (center : SpatialPoint)
      (r R amplitude : ℝ) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ),
      let half := {y : SpatialPoint | 0 < y 0}
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U → 0 ≤ r → r < R → |a| ≤ 1 → 0 ≤ h →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y ∈ closedBall center R, y 0 = 0 → f y = p y+b) →
      (∀ y ∈ half ∩ closedBall center R,
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
        floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
        (∀ i j, |K y i j| ≤ h) ∧ |τ * f y| ≤ h ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
        ChartTraceEquation c data scale τ a hs Z f K y ∧ |f y - (p y + b)| ≤ amplitude) →
      let t := (1-d)^2/2
      let P := 5184*matrixBound^2
      t*(∫ y in half ∩ closedBall center r, hessianSquare f y) ≤
        volume.real (closedBall center R)*(4*(S*h)^2+(37*P+3*P^2/t)*(cutoff/(R-r))^4*amplitude^2) := by
  obtain ⟨δ,hδ,d,hd,hd1,S,hS,hphys⟩ := chart_cordes_bounds_of_floor (M:=M) scale floor ceiling matrixBound hs hM
  obtain ⟨cutoff,hcut,hest⟩ := FlatDirichlet.halfball_hessian_from_values
  refine ⟨δ,hδ,d,hd,hd1,S,hS,cutoff,hcut,?_⟩
  intro c data Z f K a τ h U center r R amplitude p b half hU ht hOU hr hrR ha hh hZ hf hplane hg t P
  let O := closedBall center R
  let A : TensorField := chartHeightAxial c data scale hs Z f
  let A' : TensorField := fun y i j => O.indicator (fun x => A x i j) y
  let w := normalizedAffineError f p b 1
  have hw : ContDiffOn ℝ 2 w U := contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  have hAe (y : SpatialPoint) (hy : y ∈ O) : A' y = A y := by
    ext i j
    exact indicator_of_mem hy _
  obtain ⟨_,hAc⟩ := chart_axial_continuous c data scale hs hU ht hZ hf
  have hm (i j : SpatialIndex) : AEStronglyMeasurable (fun y => A' y i j) (volume.restrict half) := by
    have hwhole : AEStronglyMeasurable (fun y => A' y i j) volume :=
      (aestronglyMeasurable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (((hAc i j).mono hOU).aestronglyMeasurable isClosed_closedBall.measurableSet)
    exact hwhole.mono_measure Measure.restrict_le_self
  have hbounds (y : SpatialPoint) (hy : y ∈ half ∩ O) := by
    obtain ⟨hm,hdg,hfl,hceil,hK,hcap,hΓ,_,_⟩ := hg y hy
    exact hphys c data Z f K a τ h y (ht (hOU hy.2)) ha hh hm hdg hfl hceil hK hcap hΓ
  have hload (y : SpatialPoint) (hy : y ∈ half ∩ O) : |principalValue A' w y| ≤ S*h := by
    have hnorm := normalized_principal_at A' hU hf (hOU hy.2) p b 1
    have heq := chart_principal_eq_ordinary_source c data scale τ a hs Z f K (ht (hOU hy.2))
      (hf.contDiffAt (hU.mem_nhds (hOU hy.2))) (hg y hy).2.2.2.2.2.2.2.1
    have hwsrc : principalValue A' w y = ordinarySource c data scale τ a hs Z f K y := by
      rw [show principalValue A' w y = principalValue A' f y by simpa only [w,inv_one,one_mul] using hnorm]
      simpa only [principalValue,hAe y hy.2] using heq
    rw [hwsrc]
    exact (hbounds y hy).2.2
  have hhalf := hest A' w center U hr hrR hU hOU hw
    (fun y hy hy0 => by simp [w,normalizedAffineError,hplane y hy hy0]) hm hM hd hd1 hload
    (fun y hy => by simpa [w,normalizedAffineError] using (hg y hy).2.2.2.2.2.2.2.2)
    (fun y hy => by rw [hAe y hy.2]; exact (hbounds y hy).2.1)
    (fun y hy => by rw [hAe y hy.2]; exact (hbounds y hy).1)
  have hme : MeasurableSet half := measurableSet_lt measurable_const
    (EuclideanSpace.proj (0:Fin 3) : SpatialPoint →L[ℝ] ℝ).continuous.measurable
  have equal : (∫ y in half ∩ closedBall center r, hessianSquare f y) =
      ∫ y in half ∩ closedBall center r, hessianSquare w y := by
    apply setIntegral_congr_fun (hme.inter isClosed_closedBall.measurableSet)
    intro y hy
    have hyU := hOU (closedBall_subset_closedBall hrR.le hy.2)
    simp only [w,hessianSquare,normalized_partial_at hU hf hyU p b,inv_one,one_mul]
  rw [equal]
  exact hhalf

end JSPPenrose.FixedAxisFreezing

