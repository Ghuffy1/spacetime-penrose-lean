import PhysicalHeightPowerTest
import PhysicalFrameCutoff

/-! Change of coordinates for testing the physical divergence equation
against an arbitrary differentiable scalar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter Manifold Matrix SmoothCoordinateChart CoupledWarp EllipticPdes.Sobolev
open scoped ContDiff Manifold Topology RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def physicalFluxPair (data : SmoothInitialData M) (F Z : M → ℝ) (n s : ℝ) (hn : 0<n) (V : M → ℝ) (q : M) : ℝ :=
  let P := IntrinsicFixedProfileSecondMap.principalTensor data Z F n hn
  let W := IntrinsicFixedProfileSecondMap.conformalWeight data Z F n hn
  let J := IntrinsicFixedProfileSecondMap.vectorLoad data Z F n hn s
  4*W q*P q (data.gradient Z q) (data.gradient V q)+data.metric.inner q (J q) (data.gradient V q)

private theorem gradient_in_covectors (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (V : M → ℝ) (x : SpatialPoint) (hx : x∈c.chart.target)
    (hV : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) V (c.chart.symm x)) :
    data.gradient V (c.chart.symm x)=∑ i, partialDerivative i (V ∘ c.chart.symm) x •
      c.coordinateCovectorGradient data i (c.chart.symm x) := by
  rw [c.gradient_eq_coordinates_at data V hx hV]
  simp_rw [c.coordinateCovectorGradient_eq_inverse_sum data hx]
  simp only [coordinateGradient,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

private theorem derivative_coordinates (v : SpatialPoint) (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    fderiv ℝ f x v=∑ i, v i*partialDerivative i f x := by
  have vec : v=fluxVector (fun i => v i) := by ext i; exact (fluxVector_apply _ i).symm
  calc
    _ = fderiv ℝ f x (fluxVector (fun i => v i)) := congrArg (fderiv ℝ f x) vec
    _ = _ := by simp only [fluxVector,map_sum,map_smul,smul_eq_mul,partialDerivative]

/-- The Euclidean coordinate flux already includes the Riemannian volume
density. Its action on a test differential agrees with the intrinsic work. -/
theorem physical_flux_in_chart (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (F Z V : M → ℝ)
    (n s : ℝ) (hn : 0<n) (x : SpatialPoint) (hx : x∈c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (c.chart.symm x))
    (hz : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) Z (c.chart.symm x))
    (hv : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) V (c.chart.symm x)) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let J := originalSecondCoefficient c data n hn f z x (_root_.gradient z x)+
      originalSecondDrift c data n s hn f z (c.tensorInCoordinates data) x
    fderiv ℝ (V ∘ c.chart.symm) x J=c.volumeDensity data x * physicalFluxPair data F Z n s hn V (c.chart.symm x) := by
  intro f z J
  rw [derivative_coordinates]
  have entry (i : SpatialIndex) := (original_second_flux_component c data n s hn f z (c.tensorInCoordinates data) x hx i).trans
    (c.canonical_flux_eq_original_weighted_fields data Z F n s hn hx hf i)
  change (∑ i, J i*partialDerivative i (V ∘ c.chart.symm) x)=_
  simp_rw [show ∀ i : SpatialIndex, J i=_ from entry]
  unfold physicalFluxPair
  rw [gradient_in_covectors c data Z x hx hz,gradient_in_covectors c data V x hx hv]
  simp only [add_mul,Finset.sum_add_distrib,mul_add,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only [weightedPrincipal,partialD,partialDerivative,spatialDirection]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [weightedDrift,PiLp.toLp_apply]
    ring

/-- In an orthonormal chart the same flux acts through the finite jet in
the order used by the exponential-test work. -/
theorem physical_flux_in_normal_chart (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (F Z V : M → ℝ)
    (n s : ℝ) (hn : 0<n) (x : SpatialPoint) (hx : x∈c.chart.target) (hg : c.metricInCoordinates data x=1)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (c.chart.symm x))
    (hz : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) Z (c.chart.symm x))
    (hv : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) V (c.chart.symm x)) :
    let j := joinChartJet (c.metricInCoordinates data) (F ∘ c.chart.symm) (Z ∘ c.chart.symm) x
    let v := fun i => partialDerivative i (V ∘ c.chart.symm) x
    physicalFluxPair data F Z n s hn V (c.chart.symm x) =
      tensorPairing (weightedTensor 1 1 n hn j) v j.2.1+
        v ⬝ᵥ vectorLoad 1 (c.tensorInCoordinates data x) n hn s j := by
  intro j v
  let q := c.chart.symm x
  let T := weightedTensor 1 1 n hn j
  let ξ := j.2.1
  let A := IntrinsicFixedProfileSecondMap.principalTensor data Z F n hn
  let W := IntrinsicFixedProfileSecondMap.conformalWeight data Z F n hn
  let J := IntrinsicFixedProfileSecondMap.vectorLoad data Z F n hn s
  let E := fun i => c.coordinateCovectorGradient data i q
  have nonzero := (c.volumeDensity_pos data hx).ne'
  have pp (i k : SpatialIndex) : 4*W q*A q (E i) (E k)=T i k := by
    have h := c.original_weighted_principal_eq_join_jet data Z F n hn hx hf i k
    simp only [hg,inv_one] at h
    have basisPair : tensorPairing T (fun r => (1:CovariantTensor) r i) (fun r => (1:CovariantTensor) r k)=T i k := by
      simp [tensorPairing,Matrix.one_apply,mul_ite]
    change c.volumeDensity data x*(4*W q)*A q (E i) (E k)=c.volumeDensity data x*_ at h
    rw [mul_assoc] at h
    exact mul_left_cancel₀ nonzero (h.trans (congrArg (c.volumeDensity data x*·) basisPair))
  have drift (i : SpatialIndex) : data.metric.inner q (J q) (E i)=vectorLoad 1 (c.tensorInCoordinates data x) n hn s j i := by
    have h := c.original_weighted_drift_eq_join_jet data Z F n s hn hx hf i
    simp only [hg,inv_one] at h
    exact mul_left_cancel₀ nonzero h
  have gZ : data.gradient Z q=∑ i, ξ i • E i := gradient_in_covectors c data Z x hx hz
  have gV : data.gradient V q=∑ i, v i • E i := gradient_in_covectors c data V x hx hv
  have sym (i k : SpatialIndex) : T i k=T k i := by
    simp [T,weightedTensor,Matrix.one_apply,Matrix.vecMulVec_apply,mul_comm,eq_comm]
  change 4*W q*A q (data.gradient Z q) (data.gradient V q)+data.metric.inner q (J q) (data.gradient V q)=
    tensorPairing T v ξ+_
  rw [gZ,gV]
  congr 1
  · simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,tensorPairing]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [sym i k,←pp k i]
    ring
  · simp only [map_sum,map_smul,smul_eq_mul,drift,dotProduct]

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.physical_flux_in_chart
#print axioms JSPPenrose.FixedProfileJet.physical_flux_in_normal_chart
