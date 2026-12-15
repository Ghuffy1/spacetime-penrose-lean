import GlobalCutoffPairing
import PhysicalHeightInitialMass
import JSPPenrose.IntrinsicScalarComposition

/-! Identify the actual weak cutoff integrand in a metric-orthonormal chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter Manifold Matrix SmoothCoordinateChart CoupledWarp
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- At an orthonormal chart center the integrated physical work is exactly
the finite-dimensional work in the high-value estimate. Only the germs of
the two actual fields at the center enter this identity. -/
theorem physical_cutoff_in_normal_chart (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (n s δ τ ε size B : ℝ) (hn : 0<n) (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (x : SpatialPoint) (hx : x∈c.chart.target) (hg : c.metricInCoordinates data x=1)
    (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x))
    (hZ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm x)) :
    let q := c.chart.symm x
    let j := joinChartJet (c.metricInCoordinates data) (F ∘ c.chart.symm) (Z ∘ c.chart.symm) x
    let β := fun y => Real.smoothTransition (Z y-B)
    let A := IntrinsicFixedProfileSecondMap.principalTensor data Z F n hn
    let W := IntrinsicFixedProfileSecondMap.conformalWeight data Z F n hn
    let J := IntrinsicFixedProfileSecondMap.vectorLoad data Z F n hn s
    let S := IntrinsicFixedProfileSecondMap.scalarLoad data Z F n hn s δ τ ε size ρ P₀ P₁ penalty
    4*W q*A q (data.gradient Z q) (data.gradient β q) +
      data.metric.inner q (J q) (data.gradient β q) + S q*β q =
      scalarCutoffWork B n hn s δ τ ε size (ρ q) (P₀ q) (P₁ q) penalty (c.tensorInCoordinates data x) j := by
  intro q j β A W J S
  let K := c.tensorInCoordinates data x
  let T := weightedTensor 1 1 n hn j
  let V := vectorLoad 1 K n hn s j
  let ξ := j.2.1
  let E := fun i => c.coordinateCovectorGradient data i q
  let g := fun t => Real.smoothTransition (t-B)
  have dh := hF.mdifferentiableAt (by norm_num)
  have vol := (c.volumeDensity_pos data hx).ne'
  have evec (i : SpatialIndex) : E i=c.coordinateVector i q := by
    dsimp only [E,q]
    rw [c.coordinateCovectorGradient_eq_inverse_sum data hx,hg,inv_one]
    simp [Matrix.one_apply,ite_smul]
  have grad : data.gradient Z q=∑ i, ξ i • E i := by
    rw [c.gradient_eq_coordinates_at data Z hx (hZ.mdifferentiableAt (by norm_num))]
    simp [coordinateGradient,hg,Matrix.one_apply,ite_mul,evec,ξ,j,joinChartJet,q]
  have smooth : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have test : data.gradient β q=deriv g (Z q) • data.gradient Z q :=
    data.gradient_scalar_composition Z g (hZ.mdifferentiableAt (by norm_num))
      (smooth.differentiable (by simp) (Z q))
  have principal (i k : SpatialIndex) : 4*W q*A q (E i) (E k)=T i k := by
    have h := c.original_weighted_principal_eq_join_jet data Z F n hn hx dh i k
    simp only [hg,inv_one] at h
    have basisPair : tensorPairing T (fun r => (1:CovariantTensor) r i)
        (fun r => (1:CovariantTensor) r k)=T i k := by
      simp [tensorPairing,Matrix.one_apply,mul_ite]
    change c.volumeDensity data x*(4*W q)*A q (E i) (E k)=c.volumeDensity data x*_
      at h
    rw [mul_assoc] at h
    exact mul_left_cancel₀ vol (h.trans (congrArg (c.volumeDensity data x*·) basisPair))
  have drift (i : SpatialIndex) : data.metric.inner q (J q) (E i)=V i := by
    have h := c.original_weighted_drift_eq_join_jet data Z F n s hn hx dh i
    simp only [hg,inv_one] at h
    exact mul_left_cancel₀ vol h
  have bulk : S q=scalarLoad 1 K n hn s δ τ ε size (ρ q) (P₀ q) (P₁ q) penalty j := by
    have h := original_chart_scalar_bulk c data F Z n s δ τ ε size hn ρ P₀ P₁ penalty x hx hF hZ
    simp only [canonicalCoordinateBulk,hg,inv_one,Function.comp_apply] at h
    exact mul_left_cancel₀ vol h.symm
  have pp : 4*W q*A q (data.gradient Z q) (data.gradient Z q)=tensorPairing T ξ ξ := by
    rw [grad]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,tensorPairing]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [←principal i k]
    ring
  have dd : data.metric.inner q (J q) (data.gradient Z q)=ξ ⬝ᵥ V := by
    rw [grad]
    simp only [map_sum,map_smul,smul_eq_mul,drift,dotProduct]
  change _=deriv g (Z q)*(tensorPairing T ξ ξ+ξ ⬝ᵥ V)+g (Z q)*_
  rw [test,bulk]
  simp only [map_smul,smul_eq_mul]
  rw [←pp,←dd]
  change 4*W q*(deriv g (Z q)*_)+deriv g (Z q)*_+_*g (Z q)=_
  ring

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.physical_cutoff_in_normal_chart
