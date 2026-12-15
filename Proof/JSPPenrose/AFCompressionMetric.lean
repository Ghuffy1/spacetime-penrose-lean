module

public import JSPPenrose.AsymptoticLimits
public import JSPPenrose.CompactDivergence

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd
open Filter Set Matrix Manifold
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- In end coordinates the norm of the inverse coordinate differential of an arbitrary
vector is squeezed by Euclidean squared norms uniformly in its direction. -/
theorem compression_metric_near_euclidean (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (h : e.HasRequiredDecay data) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x in cocompact SpatialPoint, ∀ v : SpatialPoint,
      (1-δ)*‖v‖^2 ≤ data.metric.inner (e.chart.symm x) (e.inverseDifferential x v) (e.inverseDifferential x v) ∧
      data.metric.inner (e.chart.symm x) (e.inverseDifferential x v) (e.inverseDifferential x v) ≤ (1+δ)*‖v‖^2 := by
  have hsmall := (Metric.tendsto_nhds.mp (e.metricInCoordinates_tendsto_one data h)) (δ/9) (by positivity)
  filter_upwards [hsmall] with x hx
  rw [dist_eq_norm] at hx
  intro v
  let g := e.metricInCoordinates data x
  let Q := data.metric.inner (e.chart.symm x) (e.inverseDifferential x v) (e.inverseDifferential x v)
  have hQ : Q = ∑ i : SpatialIndex, ∑ j : SpatialIndex, v i*v j*g i j := by
    have he : v = ∑ i : SpatialIndex, v i • spatialDirection i := by
      ext i; simp [spatialDirection,Finset.sum_apply,Pi.single_apply]
    change data.metric.inner _ (e.inverseDifferential x v) (e.inverseDifferential x v) = _
    conv_lhs => rw [he]
    simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp [g,metricInCoordinates,SmoothCoordinateChart.metricInCoordinates]; ring_nf; rfl
  have hI : (∑ i : SpatialIndex, ∑ j : SpatialIndex, v i * v j*(1:CovariantTensor) i j) = ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Matrix.one_apply, mul_ite, Finset.sum_ite_eq, sq]
  have hdiff : Q-‖v‖^2 = ∑ i : SpatialIndex, ∑ j : SpatialIndex, v i*v j*(g-1) i j := by
    rw [hQ,←hI]
    simp only [Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have hnorm : |Q-‖v‖^2| ≤ 9 * (δ/9*‖v‖^2) := by
    rw [hdiff,←Real.norm_eq_abs]
    calc
      _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex, (δ/9*‖v‖^2) := by
        apply norm_sum_le_of_le
        intro i _
        apply norm_sum_le_of_le
        intro j _
        rw [norm_mul,norm_mul]
        have hv := mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v j) (norm_nonneg _) (norm_nonneg _)
        have hg := (Matrix.norm_apply_le_norm (g-1) (i := i) (j := j)).trans hx.le
        nlinarith only [mul_le_mul hv hg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ = _ := by simp; ring
  change _ ≤ Q ∧ Q ≤ _
  constructor <;> nlinarith only [(abs_le.mp hnorm).1,(abs_le.mp hnorm).2]

end JSPPenrose.AsymptoticEnd