module

public import ProfileEstimates.HomotopyInteriorHeight
public import InteriorTraceDecay

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Set Matrix Manifold FixedProfileJet SmoothCoordinateChart
open scoped Manifold ContDiff Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The initial tensor at homotopy index zero is the original tensor. -/
theorem tensor_path_zero (data : SmoothInitialData M) : ProfileHomotopy.dataAt data 0 = data := by
  cases data with
  | mk g K sy sm cb =>
    simp [ProfileHomotopy.dataAt, SmoothInitialData.affineSecondFundamental]
    funext x
    ext v w
    change K x v w + 0 * g.inner x v w = K x v w
    ring

/-- The tensor scaling along the homotopy can be absorbed into the coefficient
of the first trace equation without changing its solutions. -/
theorem first_trace_on_tensor_path (D : Set M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (t a scale τ : ℝ) (hs : 0 < scale)
    (h : SolvesFirstTrace D (ProfileHomotopy.dataAt data t) F Z a scale τ hs) :
    SolvesFirstTrace D data F Z (a * ProfileHomotopy.tensorFactor t) scale τ hs := by
  intro c y hy hD
  obtain ⟨hf,he⟩ := h c y hy hD
  refine ⟨hf,?_⟩
  rw [coordinate_tensor_of_homotopy] at he
  have hmetric : c.metricInCoordinates (ProfileHomotopy.dataAt data t) = c.metricInCoordinates data := rfl
  have hjet : chartFirstJet c (ProfileHomotopy.dataAt data t) F Z = chartFirstJet c data F Z := rfl
  simpa only [hmetric,hjet,smul_smul] using he

theorem trace_bounds_on_tensor_path (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (t scale floor ceiling M₀ G ν V h e τ : ℝ) (hs : 0 < scale) (z f : SpatialPoint → ℝ) (y : SpatialPoint)
    (hb : interiorTraceBoundsAt c data scale floor ceiling M₀ G ν V h e τ hs z f y) :
    interiorTraceBoundsAt c (ProfileHomotopy.dataAt data t) scale floor ceiling M₀ G ν V h e τ hs z f y := by
  obtain ⟨hm,hg,hg',hν,hv,hfl,hce,hK,hcap,hΓ,hR⟩ := hb
  refine ⟨hm,hg,hg',hν,hv,hfl,hce,?_,hcap,hΓ,hR⟩
  intro i j
  rw [coordinate_tensor_of_homotopy]
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg t)]
  exact (mul_le_mul_of_nonneg_right (ProfileHomotopy.tensorFactor_le_one t) (abs_nonneg _)).trans
    (by simpa only [one_mul] using hK i j)

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.first_trace_on_tensor_path
#print axioms JSPPenrose.FixedAxisFreezing.trace_bounds_on_tensor_path

