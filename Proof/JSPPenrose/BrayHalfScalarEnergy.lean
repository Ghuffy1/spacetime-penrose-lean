import JSPPenrose.BrayHalfWeightedEnergy

/-! Conformal covariance of the quadratic form of the three-dimensional
conformal Laplacian, with its end flux. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfScalarEnergyMeas : MeasurableSpace M := borel M
local instance BrayHalfScalarEnergyBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


def density (D : SmoothInitialData M) (w : M → ℝ) (x : M) :=
  speed D w x ^ 2 + D.scalarCurvature x * w x ^ 2 / 8

def scalarEnergy (D : SmoothInitialData M) (w : M → ℝ) :=
  ∫ x, density D w x ∂D.volume

omit [T2Space M] in
theorem density_conformal (D : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U) (hp : ∀ x, 0 < U x)
    (w : M → ℝ) (x : M) :
    U x ^ 6 * density (D.conformal U hu hp) w x =
      (U x ^ 2 * speed D w x ^ 2 - D.laplacian U x * (U x * w x * w x)) +
      D.scalarCurvature x * (U x * w x)^2 / 8 := by
  rw [density,conformal_speed,D.conformal_scalarCurvature]
  field_simp [(hp x).ne']
  ring

omit [T2Space M] in
theorem SuperharmonicFactor.mul_bound (h : SuperharmonicFactor D Ω U) (hw : Datum Ω w) :
    ∃ C > (0:ℝ), ∀ x, |U x * w x| ≤ C := by
  obtain ⟨K,hK,h₁⟩ := h.limit 1 zero_lt_one
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  obtain ⟨C,hC,h₂⟩ := hw.bounded
  have hp : 0 < max 2 B := two_pos.trans_le (le_max_left _ _)
  refine ⟨max 2 B * C,mul_pos hp hC,fun x => ?_⟩
  by_cases hx : x ∈ Ω
  · have hl : |U x| ≤ max 2 B := by
      by_cases hs : x ∈ K
      · simpa [Real.norm_eq_abs] using (hB x hs).trans (le_max_right 2 B)
      rw [abs_of_pos (h.positive _)]
      linarith only [h₁ _ (subset_closure hx) hs,le_max_left (2:ℝ) B]
    rw [abs_mul]
    exact mul_le_mul hl (h₂ x) (abs_nonneg _) hp.le
  rw [hw.zero _ hx,mul_zero,abs_zero]
  exact (mul_pos hp hC).le

theorem SuperharmonicFactor.scalar_int (h : SuperharmonicFactor D Ω U) (hw : Datum Ω w)
    (hR : Integrable D.scalarCurvature D.volume) :
    Integrable (fun x => D.scalarCurvature x * (U x * w x)^2 / 8) D.volume := by
  obtain ⟨C,hC,hb⟩ := h.mul_bound hw
  apply Integrable.div_const
  apply (hR.norm.mul_const (C ^ 2)).mono'
  · exact hR.aestronglyMeasurable.mul
      ((h.smooth.continuous.mul hw.smooth.continuous).pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul,norm_pow,Real.norm_eq_abs (U x * w x)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb x) _) (norm_nonneg _)

theorem SuperharmonicFactor.energy [SigmaCompactSpace M] (h : SuperharmonicFactor D Ω U)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (ho : IsOpen Ω)
    (hw : Datum Ω w) (hR : Integrable D.scalarCurvature D.volume) :
    scalarEnergy (D.conformal U h.smooth h.positive) w =
      weightedEnergy D U w + ∫ x, D.scalarCurvature x * (U x * w x)^2 / 8 ∂D.volume := by
  rw [scalarEnergy,integral_conformal D _ _ hi]
  simp_rw [density_conformal]
  exact integral_add (h.weighted_int ho hw) (h.scalar_int hw hR)

theorem SuperharmonicFactor.bound [SigmaCompactSpace M] (h : SuperharmonicFactor D Ω U)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (ho : IsOpen Ω)
    (hw : Datum Ω w) (hd : Disjoint (tsupport w) K)
    (hR : Integrable D.scalarCurvature D.volume) (hp : ∀ x, 0 ≤ D.scalarCurvature x) :
    dirichlet D Ω K - charge D U ≤ scalarEnergy (D.conformal U h.smooth h.positive) w := by
  rw [h.energy hi ho hw hR]
  exact (h.lower_bound hi ho hw hd).trans (le_add_of_nonneg_right (integral_nonneg
    fun x => div_nonneg (mul_nonneg (hp x) (sq_nonneg _)) (by norm_num)))

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

