import JSPPenrose.BrayHalfFactorBalance
import JSPPenrose.BrayHalfFactorError

/-! The exterior Dirichlet infimum controls the weighted kinetic energy and source. -/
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

local instance BrayHalfWeightedEnergyMeas : MeasurableSpace M := borel M
local instance BrayHalfWeightedEnergyBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


def weightedEnergy (D : SmoothInitialData M) (U w : M → ℝ) :=
  ∫ x, U x ^ 2 * speed D w x ^ 2 - D.laplacian U x * (U x * w x * w x) ∂D.volume

theorem SuperharmonicFactor.weighted_int (h : SuperharmonicFactor D Ω U)
    (ho : IsOpen Ω) (hw : Datum Ω w) :
    Integrable (fun x => U x ^ 2 * speed D w x ^ 2 -
      D.laplacian U x * (U x * w x * w x)) D.volume :=
  (hw.square_int ho D (h.smooth.continuous.pow 2)).sub
    (h.lap_int ((h.smooth.continuous.mul hw.smooth.continuous).mul hw.smooth.continuous))

theorem SuperharmonicFactor.comparison [SigmaCompactSpace M] (h : SuperharmonicFactor D Ω U)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (ho : IsOpen Ω) (hw : Datum Ω w) (ht : 0 < t) :
    energy D (fun x => stop t (U x) * w x) ≤
      weightedEnergy D U w + charge D U + ∫ x, error D U w t x ∂D.volume := by
  let v := fun x => stop t (U x) * w x
  have hv : Datum Ω v := h.datum hw ht
  have h₁ : Integrable (fun x => U x ^ 2 * speed D w x ^ 2) D.volume := hw.square_int ho D (h.smooth.continuous.pow 2)
  have h₂ := (hv.mul hw).pair_int ho D h.smooth
  have h₃ := h.error_int ho hw t
  have hc := integral_mono (show Integrable (fun x => speed D v x ^ 2) D.volume from hv.finite ho D)
    ((h₁.add h₂).add h₃) (h.kinetic hw ht)
  have h₄ := h.lap_int ((hv.mul hw).smooth.continuous)
  have h₅ : Integrable (fun x => D.laplacian U x * (U x * w x * w x)) D.volume := h.lap_int ((h.smooth.continuous.mul hw.smooth.continuous).mul hw.smooth.continuous)
  have he : (∫ x, D.laplacian U x * (U x * w x * w x) ∂D.volume) ≤
      ∫ x, D.laplacian U x * (v x * w x) ∂D.volume := by
    apply integral_mono h₅ h₄
    intro x
    apply mul_le_mul_of_nonpos_left _ (h.sign x)
    unfold v
    rw [mul_assoc,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (stop_bounds ht (h.lower x)).2 (sq_nonneg _)
  rw [integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,h.balance hi ho (hv.mul hw)] at hc
  rw [weightedEnergy,integral_sub h₁ h₅]
  change (∫ x, speed D v x ^ 2 ∂D.volume) ≤ _
  linarith only [hc,he]

theorem SuperharmonicFactor.lower_bound [SigmaCompactSpace M] (h : SuperharmonicFactor D Ω U)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (ho : IsOpen Ω) (hw : Datum Ω w) (hd : Disjoint (tsupport w) K) :
    dirichlet D Ω K - charge D U ≤ weightedEnergy D U w := by
  rw [sub_le_iff_le_add]
  simpa using ge_of_tendsto
    ((h.error_limit hi ho hw).const_add (weightedEnergy D U w + charge D U))
    ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t ht =>
      ((h.datum hw (show 0 < t from ht)).relaxed ho
        (hd.mono_left tsupport_mul_subset_right) D).trans (h.comparison hi ho hw ht))

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

