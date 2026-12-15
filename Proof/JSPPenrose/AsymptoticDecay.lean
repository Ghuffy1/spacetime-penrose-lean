module

public import JSPPenrose.GlobalInitialData
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Differentiated asymptotic decay on the Euclidean end.
The norm bounds apply to the actual coordinate metric and tensor pulled back
from the intrinsic initial data. The original hypotheses also require
integrable constraints. Later modules derive the ADM energy and momentum limits.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

def TensorDecay (order : ℕ) (rate : ℝ) (field : TensorField) : Prop :=
  ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
    ∀ derivativeOrder ≤ order, ∀ x : SpatialPoint, radius < ‖x‖ →
      ‖iteratedFDeriv ℝ derivativeOrder field x‖ ≤
        constant * ‖x‖ ^ (-(rate + (derivativeOrder : ℝ)))

theorem tensorDecay_mono_order {field : TensorField} {rate : ℝ} {first second : ℕ}
    (horder : first ≤ second) (hdecay : TensorDecay second rate field) :
    TensorDecay first rate field := by
  obtain ⟨constant, hc, radius, hr, hbound⟩ := hdecay
  exact ⟨constant, hc, radius, hr, fun n hn x hx => hbound n (hn.trans horder) x hx⟩

theorem tensorDecay_zero (order : ℕ) (rate : ℝ) :
    TensorDecay order rate zeroTensorField := by
  refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
  intro n hn x hx
  change ‖iteratedFDeriv ℝ n (0 : TensorField) x‖ ≤ _
  simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, one_mul]
  exact Real.rpow_nonneg (norm_nonneg _) _

theorem tensorDecay_value_bound {order : ℕ} {rate : ℝ} {field : TensorField}
    (hdecay : TensorDecay order rate field) :
    ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
      ∀ x : SpatialPoint, radius < ‖x‖ → ‖field x‖ ≤ constant * ‖x‖ ^ (-rate) := by
  obtain ⟨constant, hc, radius, hr, hbound⟩ := hdecay
  refine ⟨constant, hc, radius, hr, ?_⟩
  intro x hx
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
    hbound 0 (Nat.zero_le order) x hx

theorem tensorDecay_neg {order : ℕ} {rate : ℝ} {field : TensorField}
    (hdecay : TensorDecay order rate field) : TensorDecay order rate (-field) := by
  obtain ⟨constant, hc, radius, hr, hbound⟩ := hdecay
  refine ⟨constant, hc, radius, hr, ?_⟩
  intro n hn x hx
  simpa only [iteratedFDeriv_neg_apply, norm_neg] using hbound n hn x hx

theorem tensorDecay_neg_iff (order : ℕ) (rate : ℝ) (field : TensorField) :
    TensorDecay order rate (-field) ↔ TensorDecay order rate field := by
  constructor
  · intro h
    simpa only [neg_neg] using tensorDecay_neg h
  · exact tensorDecay_neg

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def AsymptoticEnd.HasRequiredDecay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) : Prop :=
  ∃ rate > (1 / 2 : ℝ),
    TensorDecay 2 rate (fun x => endChart.metricInCoordinates data x - 1) ∧
    TensorDecay 1 (rate + 1) (endChart.tensorInCoordinates data)

theorem AsymptoticEnd.hasRequiredDecay_timeReverse (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) :
    endChart.HasRequiredDecay data.timeReverse ↔ endChart.HasRequiredDecay data := by
  simp only [AsymptoticEnd.HasRequiredDecay, AsymptoticEnd.metricInCoordinates_timeReverse,
    AsymptoticEnd.tensorInCoordinates_timeReverse, tensorDecay_neg_iff]

end

end JSPPenrose
