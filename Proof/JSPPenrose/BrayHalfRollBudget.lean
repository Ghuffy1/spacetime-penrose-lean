import JSPPenrose.BrayHalfRollCap
import JSPPenrose.BrayHalfRollCompare

/-! Scale-uniform comparison close to a fixed point of the seam and
a fixed rescaled time. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rounding
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {a b c d s t r u : ℝ}

open FixedProfileJet.ExhaustionData AMOuter AMOuter.FoldBox CollarCoordinates
open scoped Matrix.Norms.Elementwise
variable {G A : TensorField} {x y : SpatialPoint} {φ : ℝ → ℝ} {i j k : SpatialIndex}
local notation "e₀" => spatialDirection 0
open FixedProfileJet.Exterior

variable {X : Type*} [TopologicalSpace X] {p : X} {U Y : X → SpatialPoint}
  {L : X → CovariantTensor} {P Z T S : X → ℝ} {F : X → State} {δ : ℝ}

theorem budget
    (hu : ContinuousAt U p) (hy : ContinuousAt Y p) (hl : ContinuousAt L p)
    (hp : ContinuousAt P p) (hz : ContinuousAt Z p) (ht : ContinuousAt T p)
    (hs : ContinuousAt S p) (hf : ContinuousAt F p)
    (h₁ : (G (U p)).PosDef) (h₂ : (L p).PosDef) (hG : ContDiffAt ℝ ∞ G (U p))
    (he : Y p = U p) (hr : P p = coordinateScalarCurvature G (U p))
    (hZ : 0 < Z p) (hF : 0 < (F p).1) (hδ : 0 < δ) (hS : S p = 0)
    (hT : 0 ≤ T p) (hn : trace G (U p) < 0) :
    ∀ᶠ q in 𝓝 p, 0 < S q → 0 ≤ T q → U q 0 = S q * T q →
      Y q = retime (roll (S q)) (U q) → ContDiffAt ℝ ∞ G (Y q) →
      (G (Y q)).IsSymm → (G (Y q)).det ≠ 0 →
      ∀ A : TensorField, A =ᶠ[𝓝 (U q)] G ∘ retime (roll (S q)) →
        Comparison (G (U q)) (A (U q)) (L q) (P q) (coordinateScalarCurvature A (U q))
          (Z q) δ (F q) := by
  obtain ⟨K,hK⟩ := cap_exists hT hn
  have hGY : ContDiffAt ℝ ∞ G (Y p) := he.symm ▸ hG
  have hd : (G (Y p)).det ≠ 0 := he.symm ▸ h₁.det_pos.ne'
  have h₀ : P p ≤ capped G K (Y p) (T p) := by
    rw [he,hr,← regular_identity hG h₁.det_pos.ne']
    exact hK
  have hc := comparison_eventually (hG.continuousAt.comp hu)
    (hGY.continuousAt.comp hy) hl hp (cap_cont hGY hd hy ht K) hz hf h₁ h₂
      (congrArg G he) h₀ hZ hF hδ
  have hk : ∀ᶠ q in 𝓝 p, K * S q < 1 :=
    (continuousAt_const.mul hs).eventually (gt_mem_nhds (by simp [hS]))
  have htr : ∀ᶠ q in 𝓝 p, trace G (Y q) < 0 :=
    (trace_cont hGY hd hy).eventually (gt_mem_nhds (show trace G (Y p) < 0 by rwa [he]))
  filter_upwards [hc,hk,htr] with q hq hks hneg
  intro hs' ht' hu' hy' hg hs₁ hd₁ A hA
  change Comparison (G (U q)) (G (Y q)) _ _ _ _ _ _ at hq
  rw [hA.eq_of_nhds,comp_apply,← hy']
  apply hq.increase
  rw [hy'] at hg hs₁ hd₁ hneg ⊢
  exact cap_valid hs' ht' hneg hks.le hu' hg hs₁ hd₁ hA
end JSPPenrose.BrayHalf.Rounding
