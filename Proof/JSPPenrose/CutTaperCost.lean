import JSPPenrose.CutGreen
import JSPPenrose.CutRelativeError
import JSPPenrose.CutTaperGradient
import JSPPenrose.CutTaperLimit

/-! The total variation of the outer transition converges to the induced area of the enclosing cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


namespace Strip

variable (h : Strip d R g U K r) (hε : ε ∈ Ioc (0:ℝ) r)


include h hε

lemma balance :
    (∫ x, speed d g x * speed d (taper R g U ε) x ∂d.volume) =
      (∫ x, taper R g U ε x * d.laplacian g x ∂d.volume) - wallFlux d g := by
  let f := taper R g U ε
  have hf := h.admissible hε
  have hi := mul_speed d hf.unit.1 hf.compact (speed_cont d h.smooth)
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  have hj : Integrable (fun x => f x * d.laplacian g x) d.volume :=
    (hf.unit.1.continuous.mul (lap_cont d h.smooth)).integrable_of_hasCompactSupport
      hf.compact.mul_right
  have hG := hf.green e d h.smooth
  have he : d.scalarGreenIntegrand g f = fun x =>
      f x * d.laplacian g x - speed d g x * speed d f x := by
    funext x
    rw [SmoothInitialData.scalarGreenIntegrand,h.direction hε,neg_add_eq_sub]
  change (∫ x, d.scalarGreenIntegrand g f x ∂d.volume) = _ at hG
  rw [he,integral_sub hj hi] at hG
  rw [← hG]
  exact (sub_sub_cancel _ _).symm

lemma error_bound {δ : ℝ}
    (hu : ∀ x : X, speed d (taper R g U ε) x ≠ 0 → |speed d g x - 1| < δ) :
    |total d (taper R g U ε) -
      (∫ x, speed d g x * speed d (taper R g U ε) x ∂d.volume)| ≤
        δ * total d (taper R g U ε) := by
  let f := taper R g U ε
  have hf := h.admissible hε
  have hi := int_speed d hf.unit.1 hf.compact
  have hj := mul_speed d hf.unit.1 hf.compact (speed_cont d h.smooth)
  rw [total,← integral_sub hi hj,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi.sub hj).abs (hi.const_mul δ) ?_)
  intro x
  change |speed d f x - speed d g x * speed d f x| ≤ δ * speed d f x
  by_cases hz : speed d f x = 0
  · simp [hz]
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ speed d f x from d.tangentNorm_nonneg _ _),
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hu x hz).le (d.tangentNorm_nonneg _ _)

omit hε in
lemma cost (hκ : ∀ n, κ n ∈ Ioc (0:ℝ) r) (ht : Tendsto κ atTop (𝓝 0)) :
    Tendsto (fun n => total d (taper R g U (κ n))) atTop (𝓝 (C.realArea d)) := by
  let P := fun n => ∫ x, speed d g x * speed d (taper R g U (κ n)) x ∂d.volume
  have hp : Tendsto P atTop (𝓝 (C.realArea d)) := by
    rw [← h.read,readFlux_eq d R h.smooth]
    exact ((h.probe hκ ht (lap_cont d h.smooth)).sub_const (wallFlux d g)).congr'
      (Eventually.of_forall fun n => (h.balance (hκ n)).symm)
  apply relative_limit hp
  intro δ hδ
  have he : Tendsto κ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => (hκ n).1⟩
  exact (he.eventually (h.uniform hδ)).mono fun n hn => h.error_bound (hκ n) hn

end Strip


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
