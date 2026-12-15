import JSPPenrose.TwistGauge
import JSPPenrose.TwistDominated

/-! A compact flux comparison, with the inner cutoff removed and a gradient correction at infinity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

variable {η : X → ℝ} {a : ℝ}

variable {K : Set X} {b : ℝ} {g : X → ℝ}

structure Tail (R : Potentials d) (K : Set X) where
  cutoff : X → ℝ
  fn : X → ℝ
  majorant : X → ℝ
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff
  gauge : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fn
  support : HasCompactSupport cutoff
  range : ∀ x, cutoff x ∈ Icc (0:ℝ) 1
  onSet : ∀ x ∈ K, cutoff x = 1
  inner : ∀ x, R.N x ≤ 1/2 → mvfderiv (I := 𝓡∂ 3) cutoff x = 0
  away : ∀ x, R.N x ≤ 1/2 → d.gradient fn x = 0
  finite : Integrable majorant d.volume
  bound : ∀ x, |outer R cutoff x - correction R cutoff fn x| ≤ majorant x

structure Conditions (R : Potentials d) extends Equations R where
  positive : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x
  boundary : ∀ x ∉ (𝓡∂ 3).interior X, R.N x = 0
  localBound : LocallyIntegrable (defect R) d.volume

namespace Tail
variable (T : Tail R K) (D : Conditions R) (e : AsymptoticEnd X)

lemma inner_support {f : X → ℝ} (hf : ∀ y, T.cutoff y = 0 → f y = 0) :
    HasCompactSupport f :=
  T.support.of_isClosed_subset (isClosed_tsupport _) (support_of_zero hf)

include e D
lemma corrected (ha : 0 < a) (hh : a < 1/4) :
    ∃ G : X → ℝ, Integrable G d.volume ∧ (∫ x, G x ∂d.volume) = 0 ∧
      ∀ x, G x = positivePart R T.cutoff a x + error R T.cutoff a x +
        (outer R T.cutoff x - correction R T.cutoff T.fn x) := by
  have hn (x) (hx : x ∈ (𝓡∂ 3).boundary X) : R.N x < a := by
    rw [D.boundary x (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).mp hx)]
    exact ha
  obtain ⟨hi,he⟩ := compact_green d e (current_reg R) (weight_reg R T.smooth ha)
    (T.inner_support fun y hy => by simp [weight,hy])
    (fun y hy => by simp [weight,(inverse_zero ha (hn y hy)).self_of_nhds])
  have hg : Regular (d.gradient T.fn) := fun y => d.gradient_smooth (T.gauge y)
  obtain ⟨hj,hf⟩ := compact_green d e (flux_reg R hg)
    (T.smooth.mul ((rise_smooth a).contMDiff.comp R.regular))
    (T.inner_support fun y hy => by simp [hy])
    (fun y hy => by simp [(rise_zero ha (hn y hy)).self_of_nhds])
  have hs : 2*a ≤ 1/2 := by linarith
  rw [correction_eq D.toEquations T.gauge D.boundary ha (fun y h => T.away y (h.trans hs))]
    at hj hf
  refine ⟨_,hi.sub hj,?_,?_⟩
  · simp only [Pi.sub_apply]
    rw [integral_sub hi hj,he,hf,sub_zero]
  intro x
  rw [Pi.sub_apply,split R T.smooth ha (fun y h => T.inner y (h.trans hs)),add_sub_assoc]

theorem comparison (hg : Integrable g d.volume)
    (hb : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x, g x ≤ positivePart R T.cutoff a x) :
    (∫ x, g x ∂d.volume) ≤ ∫ x, T.majorant x ∂d.volume := by
  obtain ⟨hi,he⟩ := remove R T.smooth.continuous T.range D.localBound T.support
  have ht := tendsto_const_nhds (x := ∫ x, g x ∂d.volume) |>.add he
  rw [add_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < 1/4 by norm_num)),hb] with a ha hh hk
  obtain ⟨G,hG,h0,hg'⟩ := T.corrected D e ha hh
  have hm : g + error R T.cutoff a ≤ G + T.majorant := by
    intro y
    rw [Pi.add_apply,Pi.add_apply,hg']
    linarith only [hk y,(abs_le.mp (T.bound y)).1]
  have hle := integral_mono (hg.add (hi _ ha)) (hG.add T.finite) hm
  simp only [Pi.add_apply,integral_add hg (hi _ ha),integral_add hG T.finite,h0,zero_add] at hle
  exact hle

end Tail
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
