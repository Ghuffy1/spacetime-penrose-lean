import JSPPenrose.JetInvariance

/-! Identifying the translated test average with an integral of a smooth kernel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


variable {B : E → E →L[ℝ] F →L[ℝ] F} {a : E} (T : Transport B a)
  {f : E → F} {x y v : E} {t : ℝ}

variable {b : E → ℝ} {p : C(K,E)} {S : (E → F) → ℝ} (A : Action p S)
    {Ω : Set E} {c : F}
open scoped Instances

def weighted (T : Transport B a) (b : E → ℝ) (f : E → F) (z : E × E) :=
  b z.1 • slide T z.1 f z.2

def spread (T : Transport B a) (b : E → ℝ) (f : E → F) (z : E × E) :=
  b (z.2-z.1) • T.W (z.1,z.2-z.1) (f z.1)

lemma slide_smooth (v : E) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (slide T v f) := by
  unfold slide
  have hw := T.reg
  fun_prop

lemma weighted_smooth (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (weighted T b f) := by
  unfold weighted slide
  have hw := T.reg
  fun_prop

lemma spread_smooth (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spread T b f) := by
  unfold spread
  have hw := T.reg
  fun_prop

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma spread_integral (b : E → ℝ) (f : E → F) (z : E) :
    (∫ v, weighted T b f (v,z)) = ∫ y, spread T b f (y,z) := by
  rw [← integral_sub_left_eq_self (fun v => weighted T b f (v,z)) volume z]
  simp only [weighted,slide,spread,sub_sub_cancel]

include A in
omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma average_same (hB : ContDiff ℝ ∞ B) (hS : Equation B Ω S)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hx : tsupport f ⊆ ball a T.r)
    (hi : (∫ v, b v) = 1)
    (hv : tsupport b ⊆ ball (0:E) T.r)
    (hp : ∀ v ∈ tsupport b, ∀ x ∈ tsupport f, ∀ s ∈ Icc (0:ℝ) 1, x + s • v ∈ Ω) :
    (∫ v, S (fun z => weighted T b f (v,z))) = S f := by
  have he : (fun v => S (fun z => weighted T b f (v,z))) = fun v => b v * S f := by
    funext v
    rw [show (fun z => weighted T b f (v,z)) = (fun z => b v • slide T v f z) from rfl,
      A.smul _ (slide_smooth T v hf)]
    by_cases h : v ∈ tsupport b
    · rw [invariant T A hB hS hf hc hx (hv h) (hp v h)]
    · simp [image_eq_zero_of_notMem_tsupport h]
  rw [he,integral_mul_const,hi,one_mul]

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
