import JSPPenrose.SegmentSupport

/-! Smooth compactly supported scalar sources, their affine moments and the density coupling two sources. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

structure Source where
  fn : E → ℝ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn

instance : CoeFun Source (fun _ => E → ℝ) := ⟨Source.fn⟩

variable (f g : Source)

def Source.total : ℝ := ∫ x, f x

def Source.moment (i : I) : ℝ := ∫ x, x i * f x

theorem Source.integrable : Integrable f.fn :=
  f.smooth.continuous.integrable_of_hasCompactSupport f.compact

theorem Source.test_integrable {a : E → ℝ} (ha : Continuous a) :
    Integrable (fun x => a x * f x) :=
  (ha.mul f.smooth.continuous).integrable_of_hasCompactSupport f.compact.mul_left

def Source.joint : Density where
  fn p := f p.1 * g p.2
  smooth := (f.smooth.comp contDiff_fst).mul (g.smooth.comp contDiff_snd)
  compact := by
    refine HasCompactSupport.intro (K := tsupport f.fn ×ˢ tsupport g.fn)
      (IsCompact.prod f.compact g.compact) ?_
    intro p hp
    by_contra h
    exact hp ⟨subset_tsupport f.fn (left_ne_zero_of_mul h),
      subset_tsupport g.fn (right_ne_zero_of_mul h)⟩

theorem Source.onPairs {K : Set E} (hf : tsupport f.fn ⊆ K) (hg : tsupport g.fn ⊆ K) :
    (f.joint g).OnPairs K := fun _ _ h =>
  ⟨hf (subset_tsupport f.fn (left_ne_zero_of_mul h)),
    hg (subset_tsupport g.fn (right_ne_zero_of_mul h))⟩

theorem Source.start (y : E) : (f.joint g).push 0 y = f.total * g y := by
  rw [Density.push_start]
  change (∫ x, f x * g y) = _
  rw [integral_mul_const]
  rfl

theorem Source.finish (y : E) : (f.joint g).flip.push 0 y = g.total * f y := by
  rw [Density.push_start,mul_comm]
  change (∫ x, f y * g x) = _
  rw [integral_const_mul]
  rfl

def Source.flux (i : I) (y : E) : ℝ := (y i * f.total - f.moment i) * g y

theorem Source.flux_smooth (i : I) : ContDiff ℝ ∞ (f.flux g i) :=
  (((smooth_component i).mul contDiff_const).sub contDiff_const).mul g.smooth

theorem Source.flux_compact (i : I) : HasCompactSupport (f.flux g i) := by
  apply HasCompactSupport.intro (K := tsupport g.fn) g.compact
  intro y hy
  apply mul_eq_zero_of_right
  exact not_ne_iff.mp fun h => hy (subset_tsupport g.fn h)

theorem Source.vel_start (i : I) : ((f.joint g).vel i).push 0 = f.flux g i := by
  funext y
  rw [Density.push_start,flux]
  calc
    _ = ∫ x, (y i * f x - x i * f x) * g y := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [Density.vel,joint]
      ring
    _ = _ := by
      rw [integral_mul_const,integral_sub (f.integrable.const_mul _)
        (f.test_integrable (smooth_component i).continuous),integral_const_mul]
      rfl

end JSPPenrose.RestCorrection
