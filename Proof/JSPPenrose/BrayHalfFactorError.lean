import JSPPenrose.BrayHalfFactorTrim

/-! Kinetic energy after multiplication by a truncated conformal factor. -/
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

local instance BrayHalfFactorErrorMeas : MeasurableSpace M := borel M
local instance BrayHalfFactorErrorBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


def error (D : SmoothInitialData M) (U w : M → ℝ) (t : ℝ) (x : M) :=
  2 * stop t (U x) * (weight t (U x) - 1) * w x * pairing D U w x

theorem SuperharmonicFactor.kinetic (h : SuperharmonicFactor D Ω U)
    (hw : Datum Ω w) (ht : 0 < t) (x : M) :
    speed D (fun y => stop t (U y) * w y) x ^ 2 ≤
      U x ^ 2 * speed D w x ^ 2 +
      pairing D U (fun y => stop t (U y) * w y * w y) x +
      error D U w t x := by
  let T := fun y => stop t (U y)
  let f := fun y => T y * w y
  have hT : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ T := (stop_smooth t).contMDiff.comp h.smooth
  have hf := h.datum hw ht
  have h₁ : pairing D f w x = T x * speed D w x ^ 2 +
      w x * (weight t (U x) * pairing D U w x) := by
    rw [pairing_symm D f,show f = fun y => T y * w y from rfl,
      pair_mul D w hT hw.smooth,pairing_self,pairing_symm D U]
    exact congrArg (T x * speed D w x ^ 2 + ·) (congrArg (w x * ·) (pair_stop D w h.smooth t x))
  have h₂ : pairing D U f x = T x * pairing D U w x +
      w x * (weight t (U x) * speed D U x ^ 2) := by
    rw [show f = fun y => T y * w y from rfl,pair_mul D U hT hw.smooth,← pairing_self]
    exact congrArg (T x * pairing D U w x + ·) (congrArg (w x * ·) (pair_stop D U h.smooth t x))
  have h₃ : pairing D f T x = weight t (U x) * pairing D U f x := by
    rw [pairing_symm D U]
    exact pair_stop D f h.smooth t x
  change speed D f x ^ 2 ≤ U x ^ 2 * speed D w x ^ 2 +
    pairing D U (fun y => f y * w y) x + error D U w t x
  rw [← pairing_self D f,show pairing D f f x = T x * pairing D f w x + w x * pairing D f T x
      from pair_mul D f hT hw.smooth x,pair_mul D U hf.smooth hw.smooth,h₁,h₃,h₂]
  have h₄ : T x ^ 2 * speed D w x ^ 2 ≤ U x ^ 2 * speed D w x ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans (stop_bounds ht (h.lower x)).1) (stop_bounds ht (h.lower x)).2 2)
      (sq_nonneg _)
  have h₅ := weight_bounds t (U x)
  have h₆ := mul_nonneg (mul_nonneg h₅.1 (sub_nonneg.mpr h₅.2))
    (mul_nonneg (sq_nonneg (w x)) (sq_nonneg (speed D U x)))
  unfold error T
  unfold T at h₄
  linarith only [h₄,h₆]

omit [T2Space M] in
theorem SuperharmonicFactor.error_cont (h : SuperharmonicFactor D Ω U) (hw : Datum Ω w) (t : ℝ) :
    Continuous (error D U w t) := by
  have hc : Continuous (fun x => weight t (U x)) :=
    (slope_contDiff t t).continuous.comp (h.smooth.continuous.sub continuous_const)
  exact (((continuous_const.mul ((stop_smooth t).continuous.comp h.smooth.continuous)).mul
    (hc.sub continuous_const)).mul hw.smooth.continuous).mul
    (pairing_continuous D h.smooth hw.smooth)

theorem SuperharmonicFactor.error_int (h : SuperharmonicFactor D Ω U) (ho : IsOpen Ω)
    (hw : Datum Ω w) (t : ℝ) : Integrable (error D U w t) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  exact (h.error_cont hw t).integrable_of_hasCompactSupport (hw.pair_compact ho D U).mul_left

theorem SuperharmonicFactor.error_limit (h : SuperharmonicFactor D Ω U)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (ho : IsOpen Ω) (hw : Datum Ω w) :
    Tendsto (fun t => ∫ x, error D U w t x ∂D.volume) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  let b (x) := 2 * U x * |w x| * |pairing D U w x|
  have hb : Integrable b D.volume := by
    have hc : Continuous b := ((continuous_const.mul h.smooth.continuous).mul hw.smooth.continuous.abs).mul
      (pairing_continuous D h.smooth hw.smooth).abs
    exact hc.integrable_of_hasCompactSupport (hw.pair_compact ho D U).abs.mul_left
  have he := h.error_cont hw
  suffices Tendsto (fun t => ∫ x, error D U w t x ∂D.volume) (𝓝[>] (0:ℝ))
      (𝓝 (∫ _ : M, (0:ℝ) ∂D.volume)) from by simpa using this
  apply tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun t => (he t).aestronglyMeasurable) _ hb
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    rcases (h.lower x).eq_or_lt with hx|hx
    · have hm : IsLocalMin U x := Eventually.of_forall (fun y => hx.ge.trans (h.lower y))
      have hz := SmoothInitialData.mvfderiv_eq_zero_at_interior_minimum U
        (h.smooth.mdifferentiable (by simp) x) (hi x) hm
      have hz' : D.gradient U x = 0 := (D.gradient_eq_zero_iff _ _).mpr hz
      exact Eventually.of_forall fun t => by simp [error,pairing,hz']
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (sub_pos.mpr hx)))] with t ht ht'
    have hp : weight t (U x) = 1 :=
      slope_one_of_add_le (show 0 < t from ht) (by linarith only [le_of_lt ht'])
    simp [error,hp]
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Eventually.of_forall fun x => by
    have hs := stop_bounds (show 0 < t from ht) (h.lower x)
    have hp := weight_bounds t (U x)
    unfold b error
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos two_pos,
      abs_of_nonneg (zero_le_one.trans hs.1),abs_of_nonpos (sub_nonpos.mpr hp.2)]
    have h₁ := mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0:ℝ) ≤ 2)
    have h₂ := mul_le_of_le_one_right
      (show 0 ≤ 2 * stop t (U x) from mul_nonneg (by norm_num) (zero_le_one.trans hs.1))
      (show -(weight t (U x) - 1) ≤ 1 by linarith only [hp.1])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h₂.trans h₁) (abs_nonneg _)) (abs_nonneg _)

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

