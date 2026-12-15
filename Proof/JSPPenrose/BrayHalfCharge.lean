import JSPPenrose.BrayHalfChargePair
import JSPPenrose.BrayHalfHighDatum
import JSPPenrose.BrayHalfEndRise

/-! Exact charge of a smoothed equilibrium potential. -/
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

local instance BrayHalfChargeMeas : MeasurableSpace M := borel M
local instance BrayHalfChargeBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {u : ℕ → M → ℝ} {A V₀ : Set M}


theorem Equilibrium.rise_charge [SigmaCompactSpace M] (hf : Equilibrium D W c q f)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (ho : IsOpen W) (he : EndOfHalf Ω c) (hq : 0 < q) (hW : closure W ⊆ Ω)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    charge D (rise a ∘ f) = minimum D W / normalizer a := by
  obtain ⟨w,hw,hhigh⟩ := hf.high_datum he hq hW
    (show 2 * a ∈ Ioo (0:ℝ) 1 from ⟨mul_pos two_pos ha.1,by linarith only [ha.2]⟩)
  have hz (x) (hx : x ∈ tsupport w) := (hf.rise_lap ho ha x).2 (hhigh x hx)
  have hs := hf.rise_smooth ho ha.1
  rw [charge_pair D hi ho hs (hf.rise_support ha.1) hw hz,green_flat D hi hs hw.smooth (hw.const ho)]
  have hi₀ := hw.lap ho D
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have h₁ := hi₀.smooth.continuous.integrable_of_hasCompactSupport (μ:=D.volume) hi₀.compact
  have h₂ := hi₀.mul_int D ho hf.continuous.continuousOn
  have heq : (fun x => D.laplacian w x * (rise a ∘ f) x) = fun x =>
      (1 - 1 / normalizer a) * D.laplacian w x + D.laplacian w x * f x / normalizer a := by
    ext x
    by_cases hx : x ∈ tsupport w
    · rw [comp_apply,rise_linear ha (hhigh x hx)]
      ring
    simp [image_eq_zero_of_notMem_tsupport (fun ht => hx (laplacian_support D w ht))]
  rw [heq,integral_add (h₁.const_mul _) (h₂.div_const _),integral_const_mul,integral_div,
    integral_lap_flat D hi hw.smooth (hw.const ho),mul_zero,zero_add,← neg_div,hf.flux _ hw]

theorem choose_smoothing {m n : ℝ} (h : m < n) :
    ∃ a ∈ Ioo (0:ℝ) (1/2), m / normalizer a < n := by
  have hl : Tendsto (fun a => m / normalizer a) (𝓝[>] (0:ℝ)) (𝓝 m) := by
    have h₀ := (tendsto_const_nhds (x:=m)).div normalizer_limit one_ne_zero
    rw [div_one] at h₀
    exact h₀
  exact ((eventually_mem_nhdsWithin.and
    ((gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds)).and
    (hl.eventually (gt_mem_nhds h))).exists

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

