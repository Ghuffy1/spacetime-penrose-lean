import JSPPenrose.BrayHalfApprox
import JSPPenrose.DecayPowers

/-! Decay calculus for one-sided smooth conformal factors. -/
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

local instance BrayHalfDecayMeas : MeasurableSpace M := borel M
local instance BrayHalfDecayBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {g : M → ℝ} {a d e : ℝ}

def Decays (c : SmoothCoordinateChart M) (q a : ℝ) (f : M → ℝ) : Prop :=
  DerivativeDecay 2 q (fun z => f (c.chart.symm z) - a)

omit [T2Space M] in
theorem Decays.limit (hq : 0 < q) (h : Decays c q a f) :
    Tendsto (f ∘ c.chart.symm) (cocompact SpatialPoint) (𝓝 a) := by
  have ht := (DerivativeDecay.tendsto_zero h hq).add_const a
  simpa only [comp_def,sub_add_cancel,zero_add] using ht

omit [T2Space M] in
theorem Decays.gradient (hq : 0 < q) (h : Decays c q a f) :
    ∀ᶠ z in cocompact SpatialPoint, ‖fderiv ℝ (f ∘ c.chart.symm) z‖ ≤ 1 := by
  have ht := (DerivativeDecay.iteratedFDeriv_tendsto_zero h (by decide : 1 ≤ (2:ℕ)) hq).norm
  rw [norm_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with z hz
  change ‖iteratedFDeriv ℝ 1 (fun y => (f ∘ c.chart.symm) y - a) z‖ < 1 at hz
  rw [norm_iteratedFDeriv_one,fderiv_sub_const] at hz
  exact hz.le

omit [T2Space M] in
theorem decays_constant (c : SmoothCoordinateChart M) (q a : ℝ) :
    Decays c q a (fun _ => a) := by
  unfold Decays
  simp only [sub_self]
  exact derivativeDecay_zero 2 q

omit [T2Space M] in
theorem Decays.linear (h : Decays c q a f) (hE : EndOfHalf Ω c)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (d e : ℝ) : Decays c q (e+d*a) (fun x => e+d*f x) := by
  obtain ⟨r,hr⟩ := hE.target
  have hs := DerivativeDecay.const_smul h d r (fun z hz =>
    ((c.scalar_contDiffAt f hf (hr z hz)).sub contDiffAt_const).of_le (by simp))
  have he : (fun z => e + d*f (c.chart.symm z) - (e+d*a)) =
      (fun z => d • (f (c.chart.symm z) - a)) := by ext; simp only [smul_eq_mul]; ring
  unfold Decays
  rwa [he]

omit [T2Space M] in
theorem Decays.add (h : Decays c q a f) (h' : Decays c q d g)
    (hE : EndOfHalf Ω c)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) :
    Decays c q (a+d) (fun x => f x + g x) := by
  obtain ⟨r,hr⟩ := hE.target
  have hs := DerivativeDecay.add h h' r
    (fun z hz => ((c.scalar_contDiffAt f hf (hr z hz)).sub contDiffAt_const).of_le (by simp))
    (fun z hz => ((c.scalar_contDiffAt g hg (hr z hz)).sub contDiffAt_const).of_le (by simp))
  have he : (fun z => f (c.chart.symm z) + g (c.chart.symm z) - (a+d)) =
      (fun z => f (c.chart.symm z) - a) + (fun z => g (c.chart.symm z) - d) := by
    ext
    simp only [Pi.add_apply]
    ring
  unfold Decays
  rwa [he]

omit [T2Space M] in
theorem Decays.weighted_add (h : Decays c q (1-a) f) (h' : Decays c q 1 g)
    (hE : EndOfHalf Ω c) (d : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) :
    Decays c q (1-(a-d)) (fun x => f x + d * g x) := by
  have ht : Decays c q d (fun x => d * g x) := by
    simpa only [zero_add,mul_one] using h'.linear hE hg d 0
  rw [show 1-(a-d) = 1-a+d by ring]
  exact h.add ht hE hf (contMDiff_const.mul hg)
end Diffuse

end JSPPenrose.BrayHalf

