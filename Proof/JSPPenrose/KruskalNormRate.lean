import JSPPenrose.KruskalProper
import JSPPenrose.KruskalVariation

/-! Killing-norm differential in null coordinates across the horizons. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Kruskal
open SchwarzschildGraph
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
variable {m l t : ℝ}

open ContinuousLinearMap
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 125000
variable {s : ℝ} {x : Space}

def slope (s : ℝ) := Real.exp (1/(1-s)) / (1-s)^3
def changeNorm (s : ℝ) (x v : Space) := (-(v.1.1 * x.1.2 + x.1.1 * v.1.2)) / slope s

lemma slope_pos (hs : s < 1) : 0 < slope s :=
  div_pos (Real.exp_pos _) (pow_pos (sub_pos.mpr hs) _)

lemma capacity_deriv (hs : s < 1) : HasDerivAt capacity (slope s) s := by
  have h1 := sub_pos.mpr hs
  have h := (hasDerivAt_id' s).const_sub 1
  have hg := (((hasDerivAt_const s (1:ℝ)).div h h1.ne').exp).mul
    ((hasDerivAt_id' s).div h h1.ne')
  have he : capacity =ᶠ[𝓝 s] fun y => Real.exp (1/(1-y)) * (y/(1-y)) :=
    (gt_mem_nhds hs : ∀ᶠ y in 𝓝 s, y < 1).mono fun _ hy => capacity_eq hy
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hg using 1
  simp only [slope,Pi.div_apply]
  field_simp
  ring

lemma change_add (s : ℝ) (x v w : Space) : changeNorm s x (v+w) =
    changeNorm s x v + changeNorm s x w := by
  simp [changeNorm]
  ring

lemma change_smul (s c : ℝ) (x v : Space) : changeNorm s x (c • v) =
    c * changeNorm s x v := by
  simp [changeNorm]
  ring

lemma change_cont (hs : s < 1) (x v : Space) :
    ContinuousAt (fun a : ℝ × Space × Space => changeNorm a.1 a.2.1 a.2.2) (s,x,v) := by
  have hp := sub_pos.mpr hs
  unfold changeNorm slope
  fun_prop (disch := first | positivity | assumption)

lemma product_diff {g : ℝ → Space} {v : Space} (hg : HasDerivAt g v t) :
    HasDerivAt (fun z => product (g z)) (-(v.1.1*(g t).1.2+(g t).1.1*v.1.2)) t := by
  obtain ⟨hu',hv',_⟩ := rates hg
  have hu := (hu'.mul hv').neg
  apply hu.congr_of_eventuallyEq
  exact Eventually.of_forall fun z => neg_mul (g z).1.1 (g z).1.2

lemma norm_rate {g : SpatialPoint → Space} {N : SpatialPoint → ℝ} {p : SpatialPoint}
    (hg : DifferentiableAt ℝ g p) (hN : DifferentiableAt ℝ N p)
    (hs : N p < 1) (he : product ∘ g =ᶠ[𝓝 p] capacity ∘ N) (v : SpatialPoint) :
    changeNorm (N p) (g p) (fderiv ℝ g p v) = fderiv ℝ N p v := by
  have ht : Tendsto (fun r : ℝ => p + r • v) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun r : ℝ => p + r • v) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hv : N (p+(0:ℝ) • v) < 1 := by simpa using hs
  have hn := (capacity_deriv hv).comp (h := fun r : ℝ => N (p + r • v)) 0 (line_deriv hN v)
  have hh := (product_diff (line_deriv hg v)).unique
    (hn.congr_of_eventuallyEq (ht.eventually he))
  simp only [zero_smul,add_zero] at hh
  rw [changeNorm,hh,mul_comm,mul_div_cancel_right₀ _ (slope_pos hs).ne']

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
