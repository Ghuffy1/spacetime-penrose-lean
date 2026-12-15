import JSPPenrose.KruskalBilinear
import JSPPenrose.KruskalCurve

/-! Differentiating the ambient bilinear form against arbitrary moving vectors. -/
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

lemma rates {V : ℝ → Space} {v : Space} (h : HasDerivAt V v t) :
    HasDerivAt (fun z => (V z).1.1) v.1.1 t ∧ HasDerivAt (fun z => (V z).1.2) v.1.2 t ∧
      HasDerivAt (fun z => (V z).2) v.2 t := by
  have hp : HasDerivAt (fun z => (V z).1) v.1 t :=
    (fst ℝ (ℝ × ℝ) SpatialPoint).hasFDerivAt.comp_hasDerivAt _ h
  exact ⟨(fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hp,
    (snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hp,
    (snd ℝ (ℝ × ℝ) SpatialPoint).hasFDerivAt.comp_hasDerivAt _ h⟩

lemma bil_deriv (m : ℝ) {V W : ℝ → Space} {v w : Space} {N : ℝ → ℝ}
    (hn : N t < 1) (hN : HasDerivAt N s t) (hv : HasDerivAt V v t) (hw : HasDerivAt W w t) :
    HasDerivAt (fun z => bil m (N z) (V z) (W z))
      (s * dot m (N t) (V t) (W t) + bil m (N t) v (W t) + bil m (N t) (V t) w) t := by
  obtain ⟨hu,hb,hc⟩ := rates hv
  obtain ⟨hf,hg,hh⟩ := rates hw
  have ha := ((alpha_smooth m hn).differentiableAt (by simp)).hasDerivAt.comp t hN
  have hd := ((beta_smooth m hn).differentiableAt (by simp)).hasDerivAt.comp t hN
  have hj := (ha.mul ((hu.mul hg).add (hb.mul hf))).add (hd.mul (hc.inner ℝ hh))
  convert hj using 1
  · rfl
  simp only [bil,dot,pair,Function.comp_apply,Pi.add_apply,Pi.mul_apply]
  ring

lemma moving (m : ℝ) {V W : SpatialPoint → Space} {N : SpatialPoint → ℝ} {p : SpatialPoint}
    (hn : N p < 1) (hN : DifferentiableAt ℝ N p) (hv : DifferentiableAt ℝ V p)
    (hw : DifferentiableAt ℝ W p) (d : SpatialPoint) :
    fderiv ℝ (fun z => bil m (N z) (V z) (W z)) p d =
      fderiv ℝ N p d * dot m (N p) (V p) (W p) +
        bil m (N p) (fderiv ℝ V p d) (W p) + bil m (N p) (V p) (fderiv ℝ W p d) := by
  have hd : DifferentiableAt ℝ (fun z => bil m (N z) (V z) (W z)) p := by
    have ha := ((alpha_smooth m hn).differentiableAt (by simp)).comp p hN
    have hb := ((beta_smooth m hn).differentiableAt (by simp)).comp p hN
    exact (ha.mul ((hv.fst.fst.mul hw.fst.snd).add (hv.fst.snd.mul hw.fst.fst))).add
      (hb.mul (hv.snd.inner ℝ hw.snd))
  have h1 : N (p+(0:ℝ) • d) < 1 := by simpa using hn
  have he := (line_deriv hd d).unique
    (bil_deriv m h1 (line_deriv hN d) (line_deriv hv d) (line_deriv hw d))
  simpa only [zero_smul,add_zero] using he

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
