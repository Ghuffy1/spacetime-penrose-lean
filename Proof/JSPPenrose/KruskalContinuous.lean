import JSPPenrose.KruskalLie

/-! Continuity of the Koszul expression at vanishing norm, with no division by the static lapse. -/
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

variable {g : SpatialPoint → Space} {N : SpatialPoint → ℝ} {p : SpatialPoint}

variable {V W Q R : SpatialPoint → Space}

lemma deriv_cont {a : ℝ → ℝ} (ha : ContDiffAt ℝ ∞ a s) : ContinuousAt (deriv a) s :=
  (ha.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const

lemma pair_cont {a b : SpatialPoint → ℝ} (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (hV : ContinuousAt V p) (hW : ContinuousAt W p) :
    ContinuousAt (fun y => pair (a y) (b y) (V y) (W y)) p :=
  (ha.mul ((hV.fst.fst.mul hW.fst.snd).add (hV.fst.snd.mul hW.fst.fst))).add
    (hb.mul (hV.snd.inner hW.snd))

lemma bil_cont (m : ℝ) (hs : N p < 1) (h : ContinuousAt N p)
    (hV : ContinuousAt V p) (hW : ContinuousAt W p) :
    ContinuousAt (fun y => bil m (N y) (V y) (W y)) p :=
  pair_cont ((alpha_smooth m hs).continuousAt.comp h)
    ((beta_smooth m hs).continuousAt.comp h) hV hW

lemma dot_cont (m : ℝ) (hs : N p < 1) (h : ContinuousAt N p)
    (hV : ContinuousAt V p) (hW : ContinuousAt W p) :
    ContinuousAt (fun y => dot m (N y) (V y) (W y)) p :=
  pair_cont ((deriv_cont (alpha_smooth m hs)).comp h)
    ((deriv_cont (beta_smooth m hs)).comp h) hV hW

lemma variation_cont (hs : N p < 1) (h : ContinuousAt N p)
    (hg : ContinuousAt g p) (hV : ContinuousAt V p) :
    ContinuousAt (fun y => changeNorm (N y) (g y) (V y)) p :=
  by
    have he := (change_cont hs (g p) (V p)).tendsto.comp
      (h.prodMk (hg.prodMk hV)).tendsto
    exact he

lemma acceleration_cont (m : ℝ) (hs : N p < 1) (h : ContinuousAt N p)
    (hg : ContinuousAt g p) (hV : ContinuousAt V p) (hQ : ContinuousAt Q p)
    (hW : ContinuousAt W p) :
    ContinuousAt (fun y => acceleration m (N y) (g y) (V y) (Q y) (W y)) p :=
  ((continuousAt_const.mul (bil_cont m hs h hQ hW)).add
    ((continuousAt_const.mul (variation_cont hs h hg hV)).mul (dot_cont m hs h hV hW))).sub
      ((variation_cont hs h hg hW).mul (dot_cont m hs h hV hV))

lemma second_cont (hg : ContDiffAt ℝ ∞ g p) (v w : SpatialPoint) :
    ContinuousAt (fun y => second g y v w) p :=
  ((vel_reg hg w).fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
