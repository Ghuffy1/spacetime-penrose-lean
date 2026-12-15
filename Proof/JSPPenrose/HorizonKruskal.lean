import JSPPenrose.HorizonBifurcateExtension

/-! Smooth Kruskal null coordinates and angles in the original one-sided horizon charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

def nullPair (F : Static.Isotropic.Realization S C) (x : M) :=
  kruskal m (radiusOfNorm m (P.s x)) (F.H₀ x)

def coords (F : Static.Isotropic.Realization S C) (x : M) := (nullPair F x,C.angle x)

def RegularPoint (future : Bool) (w : ℝ × ℝ) : Prop :=
  if future then w.1 = 0 ∧ 0 < w.2 else w.1 < 0 ∧ w.2 = 0

lemma regular_limit (F : Static.Isotropic.Realization S C) (h : P.Calibrated m)
    (hr : D.RegularBranch m future) :
    ∃ g, D.Extends (nullPair F) g ∧ RegularPoint future (g D.p) := by
  obtain ⟨b,hb,hb'⟩ := (regular_extension F h hr).2
  have hz := (hr.horizon.self_of_nhds D.face).1
  have hv : D.N D.p < 1 := hz.trans_lt zero_lt_one
  refine ⟨fun y => regularBranch future m (D.N y) (b y),⟨?_,?_⟩,?_⟩
  · unfold SmoothNear
    filter_upwards [hb,D.regular_N,D.regular_N.self_of_nhds.continuousAt.eventually
      (gt_mem_nhds hv)] with y hy hn hv'
    exact (regular_branch_smooth future m (D.N y,b y) hv').comp y (hn.prodMk hy)
  · filter_upwards [hb',D.on_side] with y hy hj
    intro ht
    rw [hy ht,(hj ht).2.1,nullPair,F.kruskal_remainder h.mass future]
  · have hp : 0 < horizonFactor 0 := by unfold horizonFactor; positivity
    change RegularPoint future (regularBranch future m (D.N D.p) (b D.p))
    rw [hz]
    cases future <;> simp [RegularPoint,regularBranch] <;> positivity

lemma bifurcate_limit (F : Static.Isotropic.Realization S C) (h : P.Calibrated m)
    (hr : D.Bifurcate) :
    ∃ g, D.Extends (nullPair F) g ∧ g D.p = (0,0) := by
  obtain ⟨b,hb,hb'⟩ := (bifurcate_extension F h hr).2
  obtain ⟨a,Y,hf⟩ := factors hr
  have hz : D.root a Y D.p = 0 := by simp [root,D.face]
  have hv : (D.root a Y D.p)^2 < 1 := by rw [hz]; norm_num
  have hs := smooth_root hf
  refine ⟨fun y => bifurcation m (D.root a Y y) (b y),⟨?_,?_⟩,?_⟩
  · unfold SmoothNear
    filter_upwards [hb,hs,(hs.self_of_nhds.continuousAt.pow 2).eventually (gt_mem_nhds hv)]
      with y hy hn hv'
    exact (bifurcation_smooth m (D.root a Y y,b y) hv').comp y (hn.prodMk hy)
  · filter_upwards [hb',pull_root hf] with y hy hj
    intro ht
    rw [hy ht,hj ht,nullPair,Static.s,
      bifurcation_extends_kruskal h.mass (P.positive _) (P.bounds _).2]
  · simp [hz,bifurcation]

def AtHorizon (w : (ℝ × ℝ) × SpatialPoint) : Prop :=
  w.1.1 ≤ 0 ∧ 0 ≤ w.1.2 ∧ w.1.1 * w.1.2 = 0 ∧ ‖w.2‖ = 1

theorem kruskal_extension (F : Static.Isotropic.Realization S C) (h : P.Calibrated m)
    (hr : (∃ f, D.RegularBranch m f) ∨ D.Bifurcate) :
    ∃ g, D.Extends (coords F) g ∧ AtHorizon (g D.p) := by
  have ha : ∃ a, D.Extends C.angle a := by
    rcases hr with ⟨f,hf⟩|hz
    · exact (regular_extension F h hf).1
    · exact (bifurcate_extension F h hz).1
  obtain ⟨a,ha,ha'⟩ := ha
  have hm : ∃ g, D.Extends (nullPair F) g ∧ (g D.p).1 ≤ 0 ∧ 0 ≤ (g D.p).2 ∧
      (g D.p).1 * (g D.p).2 = 0 := by
    rcases hr with ⟨f,hf⟩|hz
    · obtain ⟨g,hg,hp⟩ := regular_limit F h hf
      refine ⟨g,hg,?_⟩
      cases f <;> simp [RegularPoint] at hp
      · exact ⟨hp.1.le,hp.2.ge,by rw [hp.2,mul_zero]⟩
      · exact ⟨hp.1.le,hp.2.le,by rw [hp.1,zero_mul]⟩
    · obtain ⟨g,hg,hp⟩ := bifurcate_limit F h hz
      exact ⟨g,hg,by simp [hp]⟩
  obtain ⟨g,⟨hg,hg'⟩,hp⟩ := hm
  have hu : ‖a D.p‖ = 1 := by
    have he := (D.A.approach D.face).and_eventually ha'
    exact tendsto_nhds_unique_of_frequently_eq ha.self_of_nhds.continuousAt.norm.tendsto
      tendsto_const_nhds (he.mono fun _ hx => (congrArg norm (hx.2 hx.1)).trans (C.unit h.mass _))
  refine ⟨fun y => (g y,a y),⟨?_,?_⟩,hp.1,hp.2.1,hp.2.2,hu⟩
  · exact (hg.and ha).mono fun _ hx => hx.1.prodMk hx.2
  exact (hg'.and ha').mono fun _ hx ht => Prod.ext (hx.1 ht) (hx.2 ht)

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
