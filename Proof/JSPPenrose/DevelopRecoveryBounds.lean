import JSPPenrose.DevelopJetSmooth
import JSPPenrose.DevelopLimits

/-! Control and convergence of the second differential under local convergence of the inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Develop

open ContinuousLinearMap
open scoped Instances
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E]

abbrev Input (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Form E × Triple E × Triple E × Lin E

def reconstruct (p : Input E) : Second E := recover p.1 p.2.1 p.2.2.1 p.2.2.2

lemma reconstruct_cont {p : Input E} (hi : p.1.IsInvertible) : ContinuousAt reconstruct p := by
  have : ContDiffAt ℝ ∞ (reconstruct (E := E)) p :=
    recover_smooth hi contDiffAt_fst
      (contDiffAt_fst.comp p contDiffAt_snd)
      (contDiffAt_fst.comp p (contDiffAt_snd.comp p contDiffAt_snd))
      (contDiffAt_snd.comp p (contDiffAt_snd.comp p contDiffAt_snd))
  exact this.continuousAt

variable {I : Type*} {l : Filter I} {g : I → Form E} {h k : I → Triple E}
    {a : I → Lin E} {G : Form E} {H K : Triple E} {A : Lin E}

theorem recover_tendsto (hi : G.IsInvertible) (hg : Tendsto g l (𝓝 G)) (hh : Tendsto h l (𝓝 H))
    (hk : Tendsto k l (𝓝 K)) (ha : Tendsto a l (𝓝 A)) :
    Tendsto (fun i => recover (g i) (h i) (k i) (a i)) l (𝓝 (recover G H K A)) :=
  (reconstruct_cont (p := (G,H,K,A)) hi).tendsto.comp
    (hg.prodMk_nhds (hh.prodMk_nhds (hk.prodMk_nhds ha)))

theorem recover_bounded (hi : G.IsInvertible) (hg : Tendsto g l (𝓝 G)) (hh : Tendsto h l (𝓝 H))
    (hk : Tendsto k l (𝓝 K)) {C : ℝ} (ha : ∀ᶠ i in l, ‖a i‖ ≤ C) :
    ∃ T, ∀ᶠ i in l, ‖recover (g i) (h i) (k i) (a i)‖ ≤ T := by
  obtain ⟨r,hr,hg'⟩ := Metric.mem_nhds_iff.mp hi.eventually_nhds
  let s : Set (Input E) := closedBall G (r/2) ×ˢ closedBall H 1 ×ˢ closedBall K 1 ×ˢ
    closedBall 0 C
  have hs : IsCompact s := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hc : ContinuousOn reconstruct s := by
    intro p hp
    exact (reconstruct_cont (p := p) (hg' (closedBall_subset_ball (half_lt_self hr) hp.1))).continuousWithinAt
  obtain ⟨T,hT⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨T,?_⟩
  filter_upwards [hg.eventually (closedBall_mem_nhds G (half_pos hr)),
    hh.eventually (closedBall_mem_nhds H (by norm_num : (0:ℝ)<1)),
    hk.eventually (closedBall_mem_nhds K (by norm_num : (0:ℝ)<1)),ha] with i gi hi ki ai
  exact hT (g i,h i,k i,a i) ⟨gi,hi,ki,by simpa using ai⟩

end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
