import JSPPenrose.RobinsonTent

/-! Interior support and differentiation of the one-dimensional flux tests. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

variable {δ a b c s k : ℝ}

def Banded (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ ∀ s, s ∉ Icc a b → f s = 0

lemma Banded.compact {f : ℝ → ℝ} (h : Banded f) : HasCompactSupport f := by
  obtain ⟨a,b,_,_,h⟩ := h
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
    fun s hs => Classical.byContradiction fun hn => hs (h _ hn)

lemma Banded.derivative {f g : ℝ → ℝ} (h : Banded f) (h' : ∀ s, HasDerivAt f (g s) s) :
    Banded g := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  refine ⟨a,b,ha,hb,fun s hs => ?_⟩
  have eq : f =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
    Filter.Eventually.mono (isClosed_Icc.isOpen_compl.mem_nhds hs) fun t ht => h t ht
  exact (h' s).unique ((hasDerivAt_const s 0).congr_of_eventuallyEq eq)

lemma Banded.of_zero {f g : ℝ → ℝ} (h : Banded f) (h' : ∀ s, f s = 0 → g s = 0) :
    Banded g := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  exact ⟨a,b,ha,hb,fun s hs => h' _ (h _ hs)⟩

lemma Banded.combine {f g k : ℝ → ℝ} (hf : Banded f) (hg : Banded g)
    (h : ∀ s, f s = 0 → g s = 0 → k s = 0) : Banded k := by
  obtain ⟨a,b,ha,hb,ha'⟩ := hf
  obtain ⟨c,d,hc,hd,hc'⟩ := hg
  exact ⟨min a c, max b d, lt_min ha hc, max_lt hb hd, fun s hs =>
    h _ (ha' s (mt (fun hx => Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) hx) hs))
        (hc' s (mt (fun hx => Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) hx) hs))⟩

lemma banded_density (ha : 0 < a) (hd : 0 < δ) (hb : a + δ < 1) : Banded (density a δ) :=
  ⟨a, a+δ, ha, hb, fun _ hs => Classical.byContradiction fun h => hs (density_band hd h)⟩

lemma banded_diff (ha : 0 < a) (hd : 0 < δ) (hb : a + δ < 1) :
    Banded (fun s => theta a δ s - theta (1/3) (1/3) s) := by
  refine ⟨min a (1/3), max (a+δ) (1/3+1/3), lt_min ha (by norm_num),
    max_lt hb (by norm_num), fun s h => ?_⟩
  simp only [mem_Icc, not_and_or, not_le, lt_min_iff, max_lt_iff] at h
  dsimp only
  rcases h with h|h
  · rw [theta_left hd h.1.le, theta_left (by norm_num) h.2.le, sub_zero]
  · rw [theta_right hd h.1.le, theta_right (by norm_num) h.2.le, sub_self]

lemma banded_tent (hd : 0 < δ) (hu : δ ≤ 1 / 10) : Banded (tent δ) :=
  ⟨δ,1-δ,hd,by linarith, fun _ h => tent_vanish hd hu h⟩

universe u
variable {X : Type u} [TopologicalSpace X]

structure Region (X : Type u) [TopologicalSpace X] where
  s : X → ℝ
  H : X → ℝ
  Z : X → ℝ
  U : X → ℝ
  cs : Continuous s
  cH : Continuous H
  cZ : Continuous Z
  cU : Continuous U
  range : ∀ x, s x ∈ Ioo (0 : ℝ) 1
  compact : ∀ a b, 0 < a → b < 1 → IsCompact (s ⁻¹' Icc a b)
  H_nn : ∀ x, 0 ≤ H x
  U_nn : ∀ x, 0 ≤ U x

namespace Region

variable (R : Region X) [T2Space X]

lemma support {f : ℝ → ℝ} (hf : Banded f) {w : X → ℝ}
    (hw : ∀ x, f (R.s x) = 0 → w x = 0) : HasCompactSupport w := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  exact HasCompactSupport.of_support_subset_isCompact (R.compact _ _ ha hb) fun x hx =>
    Classical.byContradiction fun hn => hx (hw _ (h _ hn))

end Region
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
