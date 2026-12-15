import JSPPenrose.CutOuterStrip

/-! Compact smooth transitions across a signed collar, fixed on the enclosed region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


def down (ε t : ℝ) := 1 - Real.smoothTransition (t/ε)

lemma down_smooth (ε : ℝ) : ContDiff ℝ ∞ (down ε) := by
  unfold down
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_id.div_const _))

lemma down_value (ε t : ℝ) : down ε t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

lemma down_mono (hε : 0 < ε) : Antitone (down ε) :=
  fun _ _ h => sub_le_sub_left (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right h hε.le)) _

lemma down_left (hε : 0 < ε) (ht : t ≤ 0) : down ε t = 1 := by
  rw [down,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hε.le),sub_zero]

lemma down_right (hε : 0 < ε) (ht : ε ≤ t) : down ε t = 0 := by
  rw [down,Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr ht),sub_self]

def taper (R : EndEnclosure C ((𝓡∂ 3).boundary X) e) (g : X → ℝ) (U : Set X)
    (ε : ℝ) : X → ℝ := U.piecewise (down ε ∘ g) (flag R.region)

namespace Strip
variable (h : Strip d R g U K r) (hε : ε ∈ Ioc (0:ℝ) r)
include h

lemma local_eq (ε : ℝ) (hx : x ∈ U) :
    taper R g U ε =ᶠ[𝓝 x] down ε ∘ g := by
  filter_upwards [h.opened.mem_nhds hx] with y hy
  simp [taper,hy]

lemma point (ε : ℝ) (x : X) : taper R g U ε x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ U
  · rw [(h.local_eq ε hx).eq_of_nhds]
    exact down_value _ _
  simp only [taper,piecewise_eq_of_notMem _ _ _ hx]
  exact flag_unit _ _

lemma inside_eq (hε : 0 < ε) (hx : x ∈ R.region) : taper R g U ε x = 1 := by
  by_cases hy : x ∈ U
  · rw [(h.local_eq ε hy).eq_of_nhds]
    exact down_left hε ((h.side x hy).mp hx)
  simp [taper,hy,flag,hx]

include hε

lemma outside (hx : x ∉ K) : taper R g U ε x = flag R.region x := by
  by_cases hy : x ∈ R.region
  · rw [h.inside_eq hε.1 hy,flag,indicator_of_mem hy]
  by_cases hu : x ∈ U
  · have ha : 0 < g x := lt_of_not_ge (mt (h.side x hu).mpr hy)
    have hb : r < g x := lt_of_not_ge fun he => hx (h.values x hu ⟨ha.le,he⟩)
    rw [(h.local_eq ε hu).eq_of_nhds,flag,indicator_of_notMem hy]
    exact down_right hε.1 (hε.2.trans hb.le)
  simp [taper,hu]

lemma constant (hx : x ∉ K) :
    taper R g U ε =ᶠ[𝓝 x] fun _ => flag R.region x := by
  have hn : x ∉ frontier R.region := by rw [R.frontier_eq]; exact mt (@h.front x) hx
  by_cases hy : x ∈ R.region
  · have hi : x ∈ interior R.region := of_not_not fun hz => hn ⟨subset_closure hy,hz⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy'
    rw [h.inside_eq hε.1 hy',flag,indicator_of_mem hy]
  filter_upwards [h.compact.isClosed.isOpen_compl.mem_nhds hx,
    R.isCompact.isClosed.isOpen_compl.mem_nhds hy] with y hy' hz
  rw [h.outside hε hy',flag,indicator_of_notMem hy,indicator_of_notMem (show y ∉ R.region from hz)]

lemma admissible : Admissible (taper R g U ε) := by
  refine ⟨⟨?_,h.point ε⟩,?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact ((down_smooth ε).contMDiff.comp h.smooth).contMDiffAt.congr_of_eventuallyEq
        (h.local_eq ε hx)
    exact contMDiffAt_const.congr_of_eventuallyEq
      (h.constant hε (mt (@h.core x) hx))
  · apply (R.isCompact.union h.compact).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (R.isCompact.union h.compact).isClosed
    intro x hx
    by_contra hn
    exact hx ((h.outside hε fun hk => hn (.inr hk)).trans
      (indicator_of_notMem (fun hr => hn (.inl hr)) _))
  intro x hx
  have hk : x ∉ K := fun hh => ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).mp hx
    (h.inside (h.core hh))
  simpa [flag,R.boundary_subset hx] using h.constant hε hk

end Strip


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
