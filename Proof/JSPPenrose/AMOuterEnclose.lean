import JSPPenrose.AMOuterShellApprox
import JSPPenrose.SignedLevelOrder

/-! Smooth strict enclosure between two given expansion bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


variable [T2Space M] {I O H : Set M} {f : M → ℝ} {v : ℝ}
 {F : M → ℝ} {T : Set M}
    {ν m z L ε δ : ℝ} {n : ℕ}

open JSPPenrose.AMOuter.Chart

variable [SigmaCompactSpace M]

open SmoothWindow

theorem Shell.enclose (h : Shell I O D H) (e : AsymptoticEnd M)
    (hd : IsCompact D) (hb : ExpansionBound data s t D)
    (hk : supportRegion data s k H ⊆ interior O) (hl : t < k) :
    ∃ g : M → ℝ, Cut g ∧ D ⊆ {p | g p < 0} ∧ body g ⊆ supportRegion data s k H ∧
      ∀ p, g p = 0 → t < signedLevel data s g p ∧ signedLevel data s g p < k := by
  let ε := min (1/8) ((k-t)/8)
  have hε : 0 < ε := by
    have : 0 < k-t := by linarith
    unfold ε; positivity
  have hε' : ε ≤ (k-t)/8 := min_le_right _ _
  obtain ⟨f,ν,m,z,hh⟩ := h.approx e hd hb hk 1 hε (min_le_left _ _) (by linarith)
    (by norm_num : (0:ℝ) < 1) 3
  obtain ⟨g,hg,he⟩ := hh.cut.compact_cut data
  refine ⟨g,hg,?_,?_,?_⟩
  · rw [← hg.inside data,he]
    exact hh.cut.contains
  · rw [he]
    exact (hh.region (by simp : |z-z| ≤ 4)).trans
      (supportRegion_mono data s H (by linarith))
  intro p hp
  have hp' : p ∈ frontier (filled I O f z) := by rw [← he,(hg.front data).1]; exact hp
  obtain ⟨hq,hz,hside⟩ := hh.cut.front hp'
  have hi := hg.interior p hp
  have hsame : signedLevel data s g p = signedLevel data s f p := by
    refine signedLevel_same_leaf data s (mem_interiorSmoothCoordinateChart_source hi)
      ((hg.smooth _).of_le (by simp)) ((hh.cut.smooth _).of_le (by simp))
      (hg.regular p hp) (hh.cut.regular p hq hz) ?_
    rw [hp]
    rw [← he] at hside
    exact hside
  rw [hsame,signedLevel]
  obtain ⟨hu,hv⟩ := hh.bound p hq (by simp [hz])
  constructor <;> linarith

theorem enclose (e : AsymptoticEnd M) (hd : IsCompact D) (hb : ExpansionBound data s t D)
    (hdH : D ⊆ H) (hi : H ⊆ (𝓡∂ 3).interior M)
    (hc : IsCompact (supportRegion data s k H))
    (hk : supportRegion data s k H ⊆ interior H) (hl : t < k) :
    ∃ g : M → ℝ, Cut g ∧ D ⊆ {p | g p < 0} ∧ body g ⊆ supportRegion data s k H ∧
      ∀ p, g p = 0 → t < signedLevel data s g p ∧ signedLevel data s g p < k := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨O,hO,ho,ho'⟩ := exists_compact_between hc isOpen_interior hk
  have hh : O ⊆ H := ho'.trans interior_subset
  have hs : Shell ∅ O D H :=
    ⟨isCompact_empty,hO,empty_subset _,((hb.mono_level hl.le).subset_region hd.isClosed hdH).trans ho,
      hh,fun _ hp => hi (hh hp.1)⟩
  exact hs.enclose e hd hb ho hl

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
