import JSPPenrose.SupportOpposite
import JSPPenrose.SupportPointwise
import JSPPenrose.SupportRegion

/-! Exterior contact excludes a search set from a regular opposite boundary. The sign reversal applies on each face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {A H D : Set M} {b : ℝ}

def SearchWall (data : SmoothInitialData M) (s b : ℝ) (A : Set M) : Prop :=
  ∀ p ∈ frontier A, (𝓡∂ 3).IsInteriorPoint p ∧
    ∃ f : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f p ∧
      mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧
      (∀ᶠ q in 𝓝 p, f q ≤ f p → q ∈ A) ∧
      (∀ᶠ q in 𝓝 p, f q < f p → q ∈ interior A) ∧
      data.levelMeanCurvature f p + s * data.levelTensorTrace f p ≤ b

theorem SearchWall.bound (h : SearchWall data s b A) : ExpansionBound data s b A := by
  apply expansion_of_frontier
  intro p _ hp
  obtain ⟨_,f,hf,hv,he,_,hl⟩ := h p hp
  exact boundAt_of_sublevel hf hv he hl

theorem SearchWall.excludes (h : SearchWall data (-s) b A) (hk : b < -k)
    (hd : ExpansionBound data s k D) (hi : D ⊆ (interior A)ᶜ) :
    Disjoint D A := by
  apply Set.disjoint_left.mpr
  intro p hp ha
  obtain ⟨ht,f,hf,hv,_,he,hl⟩ := h p ⟨subset_closure ha,hi hp⟩
  have hm : ∀ᶠ q in 𝓝 p, q ∈ D → f p ≤ f q := by
    filter_upwards [he] with q hq hq'
    exact le_of_not_gt fun hh => hi hq' (hq hh)
  have hn := hd.maximum (f := -f) ht hp hf.neg
    (by rw [mvfderiv_neg]; exact neg_ne_zero.mpr hv)
    (eventually_nhdsWithin_iff.mpr (hm.mono fun _ hq hz => neg_le_neg (hq hz)))
  rw [reverse_level data s ht hf] at hn
  linarith

theorem SearchWall.avoids (h : SearchWall data (-s) b A) (hk : b < -k)
    (hh : IsClosed H) (hi : H ⊆ (interior A)ᶜ) :
    Disjoint (supportRegion data s k H) A :=
  h.excludes hk (supportRegion_bound _ _ _ _)
    ((supportRegion_subset data s k hh).trans hi)

end JSPPenrose.FixedProfileJet.ExhaustionData
