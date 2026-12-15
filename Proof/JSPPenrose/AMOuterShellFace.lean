import JSPPenrose.AMOuterShell

/-! Upper and lower support tests for regular sublevels within a shell. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior CompactFlatHessian IntrinsicFixedProfileSecondMap
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


variable [T2Space M] {I O H : Set M} {f : M → ℝ} {v : ℝ}

theorem Slice.lower_face (h : Slice I O D H f v)
    (hl : ∀ p ∈ band I O, f p = v → p ∈ Z →
      l ≤ data.levelMeanCurvature f p + s * data.levelTensorTrace f p) :
    LowerFaceTest data s l (filled I O f v) Z := by
  intro c y hy hp hz
  obtain ⟨hband,he,hside⟩ := h.front hp
  have hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f (c.chart.symm y) := (h.smooth _).of_le (by simp)
  have reg := level_covector hy (hf.mdifferentiableAt (by norm_num)) (h.regular _ hband he)
  let φ := f ∘ c.chart.symm
  have hsm := c.scalar_contDiffAt_of_contMDiffAt_two _ hy hf
  refine ⟨fun z => φ z - φ y,hsm.sub contDiffAt_const,?_,sub_self _,?_,?_⟩
  · have hg : grad (fun z => φ z - φ y) y = grad φ y := by
      ext i
      change partialDerivative i (fun z => φ z - φ y) y = partialDerivative i φ y
      unfold partialDerivative
      rw [fderiv_sub_const]
    rw [hg]
    exact reg
  · filter_upwards [(c.chart.continuousAt_symm hy).eventually hside] with z hh hmem
    exact sub_nonpos.mpr (hh.mp hmem)
  · rw [chartExpansion_shift,chartExpansion_intrinsic data s hy hf]
    exact hl _ hband he hz

theorem Slice.bound (h : Slice I O D H f v)
    (hl : ∀ p ∈ band I O, f p = v →
      data.levelMeanCurvature f p + s * data.levelTensorTrace f p ≤ l) :
    ExpansionBound data s l (filled I O f v) := by
  apply expansion_of_frontier
  intro p _ hp
  obtain ⟨hband,he,hside⟩ := h.front hp
  exact boundAt_of_sublevel ((h.smooth _).of_le (by simp)) (h.regular _ hband he)
    (hside.mono fun _ h' => h'.mpr) (hl _ hband he)

theorem Slice.compact_cut [SigmaCompactSpace M] (h : Slice I O D H f v)
    (data : SmoothInitialData M) :
    ∃ g, SmoothWindow.Cut g ∧ SmoothWindow.body g = filled I O f v := by
  apply exists_cut h.compact (fun _ hp => h.free (h.front hp).1)
  intro p hp
  obtain ⟨hband,he,hside⟩ := h.front hp
  refine ⟨fun x => f x - v,defines_of_side data (h.free hband)
    (h.smooth.sub contMDiff_const) ?_ ?_⟩
  · have hg : mvfderiv (I:=𝓡∂ 3) (fun x => f x - v) p = mvfderiv (I:=𝓡∂ 3) f p := by
      rw [mvfderiv_fun_sub (h.smooth.mdifferentiableAt (by simp)) mdifferentiableAt_const,
        mvfderiv_const,sub_zero]
    rw [hg]
    exact h.regular _ hband he
  · filter_upwards [hside] with z hz
    rw [hz,he,sub_nonpos]

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
