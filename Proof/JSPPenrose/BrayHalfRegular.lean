import JSPPenrose.BrayHalfSard
import JSPPenrose.RegularLevelSurface
import JSPPenrose.CollarHalfCut

/-! Regular levels of a transition function between the two ends are smooth cuts. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

open FixedProfileJet.ExhaustionData

omit [T2Space M] in
theorem ae_regular [SecondCountableTopology M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) :
    ∀ᵐ t ∂volume, ∀ x, f x = t → mvfderiv (I := 𝓡∂ 3) f x ≠ 0 := by
  let s := {x | mvfderiv (I := 𝓡∂ 3) f x = 0}
  have hn : volume (f '' s) = 0 := by
    apply Sard.null_image_of_local (HereditarilyLindelofSpace.isLindelof _)
    intro x _
    let c := interiorSmoothCoordinateChart x
    have hx : x ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (hi _)
    let g := f ∘ c.chart.symm
    have hg : ContDiffOn ℝ ∞ g c.chart.target :=
      fun y hy => (c.scalar_contDiffAt f hf hy).contDiffWithinAt
    refine ⟨c.chart.source,c.chart.open_source.mem_nhds hx,
      measure_mono_null ?_ (Sard.critical_values c.chart.open_target hg)⟩
    rintro _ ⟨z,⟨hz,hzc⟩,rfl⟩
    have he := c.chart.left_inv hzc
    refine ⟨c.chart z,⟨c.chart.map_source hzc,?_⟩,congrArg f he⟩
    have heq := mvfderiv_comp (c.chart z) (hf.mdifferentiable (by simp) _)
      (c.chart_differentiable.mdifferentiableAt_symm (c.chart.map_source hzc))
    rw [mvfderiv_eq_fderiv] at heq
    have hz' : mvfderiv (I := 𝓡∂ 3) f (c.chart.symm (c.chart z)) = 0 := by
      rw [he]
      exact hz
    rw [hz',ContinuousLinearMap.zero_comp] at heq
    exact heq
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with t ht x he hz
  exact ht ⟨x,hz,he⟩

structure Transition (Ω : Set M) (f : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f
  bounds : ∀ x, f x ∈ Icc (0 : ℝ) 1
  zero : ∀ x ∉ Ω, f x = 0
  tail : ∃ K, IsCompact K ∧ ∀ x ∈ closure Ω, x ∉ K → f x = 1

omit [T2Space M] in
theorem Transition.cut (h : Transition Ω f) (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hr : ∀ x, f x = t → mvfderiv (I := 𝓡∂ 3) f x ≠ 0) :
    ∃ S : SmoothClosedSurface M, HalfCut Ω S ∧ S.carrier = {x | f x = t} := by
  let g := fun x => f x - t
  let W := {x | t < f x}
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g := h.smooth.sub contMDiff_const
  have he : {x | g x = 0} = {x | f x = t} := by ext; simp [g, sub_eq_zero]
  have hΩ (x : M) (hx : t ≤ f x) : x ∈ Ω := by
    by_contra ha
    exact (ht.1.trans_le hx).ne' (h.zero x ha)
  obtain ⟨K,hK,hfK⟩ := h.tail
  have ho : IsOpen W := isOpen_lt continuous_const h.smooth.continuous
  have hk : IsCompact (closure Ω \ W) := by
    apply hK.of_isClosed_subset (isClosed_closure.sdiff ho)
    intro x hx
    by_contra hn
    exact hx.2 (ht.2.trans_eq (hfK x hx.1 hn).symm)
  have hz : {x | f x = t} ⊆ closure Ω \ W := fun _ hx =>
    ⟨subset_closure (hΩ _ (le_of_eq (Eq.symm hx))), (Eq.symm hx).not_lt⟩
  have hcmp : IsCompact {x | g x = 0} := by
    rw [he]
    exact hk.of_isClosed_subset (isClosed_eq h.smooth.continuous continuous_const) hz
  have hrg : ∀ x, g x = 0 → mvfderiv (I := 𝓡∂ 3) g x ≠ 0 := by
    intro x hx
    dsimp [g, sub_eq_zero]
    rw [mvfderiv_fun_sub (h.smooth.mdifferentiable (by simp) _) mdifferentiableAt_const,
      mvfderiv_const,sub_zero]
    exact hr x (sub_eq_zero.mp hx)
  let S := RegularLevelSurface.smoothSurface g hg (fun x _ => hi x) hrg hcmp
  have hc : S.carrier = {x | f x = t} := he
  refine ⟨S,⟨hc.le.trans (hz.trans sdiff_subset),W,fun x hx => hΩ x (le_of_lt hx),
    ho,hk,?_,?_⟩,hc⟩
  · exact disjoint_left.mpr fun _ hx => (hz (hc.le hx)).2
  · intro x hx
    exact hc.ge (Eq.symm (frontier_lt_subset_eq continuous_const h.smooth.continuous hx))

end JSPPenrose.BrayHalf

