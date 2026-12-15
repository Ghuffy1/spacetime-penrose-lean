import JSPPenrose.BrayHalfTrim

/-! Replacing a compact obstacle by one regular level of an almost optimal test. -/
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

local instance BrayHalfRegularDomainMeas : MeasurableSpace M := borel M
local instance BrayHalfRegularDomainBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


structure RegularDomain (Ω W : Set M) (F : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F
  region : W = {x | 0 < F x}
  inside : closure W ⊆ Ω
  endValue : ∃ K : Set M, IsCompact K ∧ ∀ x ∈ closure Ω, x ∉ K → 1/4 ≤ F x
  regular : ∀ x, F x = 0 → mvfderiv (I:=𝓡∂ 3) F x ≠ 0

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem RegularDomain.openSet (h : RegularDomain Ω W F) : IsOpen W := by
  rw [h.region]
  exact isOpen_lt continuous_const h.smooth.continuous

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem RegularDomain.core (h : RegularDomain Ω W F) : IsCompact (closure Ω \ W) := by
  obtain ⟨K,hK,hF⟩ := h.endValue
  apply hK.of_isClosed_subset (isClosed_closure.sdiff h.openSet)
  intro x hx
  by_contra hn
  apply hx.2
  rw [h.region]
  exact (by norm_num : (0:ℝ) < 1/4).trans_le (hF _ hx.1 hn)

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem RegularDomain.frontier_compact (h : RegularDomain Ω W F) : IsCompact (frontier W) :=
  h.core.of_isClosed_subset isClosed_frontier fun _ hx =>
    ⟨subset_closure (h.inside hx.1),fun hw => hx.2 (h.openSet.interior_eq.ge hw)⟩

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem RegularDomain.boundary (h : RegularDomain Ω W F) {x : M} (hx : x ∈ frontier W) :
    F x = 0 := by
  have hs : closure W ⊆ {y | 0 ≤ F y} := by
    rw [h.region]
    exact closure_minimal (fun y hy => (show 0 < F y from hy).le) (isClosed_le continuous_const h.smooth.continuous)
  apply le_antisymm _ (hs hx.1)
  by_contra! ht
  exact hx.2 (h.openSet.interior_eq.ge (by rw [h.region]; exact ht))

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem RegularDomain.of_trial {G : M → ℝ}
    (hf : EndCutoff Ω f) (ht : t ∈ Ioo (0:ℝ) (1/2))
    (hreg : ∀ x, f x = t → mvfderiv (I:=𝓡∂ 3) f x ≠ 0)
    (he : G = fun x => f x - t) :
    RegularDomain Ω {x | t < f x} G := by
  subst G
  refine ⟨hf.smooth.sub contMDiff_const,by ext; simp [sub_pos],?_,?_,fun x hx => ?_⟩
  · have hs : closure {x | t < f x} ⊆ {x | t ≤ f x} :=
      closure_minimal (fun x hy => (show t < f x from hy).le) (isClosed_le continuous_const hf.smooth.continuous)
    intro x hx
    by_contra hn
    exact (ht.1.trans_le (hs hx)).ne' (hf.zero _ hn)
  · obtain ⟨K,hK,h₁⟩ := hf.limit (1/4) (by norm_num)
    exact ⟨K,hK,fun x hx hn => by linarith only [h₁ _ hx hn,ht.2]⟩
  rw [mvfderiv_fun_sub (hf.smooth.mdifferentiable (by simp) _) mdifferentiableAt_const,
    mvfderiv_const,sub_zero]
  exact hreg x (sub_eq_zero.mp hx)

omit [T2Space M] in
theorem regular_level [SigmaCompactSpace M]
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (ha : 0 < a) :
    ∃ t ∈ Ioo (0:ℝ) a, ∀ x, f x = t → mvfderiv (I:=𝓡∂ 3) f x ≠ 0 := by
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 3) M
  have hpos : volume (Ioo (0:ℝ) a) ≠ 0 := (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr ha)).ne'
  have : NeZero (volume.restrict (Ioo (0:ℝ) a)) := ⟨mt Measure.restrict_eq_zero.mp hpos⟩
  exact ((ae_restrict_mem (measurableSet_Ioo (a:=(0:ℝ)) (b:=a))).and
    ((ae_regular hi hf).filter_mono ae_restrict_le)).exists

theorem regular_domain [SigmaCompactSpace M]
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hk : IsCompact K) (hs : frontier Ω ⊆ K)
    (D : SmoothInitialData M) (hδ : 0 < δ) :
    ∃ W F, RegularDomain Ω W F ∧ Disjoint W K ∧ (∃ f, Datum W f) ∧
      minimum D W < dirichlet D Ω K + δ := by
  obtain ⟨f,hf,h₁⟩ := dirichlet_near (trial_exists D hk hs) (half_pos hδ)
  obtain ⟨a,ha,h₂⟩ := select_trim D hf.smooth hf.finite (half_pos hδ)
  obtain ⟨t,ht,hreg⟩ := regular_level hi hf.smooth ha.1
  have hd := trim_datum hf.toEndCutoff ha ht.1 ht.2
  refine ⟨_,_,RegularDomain.of_trial hf.toEndCutoff ⟨ht.1,ht.2.trans ha.2⟩ hreg rfl,
    hf.off.mono_left ?_,⟨_,hd⟩,(minimum_le hd D).trans_lt ?_⟩
  · exact fun x hx => subset_tsupport _ (show x ∈ support f from (ht.1.trans hx).ne')
  linarith only [h₁,h₂]

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

