import JSPPenrose.BrayHalfRiseEstimates

/-! Smooth subharmonic cuts arbitrarily close to the exterior Dirichlet minimum. -/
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

local instance BrayHalfApproximationMeas : MeasurableSpace M := borel M
local instance BrayHalfApproximationBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {u : ℕ → M → ℝ} {A V₀ : Set M}


theorem approximate [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (he : EndOfHalf Ω c) (h₀ : 0 < q) (h₁ : q < 1)
    (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1))
    (hk : IsCompact K) (hs : frontier Ω ⊆ K) (hδ : 0 < δ) :
    ∃ f, Cut D Ω c q f ∧ Disjoint (tsupport f) K ∧
      charge D f ≤ dirichlet D Ω K + δ := by
  obtain ⟨W,F,hv,hd,hne,hmin⟩ := regular_domain hi hk hs D hδ
  obtain ⟨f,hf⟩ := equilibrium D hi hv he hne h₀ h₁ hg
  obtain ⟨a,ha,h⟩ := choose_smoothing hmin
  have ho := hv.openSet
  have hW := (subset_closure (s:=W)).trans hv.inside
  refine ⟨rise a ∘ f,⟨hf.rise_end ho he h₀ hW ha,hf.rise_subharmonic ho he h₀ hW ha,
    hf.rise_compact ho he h₀ hW ha,hf.rise_decays ho he h₀ hg ha⟩,
    hd.mono_left (hf.rise_support ha.1),?_⟩
  rw [hf.rise_charge hi ho he h₀ hv.inside ha]
  exact h.le

end Capacity

theorem bound_of_capacity {S : ClosedSurface M} {E : ℝ}
    (hm : MinimalHalf D Ω S c b E) (hg : PreparedHeightGeometry D c b r R q) (h₁ : q < 1)
    (hcap : ∀ a : ℝ, ∀ ha : 0 < a, ∀ F, ∀ h : Source D Ω c q a F,
      ∀ H, Window (h.physical ha) H →
        dirichlet D Ω (obstacle (h.physical ha)) ≤ 4*Real.pi*(E + coefficient D F/a)) :
    penroseAreaRadius (halfArea D Ω) ≤ E := by
  let : SigmaCompactSpace M := sigma hg
  obtain ⟨J,hex,hΩ⟩ := hm.symmetry
  apply local_bound hm hg _ hcap
  exact fun _ hk hs _ hδ => Capacity.approximate D hg.interior (of_half hg hΩ hex)
    hg.positive_rate h₁ hg.first_decay hk hs hδ

end Diffuse
end JSPPenrose.BrayHalf
