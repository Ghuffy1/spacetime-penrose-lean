import JSPPenrose.BrayHalfEquilibrium

/-! Convex smoothing of the capacitary potential, affine near infinity. -/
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

local instance BrayHalfConvexityMeas : MeasurableSpace M := borel M
local instance BrayHalfConvexityBorel : BorelSpace M := ⟨rfl⟩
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


theorem rise_convex (ha : a ∈ Ioo (0:ℝ) (1/2)) (s : ℝ) :
    0 ≤ deriv (deriv (rise a)) s := by
  apply Monotone.deriv_nonneg
  intro x y hxy
  simp only [(rise_deriv _ _).deriv]
  exact div_le_div_of_nonneg_right
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_right hxy a) ha.1.le)) (normalizer_pos ha).le

theorem rise_linear (ha : a ∈ Ioo (0:ℝ) (1/2)) (ht : 2 * a < t) :
    rise a t = 1 + (t - 1) / normalizer a := by
  let g : ℝ → ℝ := fun s => 1 + (s - 1) / normalizer a
  have hg (s : ℝ) : HasDerivAt g (1 / normalizer a) s :=
    (((hasDerivAt_id' s).sub_const 1).div_const _).const_add 1
  have he : EqOn (rise a) g (Ioi (2*a)) := by
    refine isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
      ((rise_smooth a).differentiable (by simp)).differentiableOn
      (fun s _ => (hg s).differentiableAt.differentiableWithinAt) ?_
      (show 1 ∈ Ioi (2*a) by rw [mem_Ioi]; linarith only [ha.2]) ?_
    · intro s hs
      rw [(rise_deriv a s).deriv,(hg s).deriv,
        slope_one_of_add_le ha.1 (show a+a ≤ s by rw [← two_mul]; exact le_of_lt hs)]
    simp [g,rise_one ha]
  exact he ht

theorem rise_flat (ha : a ∈ Ioo (0:ℝ) (1/2)) (ht : 2 * a < t) :
    deriv (deriv (rise a)) t = 0 := by
  have he : deriv (rise a) =ᶠ[𝓝 t] fun _ => 1 / normalizer a := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [(rise_deriv a s).deriv,
      slope_one_of_add_le ha.1 (show a+a ≤ s by rw [← two_mul]; exact le_of_lt hs)]
  rw [he.deriv_eq,deriv_const']

theorem Equilibrium.rise_support (hf : Equilibrium D W c q f) (ha : 0 < a) :
    tsupport (rise a ∘ f) ⊆ W := by
  refine (closure_minimal (t:={x | a ≤ f x}) ?_
    (isClosed_le continuous_const hf.continuous)).trans ?_
  · intro x hx
    by_contra hn
    exact hx (rise_low ha (le_of_not_ge hn))
  intro x hx
  by_contra hn
  exact ha.not_ge (le_trans hx (hf.zero _ hn).le)

theorem Equilibrium.rise_smooth (hf : Equilibrium D W c q f) (ho : IsOpen W) (ha : 0 < a) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (rise a ∘ f) := by
  intro x
  by_cases hx : x ∈ W
  · exact ((Capacity.rise_smooth a).contMDiff.contMDiffAt).comp x
      (hf.smooth.contMDiffAt (ho.mem_nhds hx))
  apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) x from
    contMDiffAt_const).congr_of_eventuallyEq
  exact notMem_tsupport_iff_eventuallyEq.mp fun ht => hx (hf.rise_support ha ht)

theorem Equilibrium.rise_lap [SigmaCompactSpace M] (hf : Equilibrium D W c q f) (ho : IsOpen W)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) (p : M) :
    0 ≤ D.laplacian (rise a ∘ f) p ∧
      (2 * a < f p → D.laplacian (rise a ∘ f) p = 0) := by
  by_cases hp : p ∈ W
  · obtain ⟨g,hg,he⟩ := extend_smooth ho hf.smooth isCompact_singleton (singleton_subset_iff.mpr hp)
    have he' := he p rfl
    have hl : D.laplacian g p = 0 := (D.laplacian_eq_of_eventuallyEq he'
      ((hf.smooth.contMDiffAt (ho.mem_nhds hp)).of_le (by simp))).trans (hf.harmonic p hp)
    rw [D.laplacian_eq_of_eventuallyEq (he'.symm.fun_comp (rise a))
      ((((Capacity.rise_smooth a).contMDiff.comp hg).contMDiffAt).of_le (by simp)),
      laplacian_comp D (Capacity.rise_smooth a) hg,hl,mul_zero,zero_add,he'.eq_of_nhds]
    refine ⟨mul_nonneg (rise_convex ha _) (sq_nonneg _),fun ht => ?_⟩
    rw [rise_flat ha ht,zero_mul]
  have hz := image_eq_zero_of_notMem_tsupport
    (fun ht => hp (hf.rise_support ha.1 (laplacian_support D _ ht)))
  exact ⟨hz.ge,fun _ => hz⟩

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

