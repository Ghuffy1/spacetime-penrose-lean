import JSPPenrose.BrayHalfApproximation

/-! Unrestricted exterior test functions and compactly varying multipliers. -/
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

local instance BrayHalfSpectralDatumMeas : MeasurableSpace M := borel M
local instance BrayHalfSpectralDatumBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Datum.mul (hf : Datum Ω f) (hg : Datum Ω g) : Datum Ω (fun x => f x * g x) := by
  obtain ⟨K,hK,h₁⟩ := hf.tail
  obtain ⟨L,hL,h₂⟩ := hg.tail
  refine ⟨hf.smooth.mul hg.smooth,tsupport_mul_subset_left.trans hf.inside,
    K ∪ L,hK.union hL,fun x hx hn => ?_⟩
  rw [h₁ x hx (fun h => hn (.inl h)),h₂ x hx (fun h => hn (.inr h)),one_mul]

theorem Datum.relaxed (hf : Datum Ω f) (ho : IsOpen Ω)
    (hoff : Disjoint (tsupport f) K) (D : SmoothInitialData M) :
    dirichlet D Ω K ≤ energy D f := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨a,ha,he⟩ := select_trim D hf.smooth (hf.finite ho D) hε
  have ht := hf.comp (trim_smooth a) (trim_zero ha) (trim_one ha)
  apply lt_of_le_of_lt _ he
  refine dirichlet_le ⟨ht.endCutoff (fun x => trim_bounds ha _),ht.finite ho D,hoff.mono_left ?_⟩
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by rw [comp_apply,image_eq_zero_of_notMem_tsupport hn,trim_zero ha])

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Datum.bounded (hw : Datum Ω w) : ∃ C > (0:ℝ), ∀ x, |w x| ≤ C := by
  obtain ⟨K,hK,h⟩ := hw.tail
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hw.smooth.continuous.continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun x => ?_⟩
  by_cases hx : x ∈ K
  · simpa [Real.norm_eq_abs] using (hC x hx).trans (le_max_right 1 C)
  by_cases hs : x ∈ Ω
  · rw [h _ (subset_closure hs) hx,abs_one]
    exact le_max_left _ _
  rw [hw.zero _ hs,abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

theorem Datum.pair_compact (hw : Datum Ω w) (ho : IsOpen Ω)
    (D : SmoothInitialData M) (g : M → ℝ) :
    HasCompactSupport (pairing D g w) := by
  obtain ⟨K,hK,h⟩ := hw.const ho
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  obtain ⟨a,ha⟩ := h x hn
  apply hx
  rw [pairing,mvfderiv_eq_of_eventuallyEq ha,mvfderiv_const]
  rfl

theorem Datum.pair_int (hw : Datum Ω w) (ho : IsOpen Ω) (D : SmoothInitialData M)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) : Integrable (pairing D g w) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  exact (pairing_continuous D hg hw.smooth).integrable_of_hasCompactSupport
    (hw.pair_compact ho D g)

theorem Datum.square_int (hw : Datum Ω w) (ho : IsOpen Ω) (D : SmoothInitialData M)
    (hg : Continuous g) : Integrable (fun x => g x * speed D w x ^ 2) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have h := D.defining_gradient_norm_continuous _ hw.smooth
  simp_rw [sq]
  exact (hg.mul (h.mul h)).integrable_of_hasCompactSupport
    (hw.compact_speed ho D).mul_right.mul_left

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

