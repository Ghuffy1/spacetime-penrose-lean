import JSPPenrose.RestOuterBarrier
import JSPPenrose.SupportRegion
import JSPPenrose.ConstantTraceConstraints

/-! A single compact core and strict constraint margin for both signed searches, uniformly over small trace shifts. -/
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

variable [T2Space M] {m : ℝ}

structure SearchCore (data : SmoothInitialData M) (K : Set M) (a μ : ℝ) : Prop where
  compact : IsCompact K
  boundary : (𝓡∂ 3).boundary M ⊆ interior K
  width : 0 < a
  margin : 0 < μ
  shifted : ∀ (σ : HorizonSign) (c : ℝ), |c| ≤ a →
    ∀ p ∈ K, μ ≤ constraintMargin (data.traceShift σ c) p
  confine : ∀ (s k : ℝ), k ≤ 0 → ∀ D : Set M, IsCompact D →
    ExpansionBound data s k D → D ⊆ interior K

omit [T2Space M] in
theorem allowance_shift {a c : ℝ} (h : TraceAllowance data a)
    (hp : |c| ≤ a) (σ : HorizonSign) (p : M) :
    3/4 * constraintMargin data p ≤ constraintMargin (data.traceShift σ c) p := by
  have hn : |σ.factor| = 1 := by cases σ <;> simp [HorizonSign.factor]
  have ht := (le_abs_self (c * (σ.factor * data.intrinsicTrace data.secondFundamentalForm p)))
  rw [abs_mul,abs_mul,hn,one_mul] at ht
  have hl := ht.trans ((mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (h.2 p))
  unfold constraintMargin at hl ⊢
  rw [data.traceShift_energy,data.traceShift_momentumNormSq]
  nlinarith [sq_nonneg c]

variable [ConnectedSpace M]

theorem RestExterior.search_core (h : RestExterior data e m) :
    ∃ r > e.radius, ∃ a μ : ℝ, SearchCore data (e.outerTail r)ᶜ a μ := by
  obtain ⟨t,ht,hc⟩ := e.exists_radius_core_subset_interior_compl_outerTail data h.decay
  obtain ⟨r,hr,hf⟩ := ((eventually_ge_atTop t).and h.confinement).exists
  have hk := e.isCompact_compl_outerTail data h.decay (h.boundary.mono e.boundary_subset)
    (ht.le.trans hr)
  have hb := e.boundary_subset.trans (hc r hr)
  obtain ⟨p,_,hm⟩ := hk.exists_isMinOn (h.boundary.mono (hb.trans interior_subset))
    (constraint_margin_continuous data).continuousOn
  obtain ⟨a,ha⟩ := trace_allowance h.margin h.support
  refine ⟨r,ht.trans_le hr,a,3/4 * constraintMargin data p,hk,hb,ha.1,
    mul_pos (by norm_num) (h.margin p),?_,hf⟩
  intro σ c hl z hz
  exact (mul_le_mul_of_nonneg_left (hm hz) (by norm_num : (0:ℝ) ≤ 3/4)).trans
    (allowance_shift ha hl σ z)

end JSPPenrose.FixedProfileJet.ExhaustionData
