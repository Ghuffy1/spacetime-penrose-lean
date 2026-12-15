import JSPPenrose.PhysicalTraceBackground
import JSPPenrose.ExteriorCapDecay
import JSPPenrose.PhysicalAxialRegion

/-! Power decay and common compact containment of nonzero trace levels for varying capillarity and lapse profiles. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem uniform_trace_power (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ Q : ExhaustionData data,
      e ∈ ({Q.c,Q.b}:Set (SmoothCoordinateChart M)) → ∀ G : Q.LocalLimit, ∀ y : SpatialPoint,
        r ≤ ‖y‖ → |Q.τ * G.F (e.chart.symm y)| ≤ C * radial d y := by
  obtain ⟨A,hA,tr⟩ := global_trace_bound data P.geom.tensor_support
  obtain ⟨r,hr,h⟩ := end_radial_condition he hd hd'
  have ht : 0 < A+1 := by positivity
  refine ⟨(A+1)*r^d,mul_pos ht (Real.rpow_pos_of_pos hr _),r,hr,?_⟩
  intro Q he' G y hy
  refine cap_decay (D:=Q.endParameters) (U:=Q.endFields e G.F G.Z) hr ht hd
    Q.hτ (G.first_vanishes he') (fun x => (G.scaled_trace_bound hA tr
      (e.chart.symm x)).trans (le_add_of_nonneg_right zero_le_one)) ?_ y hy
  intro x hx
  obtain ⟨hc,hk,ha⟩ := h x hx
  exact ⟨ha,e.metricInCoordinates_posDef data hc,
    e.scalar_contDiffAt_of_contMDiffAt_two _ hc (G.first_equation.1 _),G.end_trace e hc hk⟩

theorem uniform_trace_tail (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {a : ℝ} (ha : 0 < a) :
    ∃ R > (0:ℝ), ∀ Q : ExhaustionData data, e ∈ ({Q.c,Q.b}:Set (SmoothCoordinateChart M)) →
      ∀ G : Q.LocalLimit, ∀ y ∈ chartOuterTail e R, |Q.τ * G.F y| < a := by
  obtain ⟨C,_,r,hr,h⟩ := uniform_trace_power he (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have ht := (radial_zero (show (0:ℝ) < 1/2 by norm_num)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨K,hK,hsmall⟩ := mem_cocompact.mp (ht.eventually_lt_const ha)
  obtain ⟨s,_,hs⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨max r s,lt_max_of_lt_left hr,?_⟩
  rintro Q hq G y ⟨hy,hout⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (show max r s < ‖e.chart y‖ from hout)
  have h₃ := h Q hq G (e.chart y) h₁.le
  rw [e.chart.left_inv hy] at h₃
  exact h₃.trans_lt (hsmall (show e.chart y ∉ K from fun hh => h₂.not_ge (hs _ hh)))

theorem compact_trace_levels (P : ExhaustionData data) {a : ℝ} (ha : 0 < a) :
    ∃ K : Set M, IsCompact K ∧ ∀ Q : ExhaustionData data, Q.c = P.c → Q.b = P.b →
      ∀ G : Q.LocalLimit, ∀ y : M, a ≤ |Q.τ * G.F y| → y ∈ K := by
  obtain ⟨R,_,h₁⟩ := uniform_trace_tail (P:=P) (e:=P.c) (by simp) ha
  obtain ⟨S,_,h₂⟩ := uniform_trace_tail (P:=P) (e:=P.b) (by simp) ha
  refine ⟨P.cut (max R S),P.cut_compact _,?_⟩
  intro Q hc hb G y hy h
  rcases h with ⟨hx,hz⟩|⟨hx,hz⟩
  · exact hy.not_gt (h₁ Q (by simp [hc]) G y ⟨hx,(max_lt_iff.mp (show max R S < ‖P.c.chart y‖ from hz)).1⟩)
  · exact hy.not_gt (h₂ Q (by simp [hb]) G y ⟨hx,(max_lt_iff.mp (show max R S < ‖P.b.chart y‖ from hz)).2⟩)

end JSPPenrose.FixedProfileJet.ExhaustionData
