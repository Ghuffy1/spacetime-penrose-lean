import JSPPenrose.ExhaustionCoordinates
import JSPPenrose.ExhaustionAscoli

/-! The fields have a common local modulus of continuity beyond a point-dependent radius. -/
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


def values (u : P.Solution) (x : M) : ℝ × ℝ := (u.F x,u.Z x)

theorem oscillation (p : M) (ε : ℝ) (he : 0 < ε) :
    ∃ V ∈ 𝓝 p, ∃ L : ℝ, ∀ u : P.Solution, L ≤ u.r →
      ∀ q ∈ V, dist (P.values u q) (P.values u p) < ε := by
  let e := interiorSmoothCoordinateChart p
  have hp : p ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source (P.geom.interior p)
  let x := e.chart p
  obtain ⟨a,ha,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.chart.open_target.mem_nhds (e.chart.map_source hp))
  let D := closedBall x a
  obtain ⟨H,hH,L,bd⟩ := P.uniform_chart e (isCompact_closedBall x a) sub
  let r := min a (ε/H)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨e.chart.source ∩ e.chart ⁻¹' ball x r,
    inter_mem (e.chart.open_source.mem_nhds hp) ((e.chart.continuousAt hp).preimage_mem_nhds
      (ball_mem_nhds x hr)),L,?_⟩
  intro u hu q hq
  have hq' : dist (e.chart q) x < r := hq.2
  have hqD : e.chart q ∈ D := mem_closedBall.mpr (hq'.le.trans (min_le_left _ _))
  have hxD : x ∈ D := mem_closedBall_self ha.le
  have lt : H * ‖e.chart q - x‖ < ε := by
    rw [mul_comm,← dist_eq_norm]
    exact (lt_div_iff₀ hH).mp (hq'.trans_le (min_le_right _ _))
  have bound (f : M → ℝ)
      (reg : ∀ y ∈ D, DifferentiableAt ℝ (f ∘ e.chart.symm) y)
      (size : ∀ y ∈ D, ‖fderiv ℝ (f ∘ e.chart.symm) y‖ ≤ H) : dist (f q) (f p) < ε := by
    have h := (convex_closedBall x a).norm_image_sub_le_of_norm_fderiv_le reg size hxD hqD
    simpa only [Function.comp_apply,x,e.chart.left_inv hp,e.chart.left_inv hq.1,dist_eq_norm]
      using h.trans_lt lt
  rw [Prod.dist_eq]
  exact max_lt (bound u.F (fun y hy => (bd u hu y hy).2.1.differentiableAt (by norm_num))
    (fun y hy => (bd u hu y hy).2.2.2.2.2.1))
    (bound u.Z (fun y hy => (bd u hu y hy).2.2.1.differentiableAt one_ne_zero)
      (fun y hy => (bd u hu y hy).2.2.2.2.2.2))

theorem value_compactness (u : ℕ → P.Solution) (esc : Tendsto (fun n => (u n).r) atTop atTop) :
    ∃ g : M → ℝ × ℝ, Continuous g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n => P.values (u (φ n))) g atTop := by
  let : SecondCountableTopology M :=
    second_countable_of_two_end_cut P.c P.b 1 1 (P.cut_compact 1)
  apply subsequence_of_local_oscillation (fun n => P.values (u n))
  · intro p
    obtain ⟨B,_,L,bd⟩ := P.uniform_on_compact (isCompact_singleton (x := p))
    refine ⟨closedBall (0 : ℝ × ℝ) B,isCompact_closedBall _ _,?_⟩
    filter_upwards [esc.eventually (eventually_ge_atTop L)] with n hn
    obtain ⟨f,z,_⟩ := (bd (u n) hn).2 p (mem_singleton _)
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    exact max_le (by simpa [values] using f) (by simpa [values] using z)
  intro p ε he
  obtain ⟨V,hV,L,h⟩ := P.oscillation p ε he
  exact ⟨V,hV,(esc.eventually (eventually_ge_atTop L)).mono (fun n hn => h (u n) hn)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
