import JSPPenrose.ExhaustionBulkIntegral
import JSPPenrose.SourceInteriorLimit

/-! Local and compact-set convergence of the intrinsic source in the volume measure. -/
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

local instance PhysicalBulkMeas : MeasurableSpace M := borel M
local instance PhysicalBulkBorel : BorelSpace M := ⟨rfl⟩
variable {P}

def LocalLimit.bulkError (G : P.LocalLimit) (n : ℕ) (x : M) : ℝ :=
  |P.bulk (G.u n).F (G.u n).Z x - P.bulk G.F G.Z x|

theorem LocalLimit.bulk_reg (G : P.LocalLimit) {K : Set M} (hc : IsCompact K) :
    ∀ᶠ n in atTop, ContinuousOn (G.bulkError n) K ∧ IntegrableOn (G.bulkError n) K data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  filter_upwards [G.inside hc] with n hn
  have h : ContinuousOn (G.bulkError n) K := (((P.bulk_continuous (G.u n)).mono hn).sub
    G.continuous_bulk.continuousOn).abs
  exact ⟨h,h.integrableOn_compact hc⟩

theorem LocalLimit.bulk_local_limit (G : P.LocalLimit) (p : M) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      (∀ᶠ n in atTop, IntegrableOn (G.bulkError n) W data.volume) ∧
      Tendsto (fun n => ∫ x in W, G.bulkError n x ∂data.volume) atTop (𝓝 0) := by
  obtain ⟨c,_,h0,back,_,_,hg,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  obtain ⟨R,_,ht,hf,hz,r,hr,lt,hess⟩ := G.hessian_chart c h0 hg
  let D := ball (0 : SpatialPoint) r
  let K := c.chart.symm '' closedBall (0:SpatialPoint) r
  have ht' := (closedBall_subset_closedBall lt.le).trans ht
  have hD : D ⊆ c.chart.target := ball_subset_closedBall.trans ht'
  have hc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (c.chart.continuousOn_symm.mono ht')
  have sub : c.chart.symm '' D ⊆ K := image_mono ball_subset_closedBall
  refine ⟨c.chart.symm '' D,c.chart.isOpen_image_symm_of_subset_target isOpen_ball hD,
    ⟨0,mem_ball_self hr,back⟩,(G.bulk_reg hc).mono fun _ hi => hi.2.mono_set sub,?_⟩
  apply (G.weighted_integral c ht hf hz lt hess).congr'
  filter_upwards [G.bulk_reg hc] with n hn
  have cts := hn.1.comp (c.chart.continuousOn_symm.mono hD)
    (fun _ hx => sub (mem_image_of_mem _ hx))
  rw [response_chart_integral c data (fun y _ => P.geom.interior y) D isOpen_ball hD _ cts]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro x _
  simp only [LocalLimit.bulkError,SmoothCoordinateChart.weightedSource,
    ← mul_sub,abs_mul,abs_of_nonneg (c.volumeDensity_nonneg data x)]

theorem LocalLimit.bulk_limit (G : P.LocalLimit) {K : Set M} (hc : IsCompact K) :
    Tendsto (fun n => ∫ x in K, G.bulkError n x ∂data.volume) atTop (𝓝 0) := by
  classical
  choose W op hit reg lim using (fun p : K => G.bulk_local_limit p)
  obtain ⟨t,cover⟩ := hc.elim_finite_subcover W op (by
    intro p h
    exact mem_iUnion.mpr ⟨⟨p,h⟩,hit ⟨p,h⟩⟩)
  have limit : Tendsto (fun n => ∑ p ∈ t, ∫ x in W p, G.bulkError n x ∂data.volume)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum t (fun p _ => lim p)
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun x => abs_nonneg _) _ limit
  filter_upwards [G.bulk_reg hc,eventually_all_finset t |>.mpr fun p _ => reg p] with n hn hw
  let S := G.bulkError n
  let F (p : K) := (W p).indicator S
  have integrable (p : K) (hp : p ∈ t) : Integrable (F p) data.volume :=
    (integrable_indicator_iff (op p).measurableSet).mpr (hw p hp)
  have nn (p : K) (x : M) : 0 ≤ F p x :=
    indicator_nonneg (fun y _ => abs_nonneg _) x
  calc
    _ ≤ ∫ x in K, ∑ p ∈ t, F p x ∂data.volume := by
      apply setIntegral_mono_on hn.2
        (integrable_finsetSum _ fun p hp => (integrable p hp).integrableOn) hc.measurableSet
      intro x hx
      obtain ⟨p,hp'⟩ := mem_iUnion.mp (cover hx)
      obtain ⟨pt,mem⟩ := mem_iUnion.mp hp'
      exact (indicator_of_mem mem S).symm.le.trans (Finset.single_le_sum (f := fun p => F p x)
        (fun p _ => nn p x) pt)
    _ ≤ ∫ x, ∑ p ∈ t, F p x ∂data.volume :=
      setIntegral_le_integral (integrable_finsetSum _ integrable)
        (Eventually.of_forall fun x => Finset.sum_nonneg fun p _ => nn p x)
    _ = _ := by
      rw [integral_finsetSum _ integrable]
      exact Finset.sum_congr rfl fun p _ => integral_indicator (op p).measurableSet

end JSPPenrose.FixedProfileJet.ExhaustionData
