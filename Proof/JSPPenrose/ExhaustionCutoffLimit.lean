import JSPPenrose.ExhaustionFluxCutoff
import JSPPenrose.ExhaustionGlobalBalance

/-! Convergence to the exact closed cut from exterior annuli. No assumption on the volume of the bounding spheres is required. -/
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

local instance ExhaustionCutoffLimitMeas : MeasurableSpace M := borel M
local instance ExhaustionCutoffLimitBorel : BorelSpace M := ⟨rfl⟩


omit [T2Space M] in
theorem cutoff_limit (R : ℝ) (f : M → ℝ) (p : M) :
    Tendsto (fun d : ℝ => f p * P.radialCutoff R d p)
      (𝓝[>] 0) (𝓝 ((P.cut R).indicator f p)) := by
  by_cases hp : p ∈ P.cut R
  · rw [indicator_of_mem hp]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [P.cutoff_inside (R:=R) (d:=d) hd hp,mul_one]
  rw [indicator_of_notMem hp]
  obtain ⟨a,ha,ha'⟩ : ∃ a > (0:ℝ), p ∉ P.cut (R+a) := by
    rcases not_not.mp hp with ⟨h,k⟩|⟨h,k⟩
    · simp only [mem_ofPred_eq] at k
      exact ⟨(‖P.c.chart p‖-R)/2,by linarith,fun ht => ht (Or.inl ⟨h,by simp only [mem_ofPred_eq]; linarith⟩)⟩
    · simp only [mem_ofPred_eq] at k
      exact ⟨(‖P.b.chart p‖-R)/2,by linarith,fun ht => ht (Or.inr ⟨h,by simp only [mem_ofPred_eq]; linarith⟩)⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with d hd h
  have out : p ∉ P.cut (R+d) := fun hm => ha' (P.cuts_grow (by gcongr) hm)
  rw [P.cutoff_outside (R:=R) (d:=d) hd out,mul_zero]

theorem integral_cutoff_limit {R : ℝ} (hR : P.baseRadius < R) {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun d : ℝ => ∫ p, f p * P.radialCutoff R d p ∂data.volume)
      (𝓝[>] 0) (𝓝 (∫ p in P.cut R, f p ∂data.volume)) := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  let K := P.cut (R+1)
  have hk : IsCompact K := P.cut_compact _
  have hb : Integrable (K.indicator (fun p => ‖f p‖)) data.volume :=
    (integrable_indicator_iff hk.measurableSet).mpr
      (hf.norm.continuousOn.integrableOn_compact hk)
  rw [← integral_indicator (P.cut_compact R).measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb
    (Eventually.of_forall (P.cutoff_limit R f))
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact (hf.mul (P.cutoff_smooth hR.le hd).continuous).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with d hd h
  apply Eventually.of_forall
  intro p
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp,norm_mul,Real.norm_eq_abs (P.radialCutoff _ _ _),
      abs_of_nonneg (P.cutoff_range R d p).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (P.cutoff_range R d p).2
  have out : p ∉ P.cut (R+d) := fun hm => hp (P.cuts_grow (add_le_add_right (le_of_lt h) R) hm)
  rw [indicator_of_notMem hp,P.cutoff_outside (R:=R) (d:=d) hd out,mul_zero,norm_zero]

end JSPPenrose.FixedProfileJet.ExhaustionData
