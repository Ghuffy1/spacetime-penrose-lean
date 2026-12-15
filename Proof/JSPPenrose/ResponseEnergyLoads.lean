import JSPPenrose.ResponseIntegral
import JSPPenrose.ResponseCoercivity

/-! Uniform estimates for the two parts of the actual load when tested against a bounded representative of a finite energy field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseEnergyLoadsMeas : MeasurableSpace M := borel M
local instance ResponseEnergyLoadsBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

def responseLoad (s : ℝ) (Z : A.Input) (e : A.ResponseEstimates s Z) :
    ContinuousIntrinsicMixedLoad (dataAt data s) (interior A.cut) :=
  original_cut_load (dataAt data s) (A.input s (A.scalar s Z).val Z.val.val) e

theorem response_drift_magnitude (B : ℝ) (hb : 0 ≤ B) :
    ∃ D ≥ (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
      ∀ e : A.ResponseEstimates s Z, ‖(A.responseLoad s Z e).magnitudeLp‖ ≤ D := by
  obtain ⟨C,hC,bd⟩ := A.response_load_bounds B hb
  let U := interior A.cut
  have hc : MemLp (U.indicator (fun _ => C)) 2 data.volume :=
    memLp_indicator_const 2 isOpen_interior.measurableSet.nullMeasurableSet C
      (Or.inr A.cut_volume_lt_top.ne)
  let b := hc.toLp (U.indicator (fun _ => C))
  refine ⟨‖b‖,norm_nonneg _,?_⟩
  intro s hs Z hZ e
  let L := A.responseLoad s Z e
  have hL : (L.magnitudeLp : M → ℝ) =ᵐ[data.volume] L.magnitude := L.drift_memLp.coeFn_toLp
  have small (x : M) (hx : x ∈ U) :
      data.tangentNorm x (-(A.responseDrift s Z x)) ≤ C := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    rw [data.tangentNorm_eq_bundle_norm, norm_neg,← data.tangentNorm_eq_bundle_norm]
    exact (bd s hs Z hZ x hx).2
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hL,hc.coeFn_toLp] with x hx hy
  change ‖(L.magnitudeLp : M → ℝ) x‖ ≤ ‖b x‖
  unfold b
  rw [hx,hy]
  change ‖U.indicator (fun y => data.tangentNorm y (-(A.responseDrift s Z y))) x‖ ≤ _
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu,indicator_of_mem hu,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (data.tangentNorm_nonneg x _),abs_of_pos hC]
    exact small x hu
  rw [indicator_of_notMem hu,indicator_of_notMem hu]

theorem response_bulk_action (s : ℝ) (Z : A.Input) (e : A.ResponseEstimates s Z)
    (v : IntrinsicH1 (dataAt data s) (interior A.cut) A.compactInterior)
    (hv : ∀ᵐ x ∂data.volume.restrict (interior A.cut), |valueMap (dataAt data s) A.compactInterior v x| ≤ 1) :
    |inner ℝ (A.responseLoad s Z e).bulkLp (valueMap (dataAt data s) A.compactInterior v)| ≤
      ∫ x in interior A.cut, |A.responseSource s Z x| ∂data.volume := by
  let g := valueMap (dataAt data s) A.compactInterior v
  let f := A.responseLoad s Z e
  have bulk : (f.bulkLp : M → ℝ) =ᵐ[data.volume] f.bulk := f.bulk_memLp.coeFn_toLp
  have cmp : inner ℝ f.bulkLp g =
      ∫ x in interior A.cut, -A.responseSource s Z x * g x ∂data.volume := by
    rw [L2.inner_def,← integral_indicator isOpen_interior.measurableSet]
    apply integral_congr_ae
    filter_upwards [bulk] with x hx
    rw [hx,Real.inner_apply]
    change (interior A.cut).indicator (fun y => -A.responseSource s Z y) x * g x = _
    by_cases hi : x ∈ interior A.cut
    · rw [indicator_of_mem hi,indicator_of_mem hi]
    rw [indicator_of_notMem hi,indicator_of_notMem hi,zero_mul]
  rw [cmp]
  have hl : MemLp (-A.responseSource s Z) 2 (data.volume.restrict (interior A.cut)) :=
    (memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).mp e.source_mem
  have hg : MemLp (g : M → ℝ) 2 (data.volume.restrict (interior A.cut)) :=
    (Lp.memLp g).restrict _
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (hl.integrable_mul hg).abs
    (A.response_source_integrable s Z).abs ?_)
  filter_upwards [hv] with x hx
  simp only [abs_mul,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
