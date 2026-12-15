import JSPPenrose.ResponseLimitUnique
import JSPPenrose.CompactResponse

/-! The second solution operator is continuous in the intrinsic C¹ norm throughout the parameter interval. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ContinuousResponseMeas : MeasurableSpace M := borel M
local instance ContinuousResponseBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem continuousOn_response :
    ContinuousOn (fun i : ℝ × A.Input => A.nextField i.1 i.2) (Icc (0:ℝ) 4 ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro z
  let i := z.val
  apply Filter.tendsto_of_subseq_tendsto
  intro t ht
  let s (n : ℕ) := (t n).val
  have hs : Tendsto s atTop (𝓝 i) := (continuous_subtype_val.tendsto z).comp ht
  have time (n : ℕ) : (s n).1 ∈ Icc (0:ℝ) 4 := (t n).property.1
  have ht₂ : Tendsto (fun n => (s n).2) atTop (𝓝 i.2) := (continuous_snd.tendsto i).comp hs
  obtain ⟨B,hB,hball⟩ := (Metric.isBounded_range_of_tendsto _ ht₂).subset_ball_lt ‖i.2‖ 0
  have hb := (norm_nonneg _).trans hB.le
  have bd (n : ℕ) : ‖(s n).2‖ ≤ B :=
    (mem_ball_zero_iff.mp (hball (mem_range_self n))).le
  let Y (n : ℕ) := A.nextField (s n).1 (s n).2
  obtain ⟨H,_,φ,hφ,hY⟩ := (A.compact_response B hb).tendsto_subseq (x := Y)
    (fun n => subset_closure ⟨s n,⟨time n,mem_closedBall_zero_iff.mpr (bd n)⟩,rfl⟩)
  have eq := A.response_limit_unique (hs.comp hφ.tendsto_atTop) B hb z.property.1 hB.le
    (fun n => time (φ n)) (fun n => bd (φ n)) hY
  refine ⟨φ,?_⟩
  rw [eq] at hY
  exact hY

theorem continuousOn_return :
    ContinuousOn A.returnPath (Icc (0:ℝ) 1 ×ˢ univ) := by
  have h : Continuous (fun x : ℝ × A.Input => (timeParameter x.1,x.2)) := by
    unfold timeParameter
    fun_prop
  exact A.continuousOn_response.comp h.continuousOn (fun _ hx =>
    ⟨timeParameter_mem hx.1,mem_univ _⟩)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
