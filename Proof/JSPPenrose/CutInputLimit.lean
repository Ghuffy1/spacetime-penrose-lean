import JSPPenrose.CutJetLimit
import JSPPenrose.CommonGradientHolder
import JSPPenrose.CutValueSubsequence
import JSPPenrose.CutJetNorm

/-! A value-convergent sequence with common jets converges in the intrinsic norm to another admissible input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutInputLimitMeas : MeasurableSpace M := borel M
local instance CutInputLimitBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem admissible_of_germs {G : M → ℝ} (off : ∀ p ∉ interior A.cut, G p = 0)
    (jets : ∀ p ∈ A.cut, CommonJetAt A.cut (fun _ : Unit => G) p) :
    ∃ Y : A.Input, Y.val.val = G := by
  let f : A.Field := ⟨G,common_jet_regular jets,off⟩
  have h : CutChartGradientHolder A.cut G := by
    intro e x r _ target
    have bound (p : M) (hp : p ∈ A.cut) :=
      A.bounded_jet_at (fun _ : Unit => f) p hp (jets p hp) (norm_nonneg f) (fun _ => le_rfl)
    obtain ⟨C,α,hα,_,hold⟩ := A.common_gradient_holder bound e target
    exact ⟨C,α,hα,hold ()⟩
  exact ⟨⟨f,h⟩,rfl⟩

theorem input_limit (F : ℕ → A.Input)
    (jets : ∀ p ∈ A.cut, CommonBoundedJetAt A.cut (fun i => (F i).val.val) p)
    {B : ℝ} (hb : 0 ≤ B) (size : ∀ i, ‖F i‖ ≤ B)
    (G : M → ℝ) (off : ∀ p ∉ interior A.cut, G p = 0)
    (h : TendstoUniformlyOn (fun i => (F i).val.val) G atTop A.cut) :
    ∃ Y : A.Input, Y.val.val = G ∧ Tendsto F atTop (𝓝 Y) := by
  have joint (p : M) (hp : p ∈ A.cut) := jet_with_limit hp (jets p hp) hb
    (fun i => (((F i).val.norm_le_iff hb).mp (size i) p hp).1) h
  obtain ⟨Y,rfl⟩ := A.admissible_of_germs off
    (fun p hp => (joint p hp).reindex (fun _ : Unit => none))
  let H (i : Option ℕ) := (withLimit F Y i).val
  have jets' (p : M) (hp : p ∈ A.cut) :
      CommonJetAt A.cut (fun i => (H i).val) p := by
    have eq : (fun i => (H i).val) = withLimit (fun i => (F i).val.val) Y.val.val := by
      funext i
      cases i <;> rfl
    rw [eq]
    exact joint p hp
  refine ⟨Y,rfl,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨δ,hδ,bound⟩ := A.norm_of_common_jets H jets' (ε/2) (half_pos he)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with i hi
  rw [dist_comm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  change dist (H none) (H (some i)) ≤ ε/2
  apply bound
  intro x hx
  change |Y.val.val x - (F i).val.val x| ≤ δ
  rw [← Real.dist_eq]
  exact (hi x hx).le

theorem common_jet_subsequence (F : ℕ → A.Input)
    (jets : ∀ p ∈ A.cut, CommonJetAt A.cut (fun i => (F i).val.val) p)
    {B : ℝ} (hb : 0 ≤ B) (size : ∀ i, ‖F i‖ ≤ B) :
    ∃ Y : A.Input, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 Y) := by
  have bounded (p : M) (hp : p ∈ A.cut) :=
    A.bounded_jet_at (fun i => (F i).val) p hp (jets p hp) hb size
  obtain ⟨G,off,φ,inc,h⟩ := A.cut_value_subsequence F bounded hb size
  obtain ⟨Y,_,converges⟩ := A.input_limit (F ∘ φ) (fun p hp => (bounded p hp).reindex φ)
    hb (fun i => size (φ i)) G off h
  exact ⟨Y,φ,inc,converges⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
