import JSPPenrose.CutInputLimit

/-! A bounded set with common jets has compact closure in the actual input space. This proof does not require completeness of the ambient Hölder subspace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutInputCompactMeas : MeasurableSpace M := borel M
local instance CutInputCompactBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem compact_closure_by_sequences {X : Type*} [MetricSpace X] (S : Set X)
    (h : ∀ u : ℕ → X, (∀ i, u i ∈ S) → ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)) :
    IsCompact (closure S) := by
  rw [isCompact_iff_isSeqCompact]
  intro v hv
  let r := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu small using fun i => Metric.mem_closure_iff.mp (hv i) (r i) (by unfold r;positivity)
  obtain ⟨x,φ,inc,hφ⟩ := h u hu
  have lim : Tendsto (fun n => dist ((u ∘ φ) n) ((v ∘ φ) n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hr.comp inc.tendsto_atTop)
      (fun _ => dist_nonneg) (fun n => by
        rw [dist_comm]
        exact (small (φ n)).le)
  exact ⟨x,isClosed_closure.mem_of_tendsto hφ
      (Eventually.of_forall (fun i => subset_closure (hu (φ i)))),φ,inc,hφ.congr_dist lim⟩

theorem compact_input_closure (S : Set A.Input) {B : ℝ} (hb : 0 ≤ B) (size : ∀ Z ∈ S, ‖Z‖ ≤ B)
    (jets : ∀ p ∈ A.cut, CommonJetAt A.cut (fun Z : S => Z.val.val.val) p) :
    IsCompact (closure S) := by
  apply compact_closure_by_sequences
  intro F hF
  exact A.common_jet_subsequence F
    (fun p hp => (jets p hp).reindex (fun i => ⟨F i,hF i⟩)) hb (fun i => size _ (hF i))

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
