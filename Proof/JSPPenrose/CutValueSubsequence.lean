import JSPPenrose.CutValueEnergy
import JSPPenrose.CompactC1JetCompactness

/-! Uniform convergence of a subsequence on the entire cut, using a common value modulus in local charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutValueSubsequenceMeas : MeasurableSpace M := borel M
local instance CutValueSubsequenceBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open scoped BoundedContinuousFunction

theorem cut_value_subsequence (F : ℕ → A.Input)
    (jets : ∀ p ∈ A.cut, CommonBoundedJetAt A.cut (fun i => (F i).val.val) p)
    {B : ℝ} (hb : 0 ≤ B) (size : ∀ i, ‖F i‖ ≤ B) :
    ∃ G : M → ℝ, (∀ q ∉ interior A.cut, G q = 0) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun i => (F (φ i)).val.val) G atTop A.cut := by
  classical
  let : CompactSpace A.cut := isCompact_iff_compactSpace.mp A.compact
  let equiv := ContinuousMap.isometryEquivBoundedOfCompact A.cut ℝ
  let f (i : ℕ) : C(A.cut,ℝ) := ⟨fun x => (F i).val.val x,
    ((A.decode (F i)).property.continuous A.compact.isClosed).comp continuous_subtype_val⟩
  let g (i : ℕ) := equiv (f i)
  have bd (v : A.cut →ᵇ ℝ) (x : A.cut) (hv : v ∈ range g) : v x ∈ closedBall (0:ℝ) B := by
    obtain ⟨i,rfl⟩ := hv
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
    exact (((F i).val.norm_le_iff hb).mp (size i) x x.2).1
  have equi : Equicontinuous (fun v : range g => (v.val : A.cut → ℝ)) := by
    intro p
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε he
    obtain ⟨U,op,hit,h⟩ := (jets p p.2).modulus p.2 ε he
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (op.mem_nhds hit)] with x hx
    rintro ⟨v,i,rfl⟩
    rw [dist_comm,Real.dist_eq]
    exact h i x ⟨hx,x.2⟩
  have cpt := BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℝ) B)
    (isCompact_closedBall _ _) (range g) bd equi
  obtain ⟨y,_,φ,inc,hφ⟩ := cpt.tendsto_subseq (x := g)
    (fun i => subset_closure (mem_range_self i))
  let u := equiv.symm y
  have ht : Tendsto (f ∘ φ) atTop (𝓝 u) := by
    have h := (equiv.symm.continuous.tendsto y).comp hφ
    simpa only [g,Function.comp_def,IsometryEquiv.symm_apply_apply] using h
  have uniform := ContinuousMap.tendsto_iff_tendstoUniformly.mp ht
  let G (q : M) := if h : q ∈ A.cut then u ⟨q,h⟩ else 0
  refine ⟨G,?_,φ,inc,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · intro q hq
    by_cases h : q ∈ A.cut
    · have e : Tendsto (fun i => (F (φ i)).val.val q) atTop (𝓝 (u ⟨q,h⟩)) := uniform.tendsto_at _
      have he : (fun i => (F (φ i)).val.val q) = fun _ : ℕ => (0:ℝ) :=
        funext (fun i => (F (φ i)).val.off q hq)
      rw [he] at e
      simpa only [G,dite_eq_left h] using tendsto_nhds_unique e tendsto_const_nhds
    simp [G,h]
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp uniform ε he] with n hn
  intro q hq
  rw [show G q = u ⟨q,hq⟩ from dite_eq_left hq]
  exact hn ⟨q,hq⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
