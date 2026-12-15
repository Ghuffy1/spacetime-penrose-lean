import JSPPenrose.BallJetLimit

/-! A uniform value limit inherits common chart jets with the entire converging sequence on the physical side of the cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutJetLimitMeas : MeasurableSpace M := borel M
local instance CutJetLimitBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

def withLimit {X : Type*} (F : ℕ → X) (G : X) : Option ℕ → X
  | none => G
  | some i => F i

omit [T2Space M] in
theorem jet_with_limit {D : Set M} {p : M} (hp : p ∈ D) {F : ℕ → M → ℝ} {G : M → ℝ}
    (jets : CommonBoundedJetAt D F p) {B : ℝ} (hb : 0 ≤ B) (size : ∀ i, |F i p| ≤ B)
    (lim : TendstoUniformlyOn F G atTop D) :
    CommonJetAt D (withLimit F G) p := by
  obtain ⟨e,src,R,hR,α,hα,K,hK,L,hL,germs⟩ := jets
  choose w reg agree osc der lip using germs
  let x := e.chart p
  have values (i : ℕ) : |w i x| ≤ B := by
    have he : F i p = w i x :=
      agree i ⟨⟨src,show x ∈ ball x R from mem_ball_self hR⟩,hp⟩
    rw [← he]
    exact size i
  obtain ⟨u,hu,est,φ,inc,hφ⟩ := CompactFlatHessian.ball_jet_limit hR hα hL hb w reg values osc der lip
  have sub : ball x (R/2) ⊆ ball x R := ball_subset_ball (half_le_self hR.le)
  let V := e.representativeNeighborhood (ball x (R/2)) ∩ D
  have eq (i : ℕ) (q : M) (hq : q ∈ V) : F i q = w i (e.chart q) :=
    agree i ⟨⟨hq.1.1,sub hq.1.2⟩,hq.2⟩
  refine ⟨e,src,R/2,half_pos hR,α,hα,K,hK,?_⟩
  rintro (_|i)
  · refine ⟨u,hu,?_,est⟩
    intro q hq
    have hf : Tendsto (fun n => F (φ n) q) atTop (𝓝 (G q)) :=
      (lim.tendsto_at hq.2).comp inc.tendsto_atTop
    have hg : Tendsto (fun n => w (φ n) (e.chart q)) atTop (𝓝 (u (e.chart q))) :=
      hφ.tendsto_at hq.1.2
    exact tendsto_nhds_unique (hf.congr' (Eventually.of_forall fun n => eq (φ n) q hq)) hg
  · exact ⟨w i,(reg i).mono sub,fun {q} hq => eq i q hq,fun y hy z hz => osc i y (sub hy) z (sub hz)⟩

omit [T2Space M] in
theorem CommonJetAt.reindex {ι κ : Type*} {D : Set M} {p : M} {F : ι → M → ℝ}
    (jets : CommonJetAt D F p) (f : κ → ι) : CommonJetAt D (fun j => F (f j)) p := by
  obtain ⟨e,src,r,hr,α,hα,K,hK,w⟩ := jets
  exact ⟨e,src,r,hr,α,hα,K,hK,fun j => w (f j)⟩

omit [T2Space M] in
theorem CommonBoundedJetAt.reindex {ι κ : Type*} {D : Set M} {p : M} {F : ι → M → ℝ}
    (jets : CommonBoundedJetAt D F p) (f : κ → ι) : CommonBoundedJetAt D (fun j => F (f j)) p := by
  obtain ⟨e,src,r,hr,α,hα,K,hK,L,hL,w⟩ := jets
  exact ⟨e,src,r,hr,α,hα,K,hK,L,hL,fun j => w (f j)⟩

theorem common_jet_regular {D : Set M} {G : M → ℝ}
    (jets : ∀ p ∈ D, CommonJetAt D (fun _ : Unit => G) p) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 G D := by
  intro p hp
  obtain ⟨e,src,R,hR,_,_,_,_,germ⟩ := jets p hp
  obtain ⟨w,reg,agree,_⟩ := germ ()
  have hit : e.chart p ∈ ball (e.chart p) R := mem_ball_self hR
  have hw := (reg.contDiffAt (isOpen_ball.mem_nhds hit)).contMDiffAt
  have hc := (e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds src)).of_le (by
    norm_num : (1:ℕ∞ω) ≤ ∞)
  apply (hw.comp p hc).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
  have near := (e.isOpen_representativeNeighborhood (isOpen_ball (x := e.chart p) (ε := R))).mem_nhds ⟨src,hit⟩
  exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds near) self_mem_nhdsWithin) agree

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
