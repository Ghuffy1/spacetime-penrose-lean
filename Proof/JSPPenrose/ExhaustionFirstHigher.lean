import JSPPenrose.ExhaustionFirstC3
import JSPPenrose.HigherJointGain

/-! Gaining one Hölder derivative of the first field from the two first jets in a normal chart. -/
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


open VectorWeakChain FiniteJetCalculus
variable {P} {n : ℕ}

theorem LocalLimit.first_higher (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (h0 : (0:SpatialPoint) ∈ c.chart.target) (hmetric : c.metricInCoordinates data 0 = 1)
    (af : HigherHolder (n+2) (G.F ∘ c.chart.symm))
    (az : HigherHolder (n+2) (G.Z ∘ c.chart.symm)) :
    HigherHolder (n+3) (G.F ∘ c.chart.symm) := by
  obtain ⟨R,hR,ht,hf,hz⟩ := G.normal_jets c h0 hmetric
  let f := G.F ∘ c.chart.symm
  let z := G.Z ∘ c.chart.symm
  let A := fun x => (c.metricInCoordinates data x)⁻¹
  let d := density data c
  let T := c.tensorInCoordinates data
  let B := ball (0:SpatialPoint) R
  have target : B ⊆ c.chart.target := ball_subset_closedBall.trans ht
  have cf := hf.regular
  have cz := hz.regular
  have regA : ContDiffOn ℝ (⊤:ℕ∞) A B := fun x hx =>
    (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (target hx))
      (c.metricInCoordinates_posDef data (target hx)).det_pos.ne').contDiffWithinAt
  have regd : ContDiffOn ℝ (⊤:ℕ∞) d B := by
    intro x hx
    have entry (i j : SpatialIndex) : ContDiffAt ℝ (⊤:ℕ∞)
        (fun y => c.metricInCoordinates data y i j) x :=
      (tensorEntryMap i j).contDiff.contDiffAt.comp x (c.metricInCoordinates_contDiffAt data (target hx))
    exact ((contDiffAt_tensor_det entry).sqrt
      (c.metricInCoordinates_posDef data (target hx)).det_pos.ne').contDiffWithinAt
  have regT : ContDiffOn ℝ (⊤:ℕ∞) T B := fun x hx =>
    (c.tensorInCoordinates_contDiffAt data (target hx)).contDiffWithinAt
  have pd : ∀ x ∈ B, (A x).PosDef := fun _ hx => (c.metricInCoordinates_posDef data (target hx)).inv
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hlt : r < R := half_lt_self hR
  have inside : closedBall (0:SpatialPoint) r ⊆ B := closedBall_subset_ball hlt
  let flux := fun q : SpatialPoint × SpatialPoint =>
    metricProfileFlux P.n P.positive (frame data c) d z q.1 q.2
  have hit : ball (0:SpatialPoint) r ⊆ B := ball_subset_closedBall.trans inside
  obtain ⟨smooth,ell⟩ := joint_profile_coercive P.n P.positive A d z f isOpen_ball
    regA regd cz pd (fun _ hx => Real.sqrt_pos.mpr (c.metricInCoordinates_posDef data (target hx)).det_pos)
  have source := metricProfileSource_firstJet_continuousOn P.n P.positive A T d z f
    B isOpen_ball regA regT regd cz cf pd P.τ
  have hg : ContinuousOn (_root_.gradient f) B :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (cf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have cont : ContinuousOn (fun x => flux (x,_root_.gradient f x)) (closedBall 0 r) :=
    smooth.continuousOn.comp (continuousOn_id.prodMk (hg.mono inside)) (fun x hx => ⟨inside hx,mem_univ _⟩)
  let jets := fun x => (jetOf 1 z x,jetOf 1 f x)
  have jetreg : HigherHolder (n+1) jets := az.jet.pair af.jet
  have mem : jets 0 ∈ jetDomain 1 B ×ˢ (univ : Set (Jet 1)) :=
    ⟨by simpa only [jets,jetDomain,Set.mem_preimage,basePoint_jetOf] using mem_ball_self hR,mem_univ _⟩
  have cts := (profileCoefficientJetFormula_contDiffOn P.n P.positive A T d B isOpen_ball
    regA regT regd pd P.τ).contDiffAt
      (((jetDomain_isOpen 1 isOpen_ball).prod isOpen_univ).mem_nhds mem)
  refine joint_higher_gain hr (fun x hx => c.scalar_contDiffAt_of_contMDiffAt_two G.F
    (target (hit hx)) (G.first_equation.1 _)) af flux (P.force c f z)
    (smooth.mono (Set.prod_mono hit Subset.rfl)) (source.mono hit) ?_ ?_ ?_
  · intro x hx
    obtain ⟨symm,m,hm,bd⟩ := ell x (hit hx)
    exact ⟨symm,fun v hv => (mul_pos hm (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).trans_le (bd v)⟩
  · apply (jetreg.comp cts).congr
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x:=(0:SpatialPoint)) hR)] with x hx
    exact (profileCoefficientJetFormula_actual P.n P.positive A T d z f B isOpen_ball
      regA regd cz pd P.τ hx).symm
  apply weak_test_components cont
  intro φ hφ
  have bal := G.first_balance c hlt ht hf hz φ hφ
  simpa only [flux,f,z,d,ExhaustionData.flux,metricViscousProfileFlux_eq,zero_smul,add_zero] using bal

end JSPPenrose.FixedProfileJet.ExhaustionData
