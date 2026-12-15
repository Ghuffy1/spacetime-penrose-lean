import JSPPenrose.PhysicalCutSecondHolder

/-! Three derivatives of the first field on the interior of each finite cut. -/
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
variable {P}

theorem Solution.local_first_C3 (G : P.Solution) (c : SmoothCoordinateChart M)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (h0 : (0:SpatialPoint) ∈ c.chart.target) (hmetric : c.metricInCoordinates data 0 = 1)
    (i0 : c.chart.symm 0 ∈ interior (P.cut G.r)) :
    ContDiffAt ℝ 3 (G.F ∘ c.chart.symm) 0 := by
  obtain ⟨R,hR,ht,hi,hf,hz⟩ := G.patch c h0 hmetric i0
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
  have df := c.scalar_contDiffAt_of_contMDiffAt_two G.F h0 (G.first_two i0)
  have dz := c.scalar_contDiffAt_of_contMDiffAt_two G.Z h0 (G.second_C2 hp _ i0)
  have fh := G.first_holder c hR ht hi hf hz
  have zh := G.second_holder c hp hR ht hi hf hz
  let jets := fun x => (jetOf 1 z x,jetOf 1 f x)
  have jetreg : FirstHolder jets := (firstHolder_jet dz zh).pair (firstHolder_jet df fh)
  have mem : jets 0 ∈ jetDomain 1 B ×ˢ (univ : Set (Jet 1)) :=
    ⟨by simpa only [jets,jetDomain,Set.mem_preimage,basePoint_jetOf] using mem_ball_self hR,mem_univ _⟩
  have cts := (profileCoefficientJetFormula_contDiffOn P.n P.positive A T d B isOpen_ball
    regA regT regd pd P.τ).contDiffAt
      (((jetDomain_isOpen 1 isOpen_ball).prod isOpen_univ).mem_nhds mem)
  refine joint_three hr (fun x hx => c.scalar_contDiffAt_of_contMDiffAt_two G.F
    (target (hit hx)) (G.first_two (hi (ball_subset_closedBall (hit hx))))) fh flux (P.force c f z)
    (smooth.mono (Set.prod_mono hit Subset.rfl)) (source.mono hit) ?_ ?_ ?_
  · intro x hx
    obtain ⟨symm,m,hm,bd⟩ := ell x (hit hx)
    exact ⟨symm,fun v hv => (mul_pos hm (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).trans_le (bd v)⟩
  · apply (jetreg.comp (cts.of_le (by simp))).congr
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x:=(0:SpatialPoint)) hR)] with x hx
    exact (profileCoefficientJetFormula_actual P.n P.positive A T d z f B isOpen_ball
      regA regd cz pd P.τ hx).symm
  apply weak_test_components cont
  intro φ hφ
  have bal := (P.flux_balance G c isOpen_ball (hit.trans target)
    (fun _ hy => hi (ball_subset_closedBall (hit hy)))).2.2 φ hφ
  simpa only [flux,f,z,d,ExhaustionData.flux,metricViscousProfileFlux_eq,zero_smul,add_zero] using bal

theorem Solution.first_C3 (G : P.Solution) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) :
    ∀ p ∈ interior (P.cut G.r), ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 3 G.F p := by
  intro p hi
  obtain ⟨c,_,h0,back,src,zero,hg,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  have h : ContDiffAt ℝ 3 (G.F ∘ c.chart.symm) (c.chart p) := by
    rw [zero]
    exact G.local_first_C3 c hp h0 hg (back.symm ▸ hi)
  have chart := (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds src)).of_le
    (by norm_num : (3:ℕ∞ω) ≤ (⊤:ℕ∞))
  apply ((h.contMDiffAt).comp p chart).congr_of_eventuallyEq
  filter_upwards [c.chart.open_source.mem_nhds src] with x hx
  simp only [Function.comp_apply,c.chart.left_inv hx]

end JSPPenrose.FixedProfileJet.ExhaustionData
