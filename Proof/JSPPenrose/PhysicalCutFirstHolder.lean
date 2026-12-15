import JSPPenrose.PhysicalCutHolder

/-! Hölder regularity of the second derivatives of the first field on each open truncation. -/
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


variable {P}

theorem Solution.first_holder (G : P.Solution) (c : SmoothCoordinateChart M)
    {R : ℝ} (hR : 0 < R) (ht : closedBall (0:SpatialPoint) R ⊆ c.chart.target)
    (hi : MapsTo c.chart.symm (closedBall 0 R) (interior (P.cut G.r)))
    (hf : CutField (G.F ∘ c.chart.symm) R)
    (hz : CutField (G.Z ∘ c.chart.symm) R)
    (i : SpatialIndex) :
    HolderAtZero (_root_.gradient (partialD i (G.F ∘ c.chart.symm))) := by
  let f := G.F ∘ c.chart.symm
  let z := G.Z ∘ c.chart.symm
  let A := fun x => (c.metricInCoordinates data x)⁻¹
  let d := density data c
  let T := c.tensorInCoordinates data
  let a := R / 2
  have ha : 0 < a := half_pos hR
  have haR : a < R := half_lt_self hR
  obtain ⟨C,α,hα,zhold⟩ := hz.holder haR
  obtain ⟨D,β,hβ,fhold⟩ := hf.holder haR
  obtain ⟨t,h₁,ht₁,_,γ,hγ,hγ₁,zg,fg⟩ := exists_common_gradient_holder_ball z f
    (ball 0 a) isOpen_ball 0 (mem_ball_self ha) a ha C D α β hα hβ
    (zhold.mono ball_subset_closedBall) (fhold.mono ball_subset_closedBall)
  let B := ball (0:SpatialPoint) t
  have sub : B ⊆ ball (0:SpatialPoint) R := ball_subset_ball (ht₁.trans haR).le
  have target := sub.trans (ball_subset_closedBall.trans ht)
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
  have cf := hf.regular.mono sub
  have cz := hz.regular.mono sub
  obtain ⟨r,hr,_,inside,H,pr,fo⟩ := exists_profile_joint_flux_holder P.n P.positive A T d z f
    B isOpen_ball regA regT regd cz cf pd C D γ hγ hγ₁ (zg.mono ball_subset_closedBall)
    (fg.mono ball_subset_closedBall) 0 (mem_ball_self h₁) t h₁ P.τ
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
  refine classical_joint_holder hr (fun x hx => c.scalar_contDiffAt_of_contMDiffAt_two G.F
    (target (hit hx)) (G.first_two (hi (ball_subset_closedBall (sub (hit hx)))))) hγ flux (P.force c f z)
    (smooth.mono (Set.prod_mono hit Subset.rfl)) (source.mono hit) (pr.mono ball_subset_closedBall)
    (fun k => (fo k).mono ball_subset_closedBall) (fun x hx => (ell x (hit hx)).1)
    (ell 0 (mem_ball_self h₁)).2 ?_ i
  apply weak_test_components cont
  intro φ hφ
  have bal := (P.flux_balance G c isOpen_ball (hit.trans target)
    (fun _ hy => hi (ball_subset_closedBall (sub (hit hy))))).2.2 φ hφ
  simpa only [flux,f,z,d,ExhaustionData.flux,metricViscousProfileFlux_eq,zero_smul,add_zero] using bal

end JSPPenrose.FixedProfileJet.ExhaustionData
