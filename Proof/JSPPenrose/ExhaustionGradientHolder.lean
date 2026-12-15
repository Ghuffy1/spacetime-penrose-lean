import JSPPenrose.ExhaustionNormalRadius

/-! Simultaneous interior Hölder moduli for the two gradients, uniform over the radius exhaustion. -/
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


theorem normal_gradient_holder (c : SmoothCoordinateChart M)
    (h0 : (0:SpatialPoint) ∈ c.chart.target) (hg : c.metricInCoordinates data 0 = 1) :
    ∃ r > (0:ℝ), closedBall (0:SpatialPoint) r ⊆ c.chart.target ∧
      ∃ α > (0:ℝ), α < 1 ∧ ∃ H ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∃ L : ℝ,
      ∀ u : P.Solution, L ≤ u.r → ∀ x ∈ closedBall (0:SpatialPoint) r,
      ∀ y ∈ closedBall (0:SpatialPoint) r,
        ‖fderiv ℝ (u.F ∘ c.chart.symm) x - fderiv ℝ (u.F ∘ c.chart.symm) y‖ ≤ H*dist x y^α ∧
        ‖fderiv ℝ (u.Z ∘ c.chart.symm) x - fderiv ℝ (u.Z ∘ c.chart.symm) y‖ ≤ C*dist x y^(1/4:ℝ) := by
  obtain ⟨a,ha,ht⟩ := nhds_basis_closedBall.mem_iff.mp (c.chart.open_target.mem_nhds h0)
  let K := closedBall (0:SpatialPoint) a
  obtain ⟨B,hB,ν,hν,A,L,background⟩ := P.uniform_trace_background c
    (isCompact_closedBall _ _) ⟨0,mem_closedBall_self ha.le⟩ ht
  obtain ⟨α,hα,hα1,eF,heF,rF,hrF,fs⟩ := pre_radius_first_trace_regularities (M:=M)
    P.n (-P.ε) A B B ν B B P.positive hB.le hB.le hν hB.le hB
  obtain ⟨eZ,heZ,rZ,hrZ,zs⟩ := tensor_path_weak_second_gradient_quarter_holder (M:=M)
    P.n (-P.ε) A B B ν B B (max P.κ 1) P.δ P.τ P.ε P.size P.positive hB.le hB.le hν
    hB.le hB (zero_le_one.trans (le_max_right _ _)) P.penalty P.pen
  obtain ⟨R,hR,hRt,hR1,hU,close⟩ := normal_radius c h0 hg (closedBall_mem_nhds _ ha)
    (min eF eZ) (min rF rZ) (lt_min heF heZ) (lt_min hrF hrZ)
  let U := ball (0:SpatialPoint) (3*R)
  have hu : U ⊆ c.chart.target := hU.trans ht
  have hv : closedBall (0:SpatialPoint) (2*R) ⊆ U := closedBall_subset_ball (by linarith)
  obtain ⟨H,hH,_,_,_,_,freg⟩ := fs R hR (hRt.trans (min_le_left _ _)) c data K
    (isCompact_closedBall _ _) ht
  obtain ⟨r,hr,hrR,C,hC,zreg⟩ := zs R hR (hRt.trans (min_le_right _ _)) c data K
    (isCompact_closedBall _ _) ht
  have small : closedBall (0:SpatialPoint) (r/2) ⊆ U := closedBall_subset_ball (by linarith)
  have hint : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x := fun x _ => P.geom.interior x
  have comp (f : M → ℝ) (hf : Continuous f) : ContinuousOn (f ∘ c.chart.symm) U :=
    hf.comp_continuousOn (c.chart.continuousOn_symm.mono hu)
  obtain ⟨hρ,h₀,h₁,_⟩ := P.weights
  refine ⟨r/2,half_pos hr,small.trans hu,α,hα,hα1,H,hH,C,hC,L,?_⟩
  intro u hL
  obtain ⟨inside,first,second,bg⟩ := background u hL
  have hi := fun y (hy : y ∈ U) => inside y (hU hy)
  have hf := fun y (hy : y ∈ U) => first y (hU hy)
  have f := (freg (P.cut u.r) u.F u.Z 1 P.τ U hint isOpen_ball hu hi hf (second.mono hU)
    (le_of_eq abs_one) (P.first_trace u) (fun y hy => bg y (hU hy) _
      ((close y hy).le.trans (min_le_left _ _)))).1
  specialize zreg 0 (P.cut u.r) u.F u.Z 1 0 U 0 P.ρ (P.weight 4) (P.weight (2*P.β))
  rw [physical_parameter] at zreg
  have z := zreg hint isOpen_ball hu hi hf (second.mono hU) (le_of_eq abs_one)
    (P.first_trace u) u.equations.interior_equation ⟨le_rfl,by norm_num⟩
    (comp _ hρ) (comp _ h₀) (comp _ h₁) (fun y _ => P.uniform_weight_bounds _)
    (fun y hy => bg y (hU hy) _ ((close y hy).le.trans (min_le_right _ _)))
    hv (hv.trans hU)
  have sub (x : SpatialPoint) (hx : x ∈ closedBall (0:SpatialPoint) (r/2)) :
      closedBall x R ⊆ U := by
    apply Subset.trans _ hv
    apply closedBall_subset_closedBall'
    linarith only [mem_closedBall.mp hx,hrR,hR]
  intro x hx y hy
  have dxy : dist x y ≤ r := by
    have h := dist_triangle x 0 y
    rw [dist_comm (0:SpatialPoint) y] at h
    linarith only [h,mem_closedBall.mp hx,mem_closedBall.mp hy]
  refine ⟨f x y (sub x hx) (sub y hy) (by linarith only [dxy,hrR,hR]),?_⟩
  rw [← dist_eq_norm]
  exact z x hx y hy (by linarith only [hR1,dxy,hrR])

end JSPPenrose.FixedProfileJet.ExhaustionData
