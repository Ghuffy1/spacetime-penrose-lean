import JSPPenrose.ScalarInteriorMass
import JSPPenrose.ScalarBoundaryMass
import JSPPenrose.EnergyToDensity

/-! Hessian bounds and a signed density criterion for the family of first solutions on the full cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarHessianMassMeas : MeasurableSpace M := borel M
local instance ScalarHessianMassBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian NeumannReflection

theorem ChartMassBound.density {base : SpatialPoint} {a L W : ℝ} {U : Set SpatialPoint}
    {f g : SpatialPoint → ℝ} (bound : ChartMassBound f base U a L)
    (ha : 0 < a) (ha1 : a ≤ 1) (hw : 0 ≤ W) (hu : IsOpen U) (hg : Measurable g)
    (small : ∀ x ∈ ball base (a/4) ∩ U, |g x| ≤ W * (1 + weakHessianSquare (classicalSecond f) x))
    (off : ∀ x ∉ ball base (a/4) ∩ U, g x = 0) :
    Integrable g volume ∧
      ∀ c : SpatialPoint, ∀ r : ℝ, 0 < r → r ≤ a/4 →
        (volume.withDensity (fun x => ENNReal.ofReal |g x|)) (closedBall c r) ≤
          ENNReal.ofReal (growthConstant W L * r^(1+(3/2:ℝ))) := by
  have nn (x : SpatialPoint) : 0 ≤ weakHessianSquare (classicalSecond f) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact energy_to_density ha ha1 hw hu hg nn
    (fun c hc r hr => bound c hc r hr _ inter_subset_left inter_subset_right (isOpen_ball.inter hu))
    small off

variable [ConnectedSpace M]

theorem scalar_hessian_mass (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ A.cut) :
    ∃ e : SmoothCoordinateChart M, p ∈ e.chart.source ∧
      ∃ U : Set SpatialPoint, IsOpen U ∧
      ∃ a > (0:ℝ), a ≤ 1 ∧ closedBall (e.chart p) (2*a) ⊆ e.chart.target ∧
      (∀ x ∈ closedBall (e.chart p) (2*a), x ∈ U ↔ e.chart.symm x ∈ interior A.cut) ∧
      ∃ K > (0:ℝ), ∀ i : A.BoundedInput B,
        ChartMassBound (A.scalarFamily B i ∘ e.chart.symm) (e.chart p) U a K := by
  by_cases h : p ∈ interior A.cut
  · obtain ⟨a,ha,ha1,target,inside,K,hK,b⟩ := A.scalar_interior_mass B hb p h
    refine ⟨interiorSmoothCoordinateChart p,mem_interiorSmoothCoordinateChart_source (A.geom.interior p),
      univ,isOpen_univ,a,ha,ha1,target,?_,K,hK,b⟩
    exact fun _ hx => ⟨fun _ => inside (mem_image_of_mem _ hx),fun _ => mem_univ _⟩
  have front : p ∈ frontier A.cut := ⟨subset_closure hp,h⟩
  obtain ⟨e,src,center,side,a,ha,ha1,target,_,K,hK,b⟩ := A.scalar_boundary_mass B hb p front
  refine ⟨e,src,upperHalfSpace 0,?_,a,ha,ha1,?_⟩
  · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : SpatialIndex => ℝ) 0)
  rw [center]
  refine ⟨target,?_,K,hK,b⟩
  intro x hx
  have test := side (e.chart.symm x) (e.chart.map_target (target hx))
  rw [e.chart.right_inv (target hx)] at test
  exact test.symm

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
