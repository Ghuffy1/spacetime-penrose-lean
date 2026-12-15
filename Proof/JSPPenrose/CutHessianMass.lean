import JSPPenrose.CommonCutJet
import JSPPenrose.HomotopyInteriorHessian
import JSPPenrose.HomotopyChartHessian
import JSPPenrose.LocalHessianDerivativeLimit

/-! The Hessian integral is taken only on the open cut, with centers allowed on the boundary or beyond it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutHessianMassMeas : MeasurableSpace M := borel M
local instance CutHessianMassBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian EllipticPdes.Regularity

def ChartMassBound (f : SpatialPoint → ℝ) (base : SpatialPoint) (U : Set SpatialPoint) (a L : ℝ) : Prop :=
  ∀ c ∈ ball base a, ∀ r ∈ Ioc (0:ℝ) a, ∀ D ⊆ ball c r, D ⊆ U → IsOpen D →
    IntegrableOn (weakHessianSquare (classicalSecond f)) D volume ∧
      (∫ x in D, weakHessianSquare (classicalSecond f) x) ≤ L * r^(5/2:ℝ)

theorem hessian_eq_of_eqOn {D : Set SpatialPoint} (hd : IsOpen D)
    {u f : SpatialPoint → ℝ} (same : EqOn u f D) :
    EqOn (weakHessianSquare (classicalSecond u)) (weakHessianSquare (classicalSecond f)) D := by
  have partials (j : SpatialIndex) : EqOn (partialD j u) (partialD j f) D := by
    intro x hx
    have e : u =ᶠ[𝓝 x] f := Filter.mem_of_superset (hd.mem_nhds hx) fun _ hy => same hy
    unfold partialD
    rw [e.fderiv_eq]
  intro x hx
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have e : partialD j u =ᶠ[𝓝 x] partialD j f :=
    Filter.mem_of_superset (hd.mem_nhds hx) fun _ hy => partials j hy
  unfold classicalSecond
  exact congrArg (fun d : SpatialPoint →L[ℝ] ℝ => (d (EuclideanSpace.single i (1:ℝ)))^2) e.fderiv_eq

variable [ConnectedSpace M]

theorem scalar_mass_of_extension (B : ℝ) (i : A.BoundedInput B)
    (e : SmoothCoordinateChart M) (base : SpatialPoint) (U : Set SpatialPoint) (a L : ℝ)
    (u : SpatialPoint → ℝ)
    (target : ball base (2*a) ⊆ e.chart.target)
    (inside : ∀ x ∈ ball base (2*a), x ∈ U → e.chart.symm x ∈ interior A.cut)
    (same : ∀ x ∈ ball base (2*a), x ∈ U → u x = A.scalarFamily B i (e.chart.symm x))
    (growth : ∀ c ∈ ball base a, ChartHessianGrowth u c a L) :
    ChartMassBound (A.scalarFamily B i ∘ e.chart.symm) base U a L := by
  intro c hc r zr D sub hu hd
  have hit (x : SpatialPoint) (hx : x ∈ D) : x ∈ ball base (2*a) :=
    ball_subset_ball (by linarith only [zr.2] : a+r ≤ 2*a) (chart_near_center hc (sub hx))
  have eq : EqOn u (A.scalarFamily B i ∘ e.chart.symm) D := fun x hx => same x (hit x hx) (hu hx)
  have reg : ContDiffOn ℝ 2 (A.scalarFamily B i ∘ e.chart.symm) D := by
    intro x hx
    have regF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 (A.scalarFamily B i) A.cut :=
      (A.solve_spec i.val.1 (A.decode i.val.2)).regular
    exact (e.scalar_contDiffAt_of_contMDiffAt_two _ (target (hit x hx))
      (regF.contMDiffAt (mem_interior_iff_mem_nhds.mp (inside x (hit x hx) (hu hx))))).contDiffWithinAt
  obtain ⟨hi,hb⟩ := growth c hc r zr D sub hd (reg.congr eq)
  have he := hessian_eq_of_eqOn hd eq
  have ae := (ae_restrict_mem (μ := volume) hd.measurableSet).mono fun _ h => he h
  exact ⟨hi.congr_fun he hd.measurableSet, (le_of_eq (integral_congr_ae ae).symm).trans hb⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
