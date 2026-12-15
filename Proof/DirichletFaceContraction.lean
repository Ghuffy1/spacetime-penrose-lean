module
public import DirichletFaceMatrix
public import JSPPenrose.BoundaryInteriorModulus
public import PoissonPorts.GradientRescaling

/-! Uniform improvement of a normal slope interval from half-ball PDE data alone. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FlatDirichlet
open Filter MeasureTheory Metric Set CompactFlatHessian Elliptic
open scoped ContDiff Topology RealInnerProductSpace

def upperBall (r : ℝ) := ball (0:SpatialPoint) r ∩ {x | 0<x 0}
def upperClosedBall (r : ℝ) := closedBall (0:SpatialPoint) r ∩ {x | 0≤x 0}

private def normalCoordinate : SpatialPoint →L[ℝ] ℝ :=
  PiLp.proj (𝕜:=ℝ) 2 (fun _ : SpatialIndex => ℝ) 0

theorem upperBall_open (r : ℝ) : IsOpen (upperBall r) :=
  isOpen_ball.inter (isOpen_lt continuous_const normalCoordinate.continuous)

theorem upperBall_subset_closed (r : ℝ) : upperBall r ⊆ upperClosedBall r :=
  fun x hx => ⟨ball_subset_closedBall hx.1,(show 0<x 0 from hx.2).le⟩

structure HalfBallCordesData (A : TensorField) (u : SpatialPoint → ℝ) (r d : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 u (upperBall r)
  continuous : ContinuousOn u (upperClosedBall r)
  entries : ∀ i j, ContinuousOn (fun x => A x i j) (upperBall r)
  symmetric : ∀ x ∈ upperBall r, (matrixCLM (A x) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric
  defect : ∀ x ∈ upperBall r, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
    (A x i j-(1:CovariantTensor) i j)^2) ≤ d^2

def contractsNormalSlopes (d ρ ε γ : ℝ) : Prop :=
  ∀ (A : TensorField) (u : SpatialPoint → ℝ), HalfBallCordesData A u 1 d →
    (∀ x ∈ upperClosedBall 1, 0≤u x ∧ u x≤x 0) →
    (∀ x ∈ upperBall 1, |principalValue A u x|≤ε) →
    ∃ low high : ℝ, 0≤low ∧ low≤high ∧ high≤1 ∧ high-low=1-γ ∧
      ∀ x ∈ upperClosedBall ρ, low*x 0≤u x ∧ u x≤high*x 0

theorem exists_boundary_normal_slope_contraction {d : ℝ} (hd : 0≤d) (hd1 : d<1) :
    ∃ ρ > (0:ℝ), ρ≤1/16 ∧ ∃ ε > (0:ℝ), ε≤1 ∧ ∃ γ > (0:ℝ), γ≤1/2 ∧
      contractsNormalSlopes d ρ ε γ := by
  let z := (1/4:ℝ) • spatialDirection 0
  obtain ⟨a,ha,_,modulus⟩ := cordes_interior_persistence_radius z 2 d (by norm_num) hd hd1
  obtain ⟨ρ,hρ,hρ1,t,ht,γ,hγ,hγ1,shrink⟩ :=
    boundary_slope_interval_contraction_of_interior_modulus (a:=a) (θ:=1-d) (T:=6) ha (by linarith) (by norm_num)
  refine ⟨ρ,hρ,hρ1,min t 1,lt_min ht zero_lt_one,min_le_right _ _,γ,hγ,hγ1,?_⟩
  intro A u hdata hvalue hsource
  obtain ⟨hell,htr⟩ := ellipticity_and_trace_of_cordes A hd hd1 hdata.symmetric hdata.defect
  have hinside : closedBall z (1/8) ⊆ upperBall 1 := by
    intro x hx
    have hz : ‖z‖=1/4 := by norm_num [z,norm_smul,spatialDirection]
    have hz0 : z 0=1/4 := by norm_num [z,spatialDirection]
    have hdist := mem_closedBall.mp hx
    have htri := dist_triangle x z 0
    rw [dist_zero_right,dist_zero_right,hz] at htri
    have hcoord : |x 0-z 0|≤dist x z := by
      simpa only [dist_eq_norm,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-z) 0
    obtain ⟨hn,_⟩ := abs_le.mp (hcoord.trans hdist)
    rw [hz0] at hn
    exact ⟨mem_ball.mpr (by rw [dist_zero_right]; linarith),by change 0<x 0; linarith⟩
  let B : TensorField := fun x i j => (upperBall 1).indicator (fun y => A y i j) x
  have heq (x : SpatialPoint) (hx : x∈upperBall 1) : B x=A x := by
    ext i j
    exact indicator_of_mem hx _
  have hB (i j : SpatialIndex) : AEStronglyMeasurable (fun x => B x i j) volume :=
    (aestronglyMeasurable_indicator_iff (upperBall_open 1).measurableSet).mpr
      ((hdata.entries i j).aestronglyMeasurable (upperBall_open 1).measurableSet)
  have hBc (i j : SpatialIndex) : ContinuousOn (fun x => B x i j) (closedBall z (1/8)) :=
    ((hdata.entries i j).mono hinside).congr (fun x hx => by rw [heq x (hinside hx)])
  have hm := modulus B u (upperBall 1) (upperBall_open 1) hinside hdata.smooth hB hBc
    (fun x hx => by
      obtain ⟨h0,h1⟩ := hvalue x (upperBall_subset_closed 1 (hinside hx))
      rw [abs_of_nonneg h0]
      have hnorm : ‖x‖<1 := by simpa using (hinside hx).1
      exact h1.trans ((le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hnorm.le)))
    (fun x hx => by simpa only [principalValue,heq x (hinside hx)] using
      (hsource x (hinside hx)).trans (min_le_right t 1))
    (fun x hx => by simpa only [heq x (hinside hx)] using hdata.defect x (hinside hx))
    (fun x hx i j => by rw [heq x (hinside hx)]; exact
      (matrix_bounds_of_frobenius_defect (A x) d hd hd1 (hdata.defect x (hinside hx))).2.2 i j)
  apply shrink (fun x => matrixCLM (A x)) u hell htr hdata.smooth hdata.continuous hvalue
  · intro x hx
    have hreg := hdata.smooth.contDiffAt ((upperBall_open 1).mem_nhds hx)
    have hn : nondivOperator (fun y => matrixCLM (A y)) (fun _ => 0) (fun _ => 0) u x =
        principalValue A u x := by rw [principalValue_eq_negative_trace hreg,nondivOperator]; simp
    rw [hn]
    exact (hsource x hx).trans (min_le_left _ _)
  · exact fun x hx => hm x hx.2

end JSPPenrose.FlatDirichlet
#print axioms JSPPenrose.FlatDirichlet.exists_boundary_normal_slope_contraction
