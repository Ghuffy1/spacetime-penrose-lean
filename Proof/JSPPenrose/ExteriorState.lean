import JSPPenrose.PhysicalCutEquations
import JSPPenrose.AsymptoticUniformMetricBounds
import JSPPenrose.ParametricCoordinateConstraints

/-! Local coefficient functions of the metric, second value and first covector. No symmetry assumption is needed to differentiate in the ambient space of matrices near the identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

abbrev State := CovariantTensor × ℝ × CartesianPoint

def flat (t : ℝ) : State := (1,t,0)

def reduced (s : State) : Input := (s.2.1,0,s.2.2,0)

def mkState (g : TensorField) (f z : SpatialPoint → ℝ) (x : SpatialPoint) : State :=
  (g x,z x,fun i => partialDerivative i f x)

def mat (n : ℝ) (hn : 0 < n) (s : State) : CovariantTensor :=
  tracePrincipal s.1⁻¹ n hn (reduced s)

def mass (n : ℝ) (hn : 0 < n) (s : State) : ℝ :=
  (fluxWeight s.1⁻¹ n hn (reduced s))⁻¹

def vol (s : State) : ℝ := Real.sqrt (s.1.det)

def factor (n : ℝ) (hn : 0 < n) (s : State) : ℝ :=
  4 * vol s * conformalWeight s.1⁻¹ n hn (reduced s)

def fluxMat (n : ℝ) (hn : 0 < n) (s : State) : CovariantTensor :=
  factor n hn s • mat n hn s

theorem inv_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X} {g : X → CovariantTensor} (hg : ContDiffAt ℝ ∞ g p) (hd : (g p).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (g y)⁻¹) p := by
  have h (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun y => g y i j) p :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp p hg
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    ParametricConstraints.tensorInverseEntry_contDiffAt h hd i j

theorem vol_smooth (t : ℝ) : ContDiffAt ℝ ∞ vol (flat t) := by
  have h (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun s : State => s.1 i j) (flat t) :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp _ contDiffAt_fst
  exact (ParametricConstraints.tensorDet_contDiffAt (metric:=fun s : State => s.1) h).sqrt
    (by simp [flat])

theorem positive_near_flat {X : Type*} [TopologicalSpace X] {p : X} {g : X → CovariantTensor}
    (hg : ContinuousAt g p) (he : g p = 1) :
    ∀ᶠ y in 𝓝 p, ∀ v : CartesianPoint, 0 ≤ v ⬝ᵥ (g y *ᵥ v) := by
  have h : Tendsto (fun y => matrixCLM (g y)) (𝓝 p) (𝓝 1) := by
    have op : RegularizedNorm.matrixOperatorMap (g p) = 1 := by
      rw [he]
      change matrixCLM 1 = 1
      simp [matrixCLM]
    rw [← op]
    exact (RegularizedNorm.matrixOperatorMap.continuous.tendsto _).comp hg
  filter_upwards [h.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))] with y hy
  rw [dist_eq_norm] at hy
  intro v
  have m := (quadratic_bounds_of_norm_sub_one _ hy.le (WithLp.toLp 2 v)).1
  rw [real_inner_comm,matrixCLM,Matrix.inner_toEuclideanCLM] at m
  exact le_trans (by positivity) m

theorem inverse_at_flat (t : ℝ) : ContDiffAt ℝ ∞ (fun s : State => s.1⁻¹) (flat t) :=
  inv_smooth contDiffAt_fst (by simp [flat])

theorem inverse_positive (t : ℝ) :
    ∀ᶠ s : State in 𝓝 (flat t), ∀ v : CartesianPoint, 0 ≤ v ⬝ᵥ (s.1⁻¹ *ᵥ v) :=
  positive_near_flat (inverse_at_flat t).continuousAt (by simp [flat])

theorem mat_flat (n : ℝ) (hn : 0<n) (t : ℝ) : mat n hn (flat t) = 1 := by
  ext i j
  simp [mat,tracePrincipal,flat,reduced,gradient]

end JSPPenrose.FixedProfileJet.Exterior
