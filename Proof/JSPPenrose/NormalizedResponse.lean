import JSPPenrose.ResponseStateHolder
import JSPPenrose.LinearChartSlope

/-! Normalize the response by a scalar. Every input is represented, including solutions whose unscaled norm might be large. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance NormalizedResponseMeas : MeasurableSpace M := borel M
local instance NormalizedResponseBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

structure ScaledInput (B : ℝ) where
  s : ℝ
  Z : A.Input
  t : ℝ
  path : s ∈ Icc (0:ℝ) 4
  bound : ‖Z‖ ≤ B
  factor : |t| ≤ 1
  small : ‖t • A.nextField s Z‖ ≤ 1

def normalizedInput (B : ℝ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 4)
    (Z : A.Input) (hz : ‖Z‖ ≤ B) : A.ScaledInput B where
  s := s
  Z := Z
  t := (1+‖A.nextField s Z‖)⁻¹
  path := hs
  bound := hz
  factor := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))
  small := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
    exact le_add_of_nonneg_left zero_le_one

variable {A} {B : ℝ}

def ScaledInput.out (i : A.ScaledInput B) : A.Input := i.t • A.nextField i.s i.Z

def ScaledInput.val (i : A.ScaledInput B) : M → ℝ := i.out.val.val

theorem ScaledInput.val_apply (i : A.ScaledInput B) (x : M) :
    i.val x = i.t * (A.nextField i.s i.Z).val.val x := rfl

theorem ScaledInput.cont (i : A.ScaledInput B) : Continuous i.val :=
  (A.decode i.out).property.continuous A.compact.isClosed

theorem ScaledInput.chart_regular (i : A.ScaledInput B)
    (e : SmoothCoordinateChart M) {V : Set SpatialPoint}
    (ht : V ⊆ e.chart.target) (hi : ∀ x ∈ V, e.chart.symm x ∈ interior A.cut) :
    ContDiffOn ℝ 1 (i.val ∘ e.chart.symm) V := by
  intro x hx
  exact (e.scalar_contDiffAt_of_contMDiffAt_one _ (ht hx)
    (i.out.val.regular.contMDiffAt (mem_interior_iff_mem_nhds.mp (hi x hx)))).contDiffWithinAt

variable (A)

theorem scaled_coordinate_bound (B : ℝ) (e : SmoothCoordinateChart M) {D : Set SpatialPoint}
    (hc : IsCompact D) (ht : D ⊆ e.chart.target) :
    ∃ H ≥ (0:ℝ), ∀ i : A.ScaledInput B,
      ∀ x ∈ D, e.chart.symm x ∈ interior A.cut →
      ‖_root_.gradient (i.val ∘ e.chart.symm) x‖ ≤ H := by
  obtain ⟨H,hH,bd⟩ := compact_coordinate_first data e hc ht 1 zero_le_one
  refine ⟨H,hH,?_⟩
  intro i x hx hi
  apply bd _ x hx
  · exact (i.out.val.regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hi)).mdifferentiableAt one_ne_zero
  rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut _ hi]
  exact ((i.out.val.norm_le_iff zero_le_one).mp i.small _ (interior_subset hi)).2

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
