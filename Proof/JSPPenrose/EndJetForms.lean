import JSPPenrose.EndJetPowers
import JSPPenrose.EndJetBasis
import JSPPenrose.CoordinateTensorBounds

/-! Fixed linear conversion of both coordinate matrices to bilinear forms, including the smooth tensor evaluation formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

open AsymptoticEnd Matrix
open scoped Matrix.Norms.Elementwise
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}

local notation "B" => Develop.Form SpatialPoint
variable {c : SmoothCoordinateChart X}
open SmoothInitialData


def matrixForm : CovariantTensor →L[ℝ] B :=
  (compL ℝ E E (Develop.Dual E) (euclidean E)).comp matrixL

def tensorForm (c : SmoothCoordinateChart X) (d : SmoothInitialData X) (z : E) :=
  matrixForm (c.tensorInCoordinates d z)

lemma tensor_at (c : SmoothCoordinateChart X) (d : SmoothInitialData X) (z v w : E) :
    tensorForm c d z v w =
      d.secondFundamentalForm (c.chart.symm z) (c.inverseDifferential z v) (c.inverseDifferential z w) := by
  change ⟪matrixL (c.tensorInCoordinates d z) v,w⟫ = _
  rw [real_inner_comm,d.tensor_symmetric]
  have hexpand (u : E) : u = ∑ i, u i • spatialDirection i := by
    ext i
    simp [spatialDirection,Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [hexpand w,hexpand v]
  change ⟪w, Elliptic.matrixCLM (c.tensorInCoordinates d z) v⟫ = _
  rw [Matrix.inner_toEuclideanCLM]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change v j * (w i * c.tensorInCoordinates d z i j) = _
  ring

lemma tensor_smooth (hy : y ∈ e.chart.target) :
    ContDiffAt ℝ ∞ (tensorForm e.toSmoothCoordinateChart d) y :=
  matrixForm.contDiff.contDiffAt.comp y (e.tensorInCoordinates_contDiffAt d hy)

lemma form_regular (hd : e.HasRequiredDecay d) :
    Tendsto (form e.toSmoothCoordinateChart d) 𝓕 (𝓝 (euclidean E)) ∧
    D (form e.toSmoothCoordinateChart d) =o[𝓕] low := by
  have h := Twist.form_rates hd
  refine ⟨h.limit,?_⟩
  exact little_weight (u := fun z => scale ‖z‖)
    (large.mono (fun z hz => scale_pos (zero_lt_one.trans_le hz))) h.slope

lemma form_second (hd : e.HasRequiredDecay d) :
    D (D (form e.toSmoothCoordinateChart d)) =o[𝓕] high := by
  let g := e.metricInCoordinates d
  let T := compL ℝ E CovariantTensor B matrixForm
  have h := project_small (G := E →L[ℝ] E →L[ℝ] CovariantTensor)
    (J := E →L[ℝ] E →L[ℝ] B) (f := D (D g)) (a := high)
    (compL ℝ E (E →L[ℝ] CovariantTensor) (E →L[ℝ] B) T) (metric_second hd)
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [Twist.far_target e] with z hz
  have he : D (form e.toSmoothCoordinateChart d) =ᶠ[𝓝 z] T ∘ D g := by
    filter_upwards [e.chart.open_target.mem_nhds hz] with y hy
    have hg : DifferentiableAt ℝ g y :=
      (e.toSmoothCoordinateChart.metricInCoordinates_contDiffAt d hy).differentiableAt (by simp)
    exact (matrixForm.hasFDerivAt.comp y hg.hasFDerivAt).fderiv
  have h2 : ContDiffAt ℝ 2 g z :=
    (e.toSmoothCoordinateChart.metricInCoordinates_contDiffAt d hz).of_le (by simp)
  rw [he.fderiv_eq,(T.hasFDerivAt.comp z
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma tensor_rates (hd : e.HasRequiredDecay d) :
    tensorForm e.toSmoothCoordinateChart d =o[𝓕] low ∧
    D (tensorForm e.toSmoothCoordinateChart d) =o[𝓕] high := by
  obtain ⟨h₀,h₁⟩ := tensor_first hd
  refine ⟨project_small matrixForm h₀,?_⟩
  have h := project_small (compL ℝ E CovariantTensor B matrixForm) h₁
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [Twist.far_target e] with z hz
  exact (matrixForm.hasFDerivAt.comp z
    ((e.tensorInCoordinates_contDiffAt d hz).differentiableAt (by simp)).hasFDerivAt).fderiv.symm

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
