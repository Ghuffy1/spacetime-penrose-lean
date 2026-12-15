import JSPPenrose.ConformalBaseDerivative
import JSPPenrose.CoupledClassicalEquation

/-! The density divergence formula needs only first derivatives of the metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def density (g : TensorField) (x : SpatialPoint) := Real.sqrt (g x).det

def vectorFlux (g : TensorField) (v : SpatialPoint → CartesianPoint) (x : SpatialPoint) :
    CartesianPoint := density g x • v x

def div (v : SpatialPoint → CartesianPoint) (x : SpatialPoint) : ℝ :=
  ∑ i, partialDerivative i (fun y => v y i) x

def D1 (v : SpatialPoint → CartesianPoint) (x : SpatialPoint) : Prop :=
  ∀ i, DifferentiableAt ℝ (fun y => v y i) x

theorem density_differentiable {g : TensorField} {x : SpatialPoint}
    (hg : ContDiffAt ℝ 1 g x) (hp : (g x).PosDef) : DifferentiableAt ℝ (density g) x :=
  ((contDiffAt_tensor_det_order 1 (fun i j =>
    contDiffAt_pi.mp (contDiffAt_pi.mp hg i) j)).sqrt hp.det_pos.ne').differentiableAt (by norm_num)

theorem density_derivative {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ 1 metric point) (hdet : 0 < (metric point).det) (index : SpatialIndex) :
    partialDerivative index (fun x => Real.sqrt (metric x).det) point =
      Real.sqrt (metric point).det / 2 *
        ∑ i, ∑ j, (metric point)⁻¹ j i * partialDerivative index (fun x => metric x i j) point := by
  have hentry (i j : SpatialIndex) : ContDiffAt ℝ 1 (fun x => metric x i j) point :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp point hmetric
  have hdetSmooth := contDiffAt_tensor_det_order 1 hentry
  have hdensity := (hdetSmooth.sqrt hdet.ne').differentiableAt (by simp)
  have heventually : ∀ᶠ x in 𝓝 point, 0 < (metric x).det :=
    hdetSmooth.continuousAt.eventually (isOpen_Ioi.mem_nhds hdet)
  have hequal : (fun x => Real.sqrt (metric x).det * Real.sqrt (metric x).det) =ᶠ[𝓝 point]
      (fun x => (metric x).det) := by
    filter_upwards [heventually] with x hx
    simpa only [sq] using Real.sq_sqrt hx.le
  have hderivative := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
    hequal.fderiv_eq
  change partialDerivative index (fun x => Real.sqrt (metric x).det * Real.sqrt (metric x).det) point =
    partialDerivative index (fun x => (metric x).det) point at hderivative
  rw [partialDerivative_mul hdensity hdensity index,
    partialDerivative_metricDet_inverse (hmetric.differentiableAt (by simp)) hdet.ne' index] at hderivative
  have hpositive := Real.sqrt_pos.mpr hdet
  apply mul_left_cancel₀ hpositive.ne'
  calc
    _ = (metric point).det *
        (∑ i, ∑ j, (metric point)⁻¹ j i * partialDerivative index (fun x => metric x i j) point) / 2 := by
      linarith
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt hdet.le]
      ring
theorem density_connection
    (base : TensorField) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (direction : SpatialIndex) :
    partialDerivative direction (fun other => Real.sqrt (base other).det) point =
      Real.sqrt (base point).det *
        ∑ index, coordinateChristoffel base point index index direction := by
  have hinverse (first second : SpatialIndex) :
      (base point)⁻¹ first second = (base point)⁻¹ second first :=
    hpositive.inv.isHermitian.isSymm.apply second first
  have hcross :
      (∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (base point)⁻¹ first second *
          partialDerivative first (fun other => base other second direction) point) =
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (base point)⁻¹ first second *
          partialDerivative second (fun other => base other first direction) point := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    rw [hinverse second first]
  have hmiddle :
      (∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (base point)⁻¹ first second *
          partialDerivative direction (fun other => base other first second) point) =
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (base point)⁻¹ second first *
          partialDerivative direction (fun other => base other first second) point := by
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    rw [hinverse first second]
  have htrace :
      (∑ index, coordinateChristoffel base point index index direction) =
        (∑ first : SpatialIndex, ∑ second : SpatialIndex,
          (base point)⁻¹ second first *
            partialDerivative direction (fun other => base other first second) point) / 2 := by
    simp only [coordinateChristoffel]
    rw [← Finset.sum_div]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hcross, hmiddle]
    ring
  rw [density_derivative hbase hpositive.det_pos, htrace]
  ring

theorem density_divergence
    (base : TensorField) (vector : SpatialPoint → CartesianPoint) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hvector : ∀ index, DifferentiableAt ℝ (fun other => vector other index) point) :
    (∑ index, partialDerivative index
      (fun other => Real.sqrt (base other).det * vector other index) point) =
      Real.sqrt (base point).det *
        ∑ index, WarpedGraph.vectorDerivative base vector point index index := by
  have hentry (first second : SpatialIndex) :
      ContDiffAt ℝ 1 (fun other => base other first second) point :=
    (tensorEntryMap first second).contDiff.contDiffAt.comp point hbase
  have hdensity : DifferentiableAt ℝ (fun other => Real.sqrt (base other).det) point :=
    ((contDiffAt_tensor_det_order 1 hentry).sqrt hpositive.det_pos.ne').differentiableAt (by simp)
  have hcross :
      (∑ index : SpatialIndex, (∑ output : SpatialIndex,
        coordinateChristoffel base point output output index) * vector point index) =
      ∑ index : SpatialIndex, ∑ output : SpatialIndex,
        coordinateChristoffel base point index index output * vector point output := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [partialDerivative_mul hdensity (hvector _),
    density_connection base hbase hpositive]
  calc
    _ = Real.sqrt (base point).det *
        ((∑ index, partialDerivative index (fun other => vector other index) point) +
          ∑ index, (∑ output, coordinateChristoffel base point output output index) *
            vector point index) := by
      simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      ring
    _ = Real.sqrt (base point).det *
        ((∑ index, partialDerivative index (fun other => vector other index) point) +
          ∑ index, ∑ output, coordinateChristoffel base point index index output *
            vector point output) := by rw [hcross]
    _ = _ := by simp only [WarpedGraph.vectorDerivative, Finset.sum_add_distrib]


end JSPPenrose.Deformation
