import JSPPenrose.UndoDilation

/-! The physical splice agrees identically with the two input fields on the two sides of the annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {R : T → ℝ} {A G H L : Field}

variable {l : Filter T}

variable (d : LinearRepair R B (A-G) (H-L))

variable (t : T)

def LinearRepair.physicalMetric (d : LinearRepair R B (A-G) (H-L)) (t : T) : Field :=
  zoom (R t)⁻¹ 1 (restore (d.blendedMetric t))

def LinearRepair.physicalTensor (d : LinearRepair R B (A-G) (H-L)) (t : T) : Field :=
  zoom (R t)⁻¹ (R t)⁻¹ (d.blendedTensor t)

theorem LinearRepair.agree_inner (hr : 0 < R t) {z : E} (hz : ‖z‖ ≤ R t) :
    toTensor (d.physicalMetric t) z = toTensor (restore A) z ∧
      toTensor (d.physicalTensor t) z = toTensor H z := by
  have hx : ‖(R t)⁻¹ • z‖ ≤ 1 := by rw [norm_undo hr,div_le_iff₀ hr,one_mul]; exact hz
  constructor
  · ext i j
    change d.physicalMetric t i j z = restore A i j z
    rw [←undo_metric A hr i j z]
    simp only [physicalMetric,blendedMetric,zoom,restore,Pi.add_apply]
    rw [d.metric.inside _ _ t i j hx,zoom]
  · ext i j
    change d.physicalTensor t i j z = H i j z
    rw [←undo_tensor H hr i j z]
    simp only [physicalTensor,blendedTensor,zoom]
    rw [d.tensor.inside _ _ t i j hx,zoom]

theorem LinearRepair.agree_outer (hr : 0 < R t) {z : E} (hz : 4 * R t ≤ ‖z‖) :
    toTensor (d.physicalMetric t) z = toTensor (restore G) z ∧
      toTensor (d.physicalTensor t) z = toTensor L z := by
  have hx : 4 ≤ ‖(R t)⁻¹ • z‖ := by rw [norm_undo hr]; exact (le_div_iff₀ hr).mpr hz
  constructor
  · ext i j
    change d.physicalMetric t i j z = restore G i j z
    rw [←undo_metric G hr i j z]
    simp only [physicalMetric,blendedMetric,zoom,restore,Pi.add_apply]
    rw [d.metric.outside _ _ t i j hx,zoom]
  · ext i j
    change d.physicalTensor t i j z = L i j z
    rw [←undo_tensor L hr i j z]
    simp only [physicalTensor,blendedTensor,zoom]
    rw [d.tensor.outside _ _ t i j hx,zoom]

theorem ScaledPair.physical_regular (p : ScaledPair R B A G H L) :
    Regular (d.physicalMetric t) ∧ Regular (d.physicalTensor t) :=
  ⟨(restored_regular ((p.metric_bounds d).regular t)).zoomed _ _,
    ((p.tensor_bounds d).regular t).zoomed _ _⟩

theorem LinearRepair.physical_symmetry (sa : Symmetric A) (sg : Symmetric G)
    (sh : Symmetric H) (sl : Symmetric L) :
    Symmetric (d.physicalMetric t) ∧ Symmetric (d.physicalTensor t) :=
  ⟨(restored_symmetric (d.sym_metric sa sg t)).zoomed _ _,(d.sym_tensor sh sl t).zoomed _ _⟩

end JSPPenrose.RestCorrection
