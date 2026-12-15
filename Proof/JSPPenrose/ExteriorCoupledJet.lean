import JSPPenrose.ExteriorDriftDifferential
import JSPPenrose.ExteriorMetricThird
import JSPPenrose.ExteriorZeroScale
import JSPPenrose.ExteriorSlowSecond

/-! Treat the second field and the three coordinate derivatives of the first field as a single vector with one principal matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

def Fields.systemVector (U : Fields) : Option SpatialIndex → SpatialPoint → ℝ
  | none => U.z
  | some i => partialD i U.f

def Fields.spatialScale (U : Fields) := driftScale (jetVector U.systemVector)

theorem Fields.scale_le (U : Fields) :
    ∀ᶠ x in cocompact SpatialPoint, |U.spatialScale x| ≤ ‖x‖ :=
  Eventually.of_forall fun x => (drift_range _ x).2

theorem jetVector_smooth {ι : Type} {W : ι → SpatialPoint → ℝ}
    (hw : ∀ᶠ x in cocompact SpatialPoint, ∀ i, ContDiffAt ℝ 3 (W i) x) :
    ∀ᶠ x in cocompact SpatialPoint, ∀ i, ContDiffAt ℝ 2 (jetVector W i) x :=
  hw.mono fun _ h i => first_component_regular (h i.2) i.1

theorem normalized_vector {ι : Type} [Fintype ι] {W : ι → SpatialPoint → ℝ}
    (hw : ∀ᶠ x in cocompact SpatialPoint, ∀ i, ContDiffAt ℝ 3 (W i) x)
    {B : ℝ} (hv : ∀ᶠ x in cocompact SpatialPoint, ∀ i, |jetVector W i x| ≤ B/‖x‖^2)
    (i : SpatialIndex × ι) :
    SlowRate (driftScale (jetVector W)) (3/2) (jetVector W i) := by
  have h : EndSmall (3/2) (jetVector W i) := by
    apply small_of_bound (C:=B) (by norm_num : (3:ℝ)/2 < 2)
    filter_upwards [hv] with x hx
    rw [Real.norm_eq_abs,radial,Real.rpow_neg (norm_nonneg _),Real.rpow_two,← div_eq_mul_inv]
    exact hx i
  exact SlowRate.of_slope h ((jetVector_smooth hw).mono fun _ hx =>
    (hx i).differentiableAt (by norm_num)) (drift_size _ i)

theorem RegularEnd.normalized (h : RegularEnd U D (1/2)) {q B : ℝ}
    (hg : TensorDecay 3 q (fun y => U.g y - 1)) (hq : 1/2 < q)
    (hw : ∀ᶠ x in cocompact SpatialPoint, ∀ i, ContDiffAt ℝ 3 (U.systemVector i) x)
    (hv : ∀ᶠ x in cocompact SpatialPoint, ∀ i, |jetVector U.systemVector i x| ≤ B/‖x‖^2) :
    FieldRates U.spatialScale D U := by
  obtain ⟨h₁,h₂⟩ := metric_rates h hg hq U.scale_le
  exact scaled_fields h U.scale_le h₁ h₂ (fun i => normalized_vector hw hv (i,none))
    (fun i j => normalized_vector hw hv (i,some j))

end JSPPenrose.FixedProfileJet.Exterior
