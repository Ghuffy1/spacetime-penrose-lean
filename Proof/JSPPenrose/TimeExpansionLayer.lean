import JSPPenrose.TimeExpansionParameters
import JSPPenrose.TimeExpansionMomentum

/-! The true smoothed expansion is a member of a parameter family with compact scalar parameters. At zero amplitude the seam order is between the two incoming values. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 370000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {G K : TensorField} {y : SpatialPoint} {s : ℝ}
variable {g P : CovariantTensor} {A B : SpatialIndex → CovariantTensor}

variable {K₀ : Set SpatialPoint} {l u scale : ℝ}

variable {D P₀ B₀ : TensorField}

def layerMetric (G D : TensorField) (x : LayerParameters) : CovariantTensor :=
  G x.1 + x.2.1 • D x.1

def layerFirst (G D : TensorField) (x : LayerParameters) (i : SpatialIndex) : CovariantTensor :=
  tensorPartialDerivative i G x.1 + x.2.1 • tensorPartialDerivative i D x.1 +
    (x.2.2.1 * (spatialDirection i) 0) • D x.1

def layerMomentum (P₀ B₀ : TensorField) (x : LayerParameters) : CovariantTensor :=
  P₀ x.1 + x.2.2.2 • B₀ x.1

def layerExpansion (s : ℝ) (G D P₀ B₀ : TensorField) (x : LayerParameters) :=
  timeExpansion s (layerMetric G D x) (layerFirst G D x) (layerMomentum P₀ B₀ x)

theorem layer_expansion_actual (s : ℝ) (hG : ContDiff ℝ ∞ G) (hD : ContDiff ℝ ∞ D)
    (P₀ B₀ : TensorField) (l u : ℝ) (hs : scale ≠ 0) (y : SpatialPoint) :
    let F := fullSmoothedMetric G D scale
    let mom := gaussianSmoothedMomentum P₀ B₀ l u scale
    levelTest F (fullInverseTraceReversal F mom) s (fun z => z 0) y =
      layerExpansion s G D P₀ B₀ (layerParams l u scale y) := by
  dsimp only
  rw [timeExpansion_actual]
  have he : (fun i => tensorPartialDerivative i (fullSmoothedMetric G D scale) y) =
      layerFirst G D (layerParams l u scale y) := by
    funext i
    rw [fullSmoothedMetric_partial G D hG hD scale hs,gaussianSmoothingCutoff_deriv]
    rfl
  rw [he]
  rfl

theorem layer_expansion_base (s : ℝ) (G D P₀ B₀ : TensorField) {x : LayerParameters}
    (hz : x.2.1 = 0) (ht : x.2.2.1 = 0 ∧ x.2.2.2 = 0) :
    layerExpansion s G D P₀ B₀ x =
      levelTest G (fullInverseTraceReversal G P₀) s (fun z => z 0) x.1 := by
  rw [timeExpansion_actual]
  have he : layerFirst G D x = fun i => tensorPartialDerivative i G x.1 := by
    funext i
    simp only [layerFirst,hz,ht.1,zero_mul,zero_smul,add_zero]
  rw [layerExpansion,he,layerMetric,layerMomentum,hz,ht.2,zero_smul,zero_smul,add_zero,add_zero]

theorem layer_expansion_seam (s : ℝ) (G D J P₀ B₀ : TensorField) {x : LayerParameters}
    (hz : x.2.1 = 0) (hg : (G x.1).PosDef)
    (hn : ∀ i, G x.1 0 i = if i = 0 then 1 else 0) (hm : B₀ x.1 0 0 = 0)
    (he : J x.1 = G x.1)
    (hfirst : ∀ i, tensorPartialDerivative i J x.1 =
      tensorPartialDerivative i G x.1 + (spatialDirection i) 0 • D x.1) :
    layerExpansion s G D P₀ B₀ x =
      (1-x.2.2.1) * levelTest G (fullInverseTraceReversal G P₀) s (fun z => z 0) x.1 +
      x.2.2.1 * levelTest J (fullInverseTraceReversal J (fun y => P₀ y + B₀ y)) s
        (fun z => z 0) x.1 := by
  have hder : layerFirst G D x = fun i => (1-x.2.2.1) • tensorPartialDerivative i G x.1 +
      x.2.2.1 • tensorPartialDerivative i J x.1 := by
    funext i
    rw [layerFirst,hz,hfirst,zero_smul,add_zero,smul_add,smul_smul,← add_assoc,
      ← add_smul,sub_add_cancel,one_smul]
  rw [timeExpansion_actual,timeExpansion_actual,layerExpansion,hder,layerMetric,hz,zero_smul,
    add_zero,he,← timeExpansion_mix _ _ _ hg hn (by simp [hm]) _ _ _ x.2.2.2]
  simp only [add_sub_cancel_left,layerMomentum]

end JSPPenrose.FixedProfileJet.ExhaustionData
