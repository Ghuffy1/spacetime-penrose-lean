import JSPPenrose.TimeExpansionJet

/-! Uniform localization to zero amplitude or to the seam for the three scalar weights in a smoothed first derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {G K : TensorField} {y : SpatialPoint} {s : ℝ}
variable {g P : CovariantTensor} {A B : SpatialIndex → CovariantTensor}

variable {K₀ : Set SpatialPoint} {l u scale : ℝ}

abbrev LayerParameters := SpatialPoint × ℝ × ℝ × ℝ

def layerBox (K₀ : Set SpatialPoint) : Set LayerParameters :=
  K₀ ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def layerSize (x : LayerParameters) : ℝ := x.2.1 + (x.2.2.1 + x.2.2.2) * x.1 0

def layerParams (l u scale : ℝ) (y : SpatialPoint) : LayerParameters :=
  (y, gaussianInterpolationWeight gaussianSmoothingCutoff scale (y 0),
    gaussianCutoffWeight (scale*y 0),gaussianMomentumCutoff l u (scale*y 0))

theorem layer_params_bounds (hy : y ∈ K₀) (ht : 0 ≤ y 0) (hl : l < u) (hu : u < 1)
    (hs : 1 ≤ scale) :
    layerParams l u scale y ∈ layerBox K₀ ∧ scale * layerSize (layerParams l u scale y) ≤ 3 := by
  have hsp : 0 < scale := one_pos.trans_le hs
  have ht' := mul_nonneg hsp.le ht
  have hc := gaussianSmoothingCutoff_range_of_nonneg ht'
  have hcut := gaussianCutoffWeight_range (scale * y 0)
  have hm := gaussianMomentumCutoff_range l u (scale*y 0)
  constructor
  · refine ⟨hy,⟨mul_nonneg (inv_nonneg.mpr hsp.le) hc.1,?_⟩,hcut,hm⟩
    exact (mul_le_of_le_one_left hc.1 (inv_le_one_of_one_le₀ hs)).trans hc.2
  have hzero : scale * (scale⁻¹ * gaussianSmoothingCutoff (scale*y 0)) ≤ 1 := by
    rw [← mul_assoc,mul_inv_cancel₀ hsp.ne',one_mul]
    exact hc.2
  have h1 : gaussianCutoffWeight (scale*y 0) * (scale*y 0) ≤ 1 := by
    rcases le_total 1 (scale*y 0) with h|h
    · rw [gaussianCutoffWeight_eq_zero h,zero_mul]; exact zero_le_one
    exact (mul_le_of_le_one_left ht' hcut.2).trans h
  have h2 : gaussianMomentumCutoff l u (scale*y 0) * (scale*y 0) ≤ 1 := by
    rcases le_total u (scale*y 0) with h|h
    · rw [gaussianMomentumCutoff_eq_zero hl h,zero_mul]; exact zero_le_one
    exact (mul_le_of_le_one_left ht' hm.2).trans (h.trans hu.le)
  dsimp only [layerSize,layerParams,gaussianInterpolationWeight]
  linarith only [hzero,h1,h2]

theorem layer_zero {x : LayerParameters} (hx : x ∈ layerBox K₀)
    (ht : 0 ≤ x.1 0) (hz : layerSize x ≤ 0) :
    x.2.1 = 0 ∧ (x.1 0 = 0 ∨ x.2.2.1 = 0 ∧ x.2.2.2 = 0) := by
  have hu := hx.2.2.1.1
  have hv := hx.2.2.2.1
  have h0 := hx.2.1.1
  unfold layerSize at hz
  have hn := mul_nonneg (add_nonneg hu hv) ht
  refine ⟨by linarith only [h0,hn,hz],?_⟩
  rcases ht.eq_or_lt with h|h
  · exact Or.inl h.symm
  have hh : x.2.2.1 + x.2.2.2 ≤ 0 :=
    nonpos_of_mul_nonpos_left (by linarith only [h0,hz]) h
  exact Or.inr ⟨by linarith only [hu,hv,hh],by linarith only [hu,hv,hh]⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
