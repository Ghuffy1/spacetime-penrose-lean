import JSPPenrose.AffineRegularPerturbation
import JSPPenrose.SmoothBarrierReduction
import JSPPenrose.AmbientRegularLevelPersistence

/-! Small affine perturbations with regular zero in a three-dimensional chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Function AsymptoticEnd
namespace SmoothWindow

abbrev Affine := ℝ × (SpatialPoint →L[ℝ] ℝ)

variable {f : SpatialPoint → ℝ} {x : SpatialPoint} {p : Affine} {V : Set SpatialPoint}

def translate (f : SpatialPoint → ℝ) (p : Affine) (x : SpatialPoint) :=
  f x + (p.1 + p.2 x)

def bad (f : SpatialPoint → ℝ) (x : SpatialPoint) : Affine :=
  (fderiv ℝ f x x - f x, - fderiv ℝ f x)

theorem bad_smooth (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (bad f) x := by
  have hd := hf.fderiv_right (m:=1) (by norm_num)
  exact ((hd.clm_apply contDiffAt_id).sub (hf.of_le (by norm_num))).prodMk hd.neg

theorem bad_characterization (hf : DifferentiableAt ℝ f x)
    (hz : translate f p x = 0) (hs : fderiv ℝ (translate f p) x = 0) : bad f x = p := by
  have hd : fderiv ℝ (translate f p) x = fderiv ℝ f x + p.2 :=
    (hf.hasFDerivAt.add (p.2.hasFDerivAt.const_add p.1)).fderiv
  have he : -fderiv ℝ f x = p.2 := neg_eq_of_add_eq_zero_right (hd.symm.trans hs)
  refine Prod.ext ?_ he
  change fderiv ℝ f x x - f x = p.1
  rw [translate,← he] at hz
  change f x + (p.1 + -(fderiv ℝ f x x)) = 0 at hz
  linarith

theorem dense_good (ho : IsOpen V) (hf : ContDiffOn ℝ 2 f V) :
    Dense {p : Affine | ∀ x ∈ V, translate f p x = 0 → fderiv ℝ (translate f p) x ≠ 0} := by
  have hd : DifferentiableOn ℝ (bad f) V := fun x hx =>
    ((bad_smooth ((hf x hx).contDiffAt (ho.mem_nhds hx))).differentiableAt one_ne_zero).differentiableWithinAt
  have hdim : dimH V < Module.finrank ℝ Affine := by
    refine ((dimH_mono (subset_univ V)).trans_eq (Real.dimH_univ_eq_finrank SpatialPoint)).trans_lt ?_
    have he : Module.finrank ℝ (SpatialPoint →L[ℝ] ℝ) = Module.finrank ℝ (SpatialPoint →ₗ[ℝ] ℝ) :=
      LinearMap.toContinuousLinearMap.symm.finrank_eq
    rw [Module.finrank_prod,he,Module.finrank_linearMap]
    norm_num [SpatialPoint]
  have hh := hd.dense_compl_image_of_dimH_lt_finrank hdim
  apply hh.mono
  intro p hp x hx hz hs
  apply hp
  exact ⟨x,hx,bad_characterization (((hf x hx).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by norm_num)) hz hs⟩

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
