module
public import RawResidualToGain
public import JSPPenrose.RawAxialResidual
import all ChartFreezing
import all ProofAffine.GradientAffine

/-! Scale-independent affine improvement for the ordinary moving-axis coefficient equation. -/
@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian TopologicalSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

theorem raw_axial_affine_improvement {ℓ S : ℝ} (hℓ : 0<ℓ) (hℓ1 : ℓ≤1) (hS : 0≤S) :
    ∃ β > (0:ℝ), β<1 ∧ ∃ ρ > (0:ℝ), ρ<1/16 ∧ ∃ δ > (0:ℝ),
    ∀ (G : TensorField) (χ f : SpatialPoint → ℝ) (U : Set SpatialPoint)
      (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → closedBall 0 1 ⊆ U → ContDiffOn ℝ 2 f U →
      (∀ i j, ContinuousOn (fun y => G y i j) U) → ContinuousOn χ U →
      (∀ i j, ContinuousOn (fun y => metricAxialPrincipal (G y) (χ y) (gradient f y) i j) U) →
      1/2≤‖p‖ → 0<σ → 0≤e → e≤ℓ/54 → e≤δ → σ≤δ →
      let O := closedBall (0:SpatialPoint) 1
      let A := fun y => metricAxialPrincipal (G y) (χ y) (gradient f y)
      (∀ y ∈ O, ‖Elliptic.matrixCLM (G y)-1‖≤e) →
      (∀ y ∈ O, ℓ≤χ y ∧ χ y≤1) → (∀ y ∈ O, |f y-(p y+b)|≤σ) →
      (∀ y ∈ O, |principalValue A f y|≤σ*S) →
      ∃ (p' : SpatialPoint →L[ℝ] ℝ) (b' : ℝ), 1/4≤‖p'‖ ∧ ‖p'-p‖+|b'-b|≤(4/ρ+2)*σ ∧
        ∀ x ∈ closedBall (0:SpatialPoint) ρ, |f x-(p' x+b')|≤σ*ρ^(1+β) := by
  let r := (1/2:ℝ)
  have hr : 0<r := by norm_num [r]
  have hr1 : r<1 := by norm_num [r]
  obtain ⟨D,hD,residual⟩ := raw_axial_residual_from_values 0 hr.le hr1 hℓ hℓ1 hS
  obtain ⟨β,hβ,hβ1,ρ,hρ,hρ16,hρr,ξ,hξ,gain⟩ :=
    exists_affine_gain_of_small_frozen_residual (D:=D) hr hℓ hℓ1 hS
  obtain ⟨t,ht,small⟩ := residual ξ hξ
  let δ := min t (ρ/16)
  refine ⟨β,hβ,hβ1,ρ,hρ,hρ16,δ,lt_min ht (by positivity),?_⟩
  intro G χ f U p b σ e hU hOU hf hG hχ hA hp hσ he heℓ heδ hσδ O A hnear hrange hflat hsource
  let I := closedBall (0:SpatialPoint) r
  have hIO : I ⊆ O := closedBall_subset_closedBall hr1.le
  have hIU := hIO.trans hOU
  let w := normalizedAffineError f p b σ
  let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
  let d := normalize v
  let s := fun y => σ⁻¹ * principalValue A f y
  have hw : ContDiffOn ℝ 2 w U := contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  have hvn : ‖v‖=‖p‖ := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hvn]; linarith)
  have hs : ContinuousOn s I := continuousOn_const.mul
    (principal_continuous_local hU hf hIU (fun i j => (hA i j).mono hIU))
  have hsBound (x : SpatialPoint) (hx : x∈I) : |s x|≤S := by
    dsimp only [s]
    rw [abs_mul,abs_of_pos (inv_pos.mpr hσ)]
    exact (mul_le_mul_of_nonneg_left (hsource x (hIO hx)) (inv_nonneg.mpr hσ.le)).trans_eq (by field_simp)
  obtain ⟨hgrad,hmem,hres⟩ := small G χ f U p b σ e hU hOU hf hG hχ hA hp hσ he heℓ
    (heδ.trans (min_le_left _ _)) (hσδ.trans (min_le_left _ _)) hnear hrange hflat hsource
  obtain ⟨m,k,hm,hk,herr⟩ := gain d w χ s U (norm_normalize hv) hU hIU hw
    (fun x hx => normalizedAffineError_value_bound f p b hσ x (hflat x (hIO hx))) hgrad
    (hχ.mono hIU) (fun x hx => hrange x (hIO hx)) hs hsBound hmem hres
  exact lift_normalized_affine_gain hρ hσ (hσδ.trans (min_le_right _ _)) f p m b k hp hm hk herr
end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.raw_axial_affine_improvement
