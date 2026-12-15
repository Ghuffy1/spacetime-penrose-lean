module

public import AffineIteration
public import RawAxialAffineGain
import all ChartFreezing

/-! Interior decay from one nonzero affine approximation, with a freely chosen gradient unit. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- The radius, exponent and tolerances are fixed before the solution, starting
ball and gradient unit. Only the value error on the starting ball is prescribed. -/
theorem raw_axial_decay_from_one_affine_ball {ℓ S : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hS : 0 ≤ S) :
    ∃ β > (0:ℝ), β < 1 ∧ ∃ ρ > (0:ℝ), ρ < 1/16 ∧ ∃ tolerance > (0:ℝ),
    ∀ (G : TensorField) (χ f : SpatialPoint → ℝ) (U : Set SpatialPoint)
      (center : SpatialPoint) (R θ σ : ℝ) (p₀ : SpatialPoint →L[ℝ] ℝ) (b₀ : ℝ),
      IsOpen U → closedBall center R ⊆ U → ContDiffOn ℝ 2 f U →
      (∀ i j, ContinuousOn (fun x => G x i j) U) → ContinuousOn χ U →
      (∀ i j, ContinuousOn (fun x => metricAxialPrincipal (G x) (χ x) (gradient f x) i j) U) →
      0 < R → 0 < θ → θ*(5/8) ≤ ‖p₀‖ → 0 < σ → σ ≤ tolerance →
      (∀ x ∈ closedBall center R, ‖Elliptic.matrixCLM (G x)-1‖ ≤ tolerance) →
      (∀ x ∈ closedBall center R, ℓ ≤ χ x ∧ χ x ≤ 1) →
      (∀ x ∈ closedBall center R, |f x-(p₀ (x-center)+b₀)| ≤ θ*(R*σ)) →
      (∀ x ∈ closedBall center R, R*|principalValue
        (fun z => metricAxialPrincipal (G z) (χ z) (gradient f z)) f x| ≤ θ*(σ*S)) →
      ∀ r, 0 < r → r ≤ R → ∃ (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ), θ/2 ≤ ‖p‖ ∧
        ∀ x ∈ closedBall center r, |f x-(p (x-center)+b)| ≤
          θ*(σ*R/ρ^(1+β)*(r/R)^(1+β)) := by
  obtain ⟨β,hβ,hβ₁,ρ,hρ,hρ₁₆,δ,hδ,hunit⟩ := raw_axial_affine_improvement hℓ hℓ₁ hS
  have hstep : improvesAffineApproximation ℓ S β ρ δ := hunit
  have hρ₁ : ρ < 1 := by linarith
  have hgap := sub_pos.mpr (Real.rpow_lt_one hρ.le hρ₁ hβ)
  let cost := 4/ρ+2
  have hcost : 0 < cost := by dsimp only [cost]; positivity
  let tol := min (min (ℓ/54) δ) ((1-ρ^β)/(8*cost))
  have htol : 0 < tol := lt_min (lt_min (by positivity) hδ) (by positivity)
  have htℓ : tol ≤ ℓ/54 := (min_le_left _ _).trans (min_le_left _ _)
  have htδ : tol ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨β,hβ,hβ₁,ρ,hρ,hρ₁₆,tol,htol,?_⟩
  intro G χ f U center R θ σ p₀ b₀ hU hOU hf hG hχ hA hR hθ hp₀ hσ hσt hnear hrange hflat hsource
  let u := normalizedAffineError f 0 0 θ
  let A := fun z => metricAxialPrincipal (G z) (χ z) (gradient f z)
  let Au := fun z => metricAxialPrincipal (G z) (χ z) (gradient u z)
  have huval (x : SpatialPoint) : u x = θ⁻¹*f x := by simp [u,normalizedAffineError]
  have hureg : ContDiffOn ℝ 2 u U :=
    contDiffOn_const.mul (hf.sub ((0 : SpatialPoint →L[ℝ] ℝ).contDiff.contDiffOn.add contDiffOn_const))
  have hAx (x : SpatialPoint) (hx : x ∈ U) : Au x = A x := by
    have hg : gradient f x = θ • gradient u x := by
      simpa only [map_zero,zero_add,u] using
        normalized_gradient_at ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
          (0 : SpatialPoint →L[ℝ] ℝ) 0 hθ.ne'
    exact (metricAxialPrincipal_smul (G x) (χ x) (gradient u x) θ hθ.ne').symm.trans
      (congrArg (metricAxialPrincipal (G x) (χ x)) hg.symm)
  have hscaledSource (x : SpatialPoint) (hx : x ∈ U) :
      principalValue Au u x = θ⁻¹*principalValue A f x := by
    simpa only [principalValue,hAx x hx] using (normalized_principal_at Au hU hf hx 0 0 θ)
  have hbudget : cost*σ/(1-ρ^β) ≤ 1/8 := by
    apply (div_le_iff₀ hgap).mpr
    have h := (le_div_iff₀ (show 0 < 8*cost by positivity)).mp
      (hσt.trans (show tol ≤ (1-ρ^β)/(8*cost) from min_le_right _ _))
    linarith
  have hp : 5/8 ≤ ‖θ⁻¹ • p₀‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hθ).le,← div_eq_inv_mul]
    exact (le_div_iff₀ hθ).mpr (by linarith)
  have hflat' (x : SpatialPoint) (hx : x ∈ closedBall center R) :
      |u x-((θ⁻¹ • p₀) (x-center)+θ⁻¹*b₀)| ≤ R*σ := by
    rw [huval,smul_apply,smul_eq_mul,←mul_add,←mul_sub,
      abs_mul,abs_of_pos (inv_pos.mpr hθ),←div_eq_inv_mul]
    exact (div_le_iff₀ hθ).mpr (by simpa only [mul_comm θ] using hflat x hx)
  have hsrc (x : SpatialPoint) (hx : x ∈ closedBall center R) :
      R*|principalValue Au u x| ≤ σ*S := by
    rw [hscaledSource x (hOU hx),abs_mul,abs_of_pos (inv_pos.mpr hθ),mul_left_comm,←div_eq_inv_mul]
    exact (div_le_iff₀ hθ).mpr (by simpa only [mul_comm θ] using hsource x hx)
  have hall := nonzero_affine_decay_from_unit_estimate hstep hβ hβ₁ hρ hρ₁ hS G χ u U
    center (θ⁻¹ • p₀) (θ⁻¹*b₀) hU hOU hureg hG hχ
    (fun i j => (hA i j).congr (fun x hx => congrFun (congrFun (hAx x hx) i) j))
    hR hp hσ htol.le htℓ htδ (hσt.trans htδ) hbudget hnear hrange hflat' hsrc
  intro r hr hrR
  obtain ⟨p,b,hp,hpb⟩ := hall r hr hrR
  refine ⟨θ • p,θ*b,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hθ.le]
    linarith only [mul_le_mul_of_nonneg_left hp hθ.le]
  · intro x hx
    have hid : f x-((θ • p) (x-center)+θ*b) = θ*(u x-(p (x-center)+b)) := by
      rw [huval,smul_apply,smul_eq_mul]
      field_simp
    rw [hid,abs_mul,abs_of_pos hθ]
    exact mul_le_mul_of_nonneg_left (hpb x hx) hθ.le

end JSPPenrose.FixedAxisFreezing
