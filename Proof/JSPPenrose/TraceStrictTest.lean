import JSPPenrose.TraceLevelTest

/-! Making a non-strict supporting test strict without changing its first and second jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

def strictTest (φ : SpatialPoint → ℝ) (x y : SpatialPoint) := φ y - (‖y-x‖^2 * ‖y-x‖^2)

theorem strictTest_at (φ : SpatialPoint → ℝ) (x : SpatialPoint) :
    strictTest φ x x = φ x := by simp [strictTest]

theorem strictTest_neg {y : SpatialPoint} (hy : y ≠ x) (h : φ y ≤ 0) :
    strictTest φ x y < 0 := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  exact sub_neg.mpr (h.trans_lt (by positivity))

theorem strictTest_reg (h : ContDiffAt ℝ 2 φ x) : ContDiffAt ℝ 2 (strictTest φ x) x := by
  have hq : ContDiff ℝ 2 (fun y : SpatialPoint => ‖y-x‖^2) :=
    (show ContDiff ℝ 2 (fun y : SpatialPoint => y-x) from contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ)
  exact h.sub (hq.mul hq).contDiffAt

theorem grad_subtract (hf : DifferentiableAt ℝ f x) (hφ : DifferentiableAt ℝ φ x) (i : SpatialIndex) :
    partialD i (fun y => f y - φ y) x = partialD i f x - partialD i φ x := by
  unfold partialD
  rw [fderiv_fun_sub hf hφ]
  rfl

theorem strictTest_jets (g : TensorField) (h : ContDiffAt ℝ 2 φ x) :
    grad (strictTest φ x) x = grad φ x ∧
      coordinateHessian g (strictTest φ x) x = coordinateHessian g φ x := by
  let q := fun y : SpatialPoint => ‖y-x‖^2
  have hq : ContDiff ℝ 2 q := (show ContDiff ℝ 2 (fun y : SpatialPoint => y-x) from contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ)
  have hd := hq.differentiable (by norm_num)
  have hm : IsLocalMin q x := Eventually.of_forall fun y => by simp [q]
  have h₀ : q x = 0 := by simp [q]
  have h₁ (i : SpatialIndex) : partialD i q x = 0 := by
    unfold partialD
    rw [hm.fderiv_eq_zero]
    rfl
  have hg (i : SpatialIndex) : partialD i (strictTest φ x) x = partialD i φ x := by
    change partialD i (fun y => φ y - q y * q y) x = _
    rw [grad_subtract (φ:=fun y => q y*q y) (h.differentiableAt (by norm_num)) ((hd x).mul (hd x)),grad_mul (hd x) (hd x)]
    simp [h₀]
  have he (i : SpatialIndex) : partialD i (strictTest φ x) =ᶠ[𝓝 x]
      (fun y => partialD i φ y - (partialD i q y * q y + q y * partialD i q y)) := by
    filter_upwards [nearby_diff h] with y hy
    change partialD i (fun z => φ z - q z * q z) y = _
    rw [grad_subtract (φ:=fun y => q y*q y) hy ((hd y).mul (hd y)),grad_mul (hd y) (hd y)]
  have hh (i j : SpatialIndex) :
      partialD i (partialD j (strictTest φ x)) x = partialD i (partialD j φ) x := by
    have hp := partial_diff hq.contDiffAt (x:=x) j
    rw [grad_congr (he j),grad_subtract (φ:=fun y => partialD j q y * q y + q y * partialD j q y) (partial_diff h j)
      ((hp.mul (hd x)).add ((hd x).mul hp)),grad_add (f:=fun y => partialD j q y * q y) (z:=fun y => q y * partialD j q y) (hp.mul (hd x)) ((hd x).mul hp),
      grad_mul hp (hd x),grad_mul (hd x) hp]
    simp [h₀,h₁]
  refine ⟨funext hg,?_⟩
  ext i j
  change partialD i (partialD j (strictTest φ x)) x -
      ∑ k, coordinateChristoffel g x k i j * partialD k (strictTest φ x) x =
    partialD i (partialD j φ) x - ∑ k, coordinateChristoffel g x k i j * partialD k φ x
  simp only [hh,hg]

end JSPPenrose.FixedProfileJet.Exterior
