import JSPPenrose.AMOuterBarrierCompact
import JSPPenrose.ConstantTraceInitialData
import JSPPenrose.LevelTensorTrace

/-! A prescribed metric multiple shifts level traces by twice its value and retains the metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable {F : M → ℝ} {α β A C : ℝ}

def shifted (D : SmoothInitialData M) {F : M → ℝ}
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F) : SmoothInitialData M where
  metric := D.metric
  secondFundamentalForm := fun x => (1:ℝ) • D.secondFundamentalForm x + F x • D.metric.inner x
  tensor_symmetric x v w := by
    change 1 * D.secondFundamentalForm x v w + F x * D.metric.inner x v w =
      1 * D.secondFundamentalForm x w v + F x * D.metric.inner x w v
    rw [D.tensor_symmetric x v w, D.metric.symm x v w]
  tensor_smooth := by
    have ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1:ℝ)) := contMDiff_const
    exact (ha.smul_section D.tensor_smooth).add_section
      (hF.smul_section D.metric.contMDiff)
  compact_boundary := D.compact_boundary

theorem shifted_trace (D : SmoothInitialData M)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F) (p : M) :
    (shifted D hF).intrinsicTrace (shifted D hF).secondFundamentalForm p =
      D.intrinsicTrace D.secondFundamentalForm p + 3 * F p := by
  have h := D.affineSecondFundamental_trace 1 (F p) p
  rw [one_mul] at h
  exact h

theorem shifted_jang (D : SmoothInitialData M)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F) (u : M → ℝ) (p : M) :
    (shifted D hF).jangTensorTrace (shifted D hF).secondFundamentalForm u p =
      D.jangTensorTrace D.secondFundamentalForm u p + (2 + 1 / D.jangWeight u p ^ 2) * F p := by
  rw [jangTensorTrace,shifted_trace]
  change _ - (1 * D.secondFundamentalForm p (D.gradient u p) (D.gradient u p) +
    F p * D.metric.inner p (D.gradient u p) (D.gradient u p)) / D.jangWeight u p ^ 2 = _
  rw [jangTensorTrace,← D.tangentNorm_sq]
  have hp := D.jangWeight_pos u p
  field_simp
  rw [weight_sq]
  ring

theorem shifted_level (D : SmoothInitialData M)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F) (hr : mvfderiv (I:=𝓡∂ 3) u p ≠ 0) :
    (shifted D hF).levelTensorTrace u p = D.levelTensorTrace u p + 2 * F p := by
  rw [levelTensorTrace,shifted_trace]
  change _ - (1 * D.secondFundamentalForm p (D.unitGradient u p) (D.unitGradient u p) +
    F p * D.metric.inner p (D.unitGradient u p) (D.unitGradient u p)) = _
  rw [D.unitGradient_unit hr,levelTensorTrace]
  ring

theorem affine_level (D : SmoothInitialData M)
    (hr : mvfderiv (I:=𝓡∂ 3) u p ≠ 0) (α β : ℝ) :
    (D.affineSecondFundamental α β).levelTensorTrace u p =
      α * D.levelTensorTrace u p + 2 * β := by
  rw [levelTensorTrace,D.affineSecondFundamental_trace]
  change _ - (α * D.secondFundamentalForm p (D.unitGradient u p) (D.unitGradient u p) +
    β * D.metric.inner p (D.unitGradient u p) (D.unitGradient u p)) = _
  rw [D.unitGradient_unit hr,levelTensorTrace]
  ring

theorem shifted_equation (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F)
    (he : (shifted D hF).regularizedJang (shifted D hF).secondFundamentalForm m u p +
      ν * (shifted D hF).laplacian u p = 0) :
    L D u ν u p = D.jangWeight u p * (D.jangTensorTrace D.secondFundamentalForm u p +
      (2 + 1 / D.jangWeight u p ^ 2) * F p + m * u p) := by
  have h := eqn he
  rw [forcing,shifted_jang] at h
  exact h

theorem weight_neg (D : SmoothInitialData M) (u : M → ℝ)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (p : M) :
    D.jangWeight (fun y => -u y) p = D.jangWeight u p := by
  have hh := grad_mul D (-1) hu p
  simp only [neg_one_mul,neg_one_smul] at hh
  simp only [jangWeight,hh,D.tangentNorm_sq,map_neg,_root_.neg_apply,neg_neg]

theorem L_neg (D : SmoothInitialData M) (u : M → ℝ)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (ν : ℝ) (p : M) :
    L D (fun y => -u y) ν (fun y => -u y) p = - L D u ν u p := by
  have hh := grad_mul D (-1) hu p
  have hl := L_scale D u ν (-1) hu p
  simp only [neg_one_mul,neg_one_smul] at hh hl
  rw [← hl]
  simp only [L,weight_neg D u hu,hh,map_neg,_root_.neg_apply,neg_neg]

theorem both_sides (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hb : Bounds D χ C p)
    (hA : 0 < A) (he : (shifted D hF).regularizedJang (shifted D hF).secondFundamentalForm m u p +
      ν * (shifted D hF).laplacian u p = 0) :
    (A + C ≤ F p → ForcedAbove D u ν m A p) ∧
    (F p ≤ -(A + C) → ForcedAbove D (fun y => -u y) ν m A p) := by
  have h := abs_le.mp (hb.K_offset u)
  have ht := abs_le.mp hb.trace
  have hC := hb.pos
  have hw := D.jangWeight_pos u p
  have h1 : 0 ≤ 1 / D.jangWeight u p ^ 2 := by positivity
  constructor
  · intro hf
    unfold ForcedAbove
    rw [shifted_equation hF he,mul_comm _ (D.jangWeight u p)]
    apply mul_le_mul_of_nonneg_left _ hw.le
    linarith only [h.2,ht.1,hf,hA,
      mul_nonneg h1 (show 0 ≤ F p by linarith only [hA,hC,hf])]
  · intro hf
    unfold ForcedAbove
    rw [weight_neg D u hu,L_neg D u hu,shifted_equation hF he,
      ← mul_neg,mul_comm _ (D.jangWeight u p)]
    apply mul_le_mul_of_nonneg_left _ hw.le
    linarith only [h.1,ht.2,hf,hA,
      mul_nonpos_of_nonneg_of_nonpos h1 (show F p ≤ 0 by linarith only [hA,hC,hf])]

end JSPPenrose.AMOuter.Gradient
