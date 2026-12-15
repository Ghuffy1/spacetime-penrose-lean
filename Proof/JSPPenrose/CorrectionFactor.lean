import JSPPenrose.EstimateAverage

/-! Differentiation of a density with a fixed smooth coefficient and a parameter-dependent source at one endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {K : Set E} {D : T → Density} {F : T → Source} {P : (E × E) →L[ℝ] E}

structure Factored (K : Set E) (P : (E × E) →L[ℝ] E) (F : T → Source)
    (D : T → Density) : Prop where
  support : ∀ r, (D r).OnPairs K
  formula : ∃ a : E × E → ℝ, ContDiff ℝ ∞ a ∧ ∀ r p, D r p = a p * F r (P p)

theorem factor_deriv {d : Density} {f : Source} {a : E × E → ℝ}
    (ha : ContDiff ℝ ∞ a) (he : ∀ p, d p = a p * f (P p)) (v p : E × E) :
    d.tangent v p = fderiv ℝ a p v * f (P p) + a p * fderiv ℝ f.fn (P p) (P v) := by
  have hd : d.fn = fun z => a z * (f.fn ∘ P) z := funext he
  change fderiv ℝ d.fn p v = _
  have hf := f.smooth.differentiable (by simp)
  rw [hd,fderiv_fun_mul (ha.differentiable (by simp) p) ((hf.comp P.differentiable) p),
    fderiv_comp p (hf (P p)) P.differentiableAt,ContinuousLinearMap.fderiv]
  simp [mul_comm,add_comm]

theorem Factored.vel (h : Factored K P F D) (i : I) :
    Factored K P F (fun r => (D r).vel i) := by
  obtain ⟨a,ha,he⟩ := h.formula
  refine ⟨fun r => (h.support r).vel i,fun p => (p.2 i - p.1 i) * a p,
    (((smooth_component i).comp contDiff_snd).sub ((smooth_component i).comp contDiff_fst)).mul ha,?_⟩
  intro r p
  simp only [Density.vel,he,mul_assoc]

theorem Factored.tangent (h : Factored K P F D) (hk : IsClosed K)
    {v : E × E} (hv : P v = 0) :
    Factored K P F (fun r => (D r).tangent v) := by
  obtain ⟨a,ha,he⟩ := h.formula
  refine ⟨fun r => (h.support r).tangent hk v,fun p => fderiv ℝ a p v,
    (ha.fderiv_right (by simp)).clm_apply contDiff_const,?_⟩
  intro r p
  rw [factor_deriv ha (he r),hv,map_zero,mul_zero,add_zero]

theorem Factored.bound (h : Factored K P F D) (hk : IsCompact K)
    (hf : Estimate B (fun r => (F r).fn)) : Estimate B (fun r => (D r).fn) := by
  obtain ⟨a,ha,he⟩ := h.formula
  refine Estimate.localize (K := K ×ˢ K) (fun r => (h.support r).vanish)
    (Estimate.mul_on (hk.prod hk) ha.continuous (hf.comp P)) ?_
  intro r p hp
  simp only [indicator_of_mem hp,he]

theorem Factored.partial_bound (h : Factored K P F D) (hk : IsCompact K)
    {v : E × E} {i : I} (hv : P v = spatialDirection i)
    (hf : Estimate B (fun r => (F r).fn))
    (hd : Estimate B (fun r => ∂ₑ i (F r).fn)) :
    Estimate B (fun r => ((D r).tangent v).fn) := by
  obtain ⟨a,ha,he⟩ := h.formula
  have ha' : ContDiff ℝ ∞ (fun p => fderiv ℝ a p v) :=
    (ha.fderiv_right (by simp)).clm_apply contDiff_const
  refine Estimate.localize (K := K ×ˢ K)
    (fun r => ((h.support r).tangent hk.isClosed v).vanish)
    ((Estimate.mul_on (hk.prod hk) ha'.continuous (hf.comp P)).add
      (Estimate.mul_on (hk.prod hk) ha.continuous (hd.comp P))) ?_
  intro r p hp
  simp only [indicator_of_mem hp,factor_deriv ha (he r),hv,partialDerivative]

end JSPPenrose.RestCorrection
