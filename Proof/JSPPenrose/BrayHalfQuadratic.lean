import JSPPenrose.BrayHalfDatum

/-! First variations and quantitative control of the Euler equation. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfQuadraticMeas : MeasurableSpace M := borel M
local instance BrayHalfQuadraticBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


omit [T2Space M] in
theorem pairing_symm (D : SmoothInitialData M) (f w : M → ℝ) (x : M) :
    pairing D f w x = pairing D w f x := by
  rw [pairing,pairing,← D.gradient_pairing,← D.gradient_pairing,D.metric.symm]

omit [T2Space M] in
theorem pairing_self (D : SmoothInitialData M) (f : M → ℝ) (x : M) :
    pairing D f f x = speed D f x ^ 2 := by
  rw [pairing,← D.gradient_pairing,speed,D.tangentNorm_sq]

omit [T2Space M] in
theorem gradient_advance (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (t : ℝ) (x : M) : D.gradient (advance f t w) x =
      D.gradient f x + t • D.gradient w x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  unfold SmoothInitialData.gradient advance
  have hd := hw.mdifferentiable (by simp) x
  rw [mvfderiv_fun_add (g':=fun y => t*w y) (hf.mdifferentiable (by simp) _) (mdifferentiableAt_const.mul hd),
    mvfderiv_fun_mul (f:=fun _ : M => t) mdifferentiableAt_const hd,mvfderiv_const]
  simp only [smul_zero,add_zero,map_add,map_smul]

omit [T2Space M] in
theorem speed_advance (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (t : ℝ) (x : M) : speed D (advance f t w) x ^ 2 =
      speed D f x ^ 2 + 2*t*pairing D f w x + t^2 * speed D w x ^ 2 := by
  rw [pairing,← D.gradient_pairing]
  simp only [speed,D.tangentNorm_sq,gradient_advance D hf hw,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul]
  rw [D.metric.symm x (D.gradient f x) (D.gradient w x)]
  ring

theorem energy_advance
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (he : FiniteEnergy D f) (he' : FiniteEnergy D w) (t : ℝ) :
    energy D (advance f t w) =
      energy D f + 2*t*(∫ x, pairing D f w x ∂D.volume) + t^2 * energy D w := by
  have hp := (pairing_integrable hf hw he he').const_mul (2*t)
  have hi : Integrable (fun x => speed D f x ^ 2 + 2*t*pairing D f w x) D.volume :=
    Integrable.add he hp
  unfold energy
  simp_rw [speed_advance D hf hw]
  rw [integral_add hi (Integrable.const_mul he' (t^2)),integral_add he hp,
    integral_const_mul,integral_const_mul]

theorem dual_bound {e p m : ℝ} (he : 0 ≤ e)
    (hb : ∀ t : ℝ, 0 ≤ m + 2*t*p + t^2*e) : p^2 ≤ e*m := by
  rcases he.eq_or_lt with he|he
  · by_cases hp : p = 0
    · simp [hp,← he]
    have h := hb (-(m+1)/(2*p))
    rw [← he,mul_zero,add_zero,show 2*(-(m+1)/(2*p))*p = -(m+1) by field_simp] at h
    linarith only [h]
  have h := mul_nonneg he.le (hb (-p/e))
  field_simp at h
  linarith only [h]

theorem Datum.euler (hf : Datum W f) (ho : IsOpen W)
    (hw : Test W w) (D : SmoothInitialData M) :
    (∫ x, pairing D f w x ∂D.volume)^2 ≤ energy D w * (energy D f - minimum D W) := by
  apply dual_bound (e:=energy D w) (integral_nonneg (fun _ => sq_nonneg _))
  intro t
  have h := minimum_le (hf.vary hw t) D
  rw [energy_advance hf.smooth hw.smooth (hf.finite ho D) (hw.finite D)] at h
  linarith only [h]

theorem Datum.difference (hf : Datum W f) (hg : Datum W g)
    (ho : IsOpen W) (D : SmoothInitialData M) :
    energy D (fun x => f x - g x) ≤ 2 * (energy D f - minimum D W) +
      2 * (energy D g - minimum D W) := by
  have hav : Datum W (average f g) := by
    have heq : average f g = advance f (-1/2) (fun x => f x - g x) := by
      ext
      unfold average advance
      ring
    rw [heq]
    exact hf.vary (hf.sub hg) _
  have h₀ := hf.finite ho D
  have h₁ := hg.finite ho D
  have hd := finite_sub hf.smooth hg.smooth h₀ h₁
  have he : Integrable (fun x => (1/2:ℝ) * (speed D f x ^ 2 + speed D g x ^ 2)) D.volume :=
    (Integrable.add h₀ h₁).const_mul (1/2:ℝ)
  have he' := Integrable.const_mul hd (1/4:ℝ)
  have h := minimum_le hav D
  unfold energy at h ⊢
  simp_rw [parallelogram D hf.smooth hg.smooth] at h
  rw [integral_sub he he',integral_const_mul,integral_const_mul,integral_add h₀ h₁] at h
  linarith only [h]

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

