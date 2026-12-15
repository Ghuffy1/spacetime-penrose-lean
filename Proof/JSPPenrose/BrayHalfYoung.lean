import JSPPenrose.BrayHalfCutTail
import JSPPenrose.BrayHalfMissing

/-! Bound the first variation of weighted area by one Dirichlet increment. -/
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

local instance BrayHalfYoungMeas : MeasurableSpace M := borel M
local instance BrayHalfYoungBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {g e G : M → ℝ} {a d ε A B : ℝ}

omit [T2Space M] in
theorem speed_compare (D : SmoothInitialData M)
    (hv : Cutoff Ω θ) (hg : Cutoff Ω g) (x : M) :
    speed D θ x ≤ speed D (fun y => θ y - g y) x + speed D g x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have he : D.gradient θ x =
      D.gradient (fun y => θ y - g y) x + D.gradient g x := by
    unfold SmoothInitialData.gradient
    rw [mvfderiv_fun_sub (hv.smooth.mdifferentiable (by simp) _)
      (hg.smooth.mdifferentiable (by simp) _),map_sub,sub_add_cancel]
  unfold speed
  rw [he]
  exact tangent_add_le _ _ _

theorem product_bound {t u X Y : ℝ} (hε : 0 < ε) (ht : t ^ 2 ≤ X) (hu : u ^ 2 ≤ Y) :
    t * u ≤ ε * X + ε⁻¹ * Y := by
  apply le_of_mul_le_mul_left _ hε
  rw [mul_add,← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε.ne',one_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg ε),hu,
    sq_nonneg (ε * t - u),sq_nonneg (ε * t),sq_nonneg u]

omit [T2Space M] in
theorem defect_pointwise (D : SmoothInitialData M)
    (hf : Transition Ω f) (hv : Cutoff Ω θ) (hg : Cutoff Ω g)
    (hU : ∀ x, U x ^ 4 ≤ 1)
    (hG : ∀ x, 0 ≤ G x) (hs : ∀ x ∈ closure Ω, (1-f x)^2 ≤ G x)
    (hw : ∀ x, 0 ≤ w x) (he : ∀ x, (speed D g x - w x)^2 ≤ e x)
    (hε : 0 < ε) (x : M) :
    U x ^ 4 * ((1-f x) * speed D θ x) ≤ (1-f x)*w x + (2*ε)*G x +
      ε⁻¹ * (speed D (fun y => θ y - g y) x ^ 2 + e x) := by
  have h0 := sub_nonneg.mpr (hf.bounds x).2
  refine (mul_le_of_le_one_left (mul_nonneg h0 (speed_nonneg D θ x)) (hU x)).trans ?_
  by_cases hx : x ∈ closure Ω
  · have h₁ := product_bound hε (hs x hx) (le_refl (speed D (fun y => θ y - g y) x ^ 2))
    have h₂ := product_bound hε (hs x hx) (he x)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (speed_compare D hv hg x) h0]
  rw [speed_zero D (hv.outside hx),mul_zero]
  exact add_nonneg (add_nonneg (mul_nonneg h0 (hw x)) (mul_nonneg (by positivity) (hG x)))
    (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) ((sq_nonneg _).trans (he x))))

theorem defect_bound [SigmaCompactSpace M]
    (hv : Cutoff Ω θ) (hg : Cutoff Ω g)
    (hu : Continuous U) (hU : ∀ x, U x ^ 4 ≤ 1)
    (hG : MissingBound D Ω A B)
    (hc : Away D Ω U g) (he : FiniteEnergy D g)
    (hd : FiniteEnergy D (fun x => θ x - g x))
    (hε : 0 < ε) (ha : 0 < a) :
    ∃ C : ℝ, ∀ f, Transition Ω f → cost D (fun _ => 1) f ≤ A →
      (∫ x, U x ^ 4 * ((1-f x) * speed D θ x) ∂D.volume) ≤
        C * (cost D U f - area D Ω U) + (2*ε)*B +
        ε⁻¹ * (energy D (fun x => θ x - g x) + a) := by
  obtain ⟨w,e,hw,hw',he',hI,hpt⟩ := hc.approx hg he ha
  obtain ⟨C,hC⟩ := hw.bound
  refine ⟨C,fun f hf hA => ?_⟩
  obtain ⟨G,hGi,hBI,hG',hG''⟩ := hG f hf hA
  have hsum := (hw.integrable hf).add (hGi.const_mul (2*ε))
  have hds := (Integrable.add hd he').const_mul ε⁻¹
  have h := integral_mono (integrable_defect D hf hv hu) (hsum.add hds)
    (defect_pointwise D hf hv hg hU hG' hG'' hw' (fun x => (hpt x).2) hε)
  rw [integral_add' hsum hds,integral_add' (hw.integrable hf) (hGi.const_mul (2*ε)),
    integral_const_mul,integral_const_mul,integral_add' hd he'] at h
  exact h.trans (add_le_add (add_le_add (hC f hf) (mul_le_mul_of_nonneg_left hBI (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add_right hI.le _) (by positivity)))
end Diffuse

end JSPPenrose.BrayHalf

