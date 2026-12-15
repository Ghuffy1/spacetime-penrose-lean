import JSPPenrose.BrayHalfDiffuse
import JSPPenrose.ConformalData

/-! Clipping a transition to one, and the weighted trace estimate it yields. -/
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

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

structure Cutoff (Ω : Set M) (θ : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ
  bounds : ∀ x, θ x ∈ Icc (0:ℝ) 1
  zero : ∀ x ∉ Ω, θ x = 0

def clip (f θ : M → ℝ) (x : M) : ℝ := 1 - (1-f x)*(1-θ x)

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Cutoff.clip_transition (h : Cutoff Ω θ) (hf : Transition Ω f) :
    Transition Ω (clip f θ) := by
  refine ⟨contMDiff_const.sub ((contMDiff_const.sub hf.smooth).mul
      (contMDiff_const.sub h.smooth)),fun x => ?_,fun x hx => ?_,?_⟩
  · obtain ⟨hf₀,hf₁⟩ := hf.bounds x
    obtain ⟨h₀,h₁⟩ := h.bounds x
    exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
      (sub_le_self 1 hf₀) (sub_nonneg.mpr h₁)).trans (by simpa using sub_le_self 1 h₀)),
      sub_le_self _ (mul_nonneg (sub_nonneg.mpr hf₁) (sub_nonneg.mpr h₁))⟩
  · simp [clip,h.zero x hx,hf.zero x hx]
  · obtain ⟨K,hK,hg⟩ := hf.tail
    exact ⟨K,hK,fun x hx hn => by simp [clip,hg x hx hn]⟩

omit [T2Space M] in
theorem clip_gradient (D : SmoothInitialData M) (h : Cutoff Ω θ) (hf : Transition Ω f)
    (x : M) : D.gradient (clip f θ) x =
      (1 - θ x) • D.gradient f x + (1 - f x) • D.gradient θ x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have hf' := hf.smooth.mdifferentiable (by simp) x
  have hθ := h.smooth.mdifferentiable (by simp) x
  have ha : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun y => 1-f y) x := mdifferentiableAt_const.sub hf'
  have hb : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun y => 1-θ y) x := mdifferentiableAt_const.sub hθ
  have hab : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun y => (1-f y)*(1-θ y)) x := ha.mul hb
  unfold SmoothInitialData.gradient clip
  rw [mvfderiv_fun_sub mdifferentiableAt_const hab,
    mvfderiv_fun_mul ha hb,
    mvfderiv_fun_sub mdifferentiableAt_const hf',mvfderiv_fun_sub mdifferentiableAt_const hθ]
  simp only [mvfderiv_const,zero_sub,map_neg,map_add,map_smul,smul_neg]
  abel

omit [T2Space M] in
theorem tangent_add_le (D : SmoothInitialData M) {x : M} (v w : SpatialTangent x) :
    D.tangentNorm x (v+w) ≤ D.tangentNorm x v + D.tangentNorm x w := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  simp only [D.tangentNorm_eq_bundle_norm]
  exact norm_add_le _ _

omit [T2Space M] in
theorem clip_speed_le (D : SmoothInitialData M) (h : Cutoff Ω θ) (hf : Transition Ω f)
    (x : M) : speed D (clip f θ) x ≤
      (1-θ x) * speed D f x + (1-f x) * speed D θ x := by
  unfold speed
  rw [clip_gradient D h hf]
  refine (tangent_add_le D _ _).trans ?_
  rw [D.tangentNorm_smul,D.tangentNorm_smul,abs_of_nonneg (sub_nonneg.mpr (h.bounds x).2),
    abs_of_nonneg (sub_nonneg.mpr (hf.bounds x).2)]

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Cutoff.outside (h : Cutoff Ω θ) {x : M} (hx : x ∉ closure Ω) :
    θ =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  exact h.zero _ (fun he => hy (subset_closure he))

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem compact_defect (hf : Transition Ω f) (hw : ∀ x ∉ closure Ω, w x = 0) :
    HasCompactSupport (fun x => (1-f x)*w x) := by
  obtain ⟨K,hK,hg⟩ := hf.tail
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  apply hx
  by_cases h : x ∈ closure Ω
  · simp [hg x h hn]
  simp [hw x h]

theorem integrable_defect (D : SmoothInitialData M) (hf : Transition Ω f)
    (h : Cutoff Ω θ) (hu : Continuous U) :
    Integrable (fun x => U x ^ 4 * ((1-f x) * speed D θ x)) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hc : Continuous (fun x => (1-f x)*speed D θ x) :=
    (continuous_const.sub hf.smooth.continuous).mul (D.defining_gradient_norm_continuous _ h.smooth)
  exact ((hu.pow 4).mul hc).integrable_of_hasCompactSupport
    (compact_defect hf (fun x hx => speed_zero D (h.outside hx))).mul_left

theorem trace (D : SmoothInitialData M) (hf : Transition Ω f) (h : Cutoff Ω θ)
    (hu : Continuous U) :
    (∫ x, (U x ^ 4 * θ x) * speed D f x ∂D.volume) ≤
      (∫ x, U x ^ 4 * ((1-f x) * speed D θ x) ∂D.volume) + (cost D U f - area D Ω U) := by
  have hl := integrable_speed (w:=fun x => U x ^ 4 * θ x) D hf ((hu.pow 4).mul h.smooth.continuous)
  have hr := integrable_defect D hf h hu
  have hf' := integrable_speed (w:=fun x => U x ^ 4) D hf (hu.pow 4)
  have hg := h.clip_transition hf
  have he : cost D U (clip f θ) +
      (∫ x, (U x ^ 4 * θ x) * speed D f x ∂D.volume) ≤
      cost D U f + ∫ x, U x ^ 4 * ((1-f x) * speed D θ x) ∂D.volume := by
    have hg' := integrable_speed (w:=fun x => U x ^ 4) D hg (hu.pow 4)
    unfold cost
    rw [← integral_add hg' hl,← integral_add hf' hr]
    apply integral_mono (hg'.add hl) (hf'.add hr)
    intro x
    dsimp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left (clip_speed_le D h hf x)
      (show 0 ≤ U x ^ 4 by positivity)]
  linarith only [he,area_le D U hg]

end Diffuse

end JSPPenrose.BrayHalf

