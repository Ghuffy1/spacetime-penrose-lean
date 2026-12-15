import JSPPenrose.AMOuterMinSecant
import JSPPenrose.AMOuterMinRay

/-! Arbitrarily thin oriented panels identify the plane of any convergent sequence of interface conormals. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Curvature Curvature.Pinning
variable {x : SpatialPoint} {r R s σ : ℝ} {Λ : ℕ → Set M}
    {ρ t δ₀ : ℕ → ℝ} {e : SpatialIndex} {G : Seq} {a₀ : Field}
    {q : ℕ → SpatialPoint} {u₀ : ℕ → Co} {d : Co}

structure Rays (D : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (Λ : ℕ → Set M) (q : ℕ → SpatialPoint) (x : SpatialPoint) (t δ : ℕ → ℝ)
    (u : ℕ → Co) (d : Co) : Prop where
  hit : ∀ n, Hits D c (Λ n) (q n) (u n) (t n) (δ n)
  mem : ∀ n, c.chart.symm (q n) ∈ surface D (Λ n)
  pos : ∀ n, 0 < t n
  small : Lim t 0
  positive : ∀ n, 0 < δ n
  decay : Lim δ 0
  tends : Tendsto q atTop (𝓝 x)
  normal : Tendsto u atTop (𝓝 d)
  nonzero : d ≠ 0

theorem Rays.subseq (h : Rays D c Λ q x t δ₀ u₀ d) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) :
    Rays D c (Λ ∘ i) (q ∘ i) x (t ∘ i) (δ₀ ∘ i) (u₀ ∘ i) d :=
  ⟨fun n => h.hit _,fun n => h.mem _,fun n => h.pos _,h.small.comp hi,
    fun n => h.positive _,h.decay.comp hi,h.tends.comp hi,h.normal.comp hi,h.nonzero⟩

theorem Rays.phase (h : Rays D c Λ q x t δ₀ u₀ d) {v : SpatialPoint} (hv : ‖v‖ ≤ 1)
    (hd : d v < 0) :
    ∀ᶠ n in atTop, c.chart.symm (q n + t n • v) ∈ phase D (Λ n) := by
  have h₁ := ((show Continuous (fun d : Co => d v) by fun_prop).tendsto d).comp h.normal
  have h₂ := h.decay.neg
  rw [neg_zero] at h₂
  filter_upwards [h₁.eventually_lt h₂ hd] with n hn using h.hit n v hv hn

theorem Facing.contact (h : Facing D c x Λ ρ G a₀ e σ R s)
    (H : Rays D c Λ q x t δ₀ u₀ d) (hb : ∀ n, ρ n ≤ δ₀ n * t n)
    {v : SpatialPoint} (hv : ‖v‖ ≤ 1) (hd : d v < 0) :
    σ * fderiv ℝ a₀ x v ≤ 0 := by
  obtain ⟨Z,i,Q⟩ := h.panel
  obtain ⟨b,hb',he⟩ := h.encloses
  have hl := (tendsto_const_nhds (x:=σ)).mul (Q.secant H.tends H.small H.pos v)
  have hu := (tendsto_const_nhds (x:=(210:ℝ))).mul H.decay
  rw [mul_zero] at hu
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [H.phase hv hd,h.apart,H.tends.eventually (ball_mem_nhds x hb'),he,
    (shifted_tendsto H.tends H.small v).eventually (ball_mem_nhds x h.small)] with n hn ha hq he' hs
  have hl' : -105 * ρ n ≤ σ * G n (q n) := by
    have hh : |σ * G n (q n)| ≤ 105 * ρ n := by
      rw [abs_mul,h.sign,one_mul]
      exact he' _ hq (H.mem n)
    rw [neg_mul]
    exact (abs_le.mp hh).1
  have hu' : σ * G n (q n + t n • v) ≤ 105 * ρ n :=
    le_of_not_gt fun hh => (ha _ hs).1 hh hn
  rw [← mul_div_assoc,div_le_iff₀ (H.pos n),mul_sub]
  linarith only [hl',hu',hb n]

theorem Facing.trace_limit [SigmaCompactSpace M] (h : Facing D c x Λ ρ G a₀ e σ R s)
    (H : Rays D c Λ q x t δ₀ u₀ d) (hb : ∀ n, ρ n ≤ δ₀ n * t n)
    (B : Domain D K c x r) (hl : BinaryLimit D E Λ) :
    ∃ f, RegularInterface D E (c.chart.symm x) f ∧
      pullTrace D c x d = D.levelTensorTrace f (c.chart.symm x) := by
  obtain ⟨f,hf,he⟩ := h.regular B hl
  obtain ⟨Z,i,Q⟩ := h.panel
  have hm : fderiv ℝ (f ∘ c.chart.symm) x = σ • fderiv ℝ a₀ x := by
    have he' : f ∘ c.chart.symm =ᶠ[𝓝 x] fun y => σ * a₀ y := he
    rw [he'.fderiv_eq]
    exact (Q.smooth.diff.hasFDerivAt.const_mul σ).fderiv
  obtain ⟨k,hk,hk'⟩ := ray_multiplier H.nonzero (hf.coord_nonzero B.center)
    (fun v hv hd => by rw [hm]; exact h.contact H hb hv hd)
  refine ⟨f,hf,?_⟩
  rw [← pullTrace_value D B.center hf.smooth,hk',pullTrace_scale D c x hk]

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
