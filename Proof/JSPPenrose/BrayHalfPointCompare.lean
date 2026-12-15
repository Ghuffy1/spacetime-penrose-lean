import JSPPenrose.BrayHalfDetect

/-! Comparison bounds for the common distributional limit pass to points. -/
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

local instance BrayHalfPointCompareMeas : MeasurableSpace M := borel M
local instance BrayHalfPointCompareBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {u : ℕ → M → ℝ} {A V₀ : Set M}


theorem WeakOn.compare {v : ℕ → M → ℝ} (hf : WeakOn D W u f) (hg : WeakOn D W v g)
    (ho : IsOpen W) (hcf : ContinuousOn f W) (hcg : ContinuousOn g W)
    (hu : ∀ i, ContinuousOn (u i) W) (hv : ∀ i, ContinuousOn (v i) W)
    (hle : ∀ i, ∀ x ∈ W, u i x ≤ v i x) (hp : p ∈ W) : f p ≤ g p := by
  refine detect D ho hcf hcg ?_ hp
  intro w hw hw'
  apply le_of_tendsto_of_tendsto (hf w hw) (hg w hw)
  apply Eventually.of_forall
  intro i
  apply integral_mono (hw.mul_int D ho (hu i)) (hw.mul_int D ho (hv i))
  intro x
  by_cases hx : x ∈ W
  · exact mul_le_mul_of_nonneg_left (hle i x hx) (hw' x)
  simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport w from fun he => hx (hw.inside he))]

theorem perturb (D : SmoothInitialData M) (ho : IsOpen W) (hf : ContinuousOn f W)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    WeakOn D W (fun i x => f x + s i) f := by
  intro w hw
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hi := hw.smooth.continuous.integrable_of_hasCompactSupport (μ:=D.volume) hw.compact
  have he (i : ℕ) : (∫ x, w x * (f x + s i) ∂D.volume) =
      (∫ x, w x * f x ∂D.volume) + (∫ x, w x ∂D.volume) * s i := by
    simp_rw [mul_add]
    rw [integral_add (hw.mul_int D ho hf) (hi.mul_const _),integral_mul_const]
  simp_rw [he]
  simpa using ((hs.mono_left seqLim_le).const_mul (∫ x, w x ∂D.volume)).const_add
    (∫ x, w x * f x ∂D.volume)

theorem WeakOn.bounds (hf : WeakOn D W u f) (hcf : ContinuousOn f W)
    (hu : Minimizing D W u) (hl : Lower D W g) (hh : Upper D W h)
    (hb : ∀ i, ∀ x ∈ W, g x - 2 * slack i ≤ u i x ∧ u i x ≤ -h x + 2 * slack i)
    (hp : p ∈ W) : f p ∈ Icc (0:ℝ) 1 ∧ g p ≤ f p ∧ f p ≤ -h p := by
  have hc (i) := (hu.datum i).smooth.continuous.continuousOn (s:=W)
  have hzero (a : ℝ) : WeakOn D W (fun _ _ => a) (fun _ => a) :=
    fun _ _ => tendsto_const_nhds
  have h₁ : Tendsto (fun i => 2 * slack i) atTop (𝓝 0) := by
    simpa using slack_zero.const_mul 2
  have hg := hl.smooth.continuous.continuousOn (s:=W)
  have hh' := hh.smooth.continuous.neg.continuousOn (s:=W)
  refine ⟨⟨(hzero 0).compare hf hu.openSet continuousOn_const hcf
    (fun _ => continuousOn_const) hc (fun i x _ => (hu.bounds i x).1) hp,
    hf.compare (hzero 1) hu.openSet hcf continuousOn_const hc
    (fun _ => continuousOn_const) (fun i x _ => (hu.bounds i x).2) hp⟩,?_,?_⟩
  · have h₂ : Tendsto (fun i => -(2 * slack i)) atTop (𝓝 0) := by simpa using h₁.neg
    exact (perturb D hu.openSet hg h₂).compare hf hu.openSet hg hcf
      (fun _ => hg.add continuousOn_const) hc (fun i x hx => (hb i x hx).1) hp
  exact hf.compare (perturb D hu.openSet hh' h₁) hu.openSet hcf hh' hc
    (fun _ => hh'.add continuousOn_const) (fun i x hx => (hb i x hx).2) hp

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

