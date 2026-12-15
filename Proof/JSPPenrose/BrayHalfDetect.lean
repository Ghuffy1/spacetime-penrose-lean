import JSPPenrose.BrayHalfPatch

/-! Smooth compact tests detect distributions represented by continuous functions. -/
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

local instance BrayHalfDetectMeas : MeasurableSpace M := borel M
local instance BrayHalfDetectBorel : BorelSpace M := ⟨rfl⟩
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


omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Test.mono (hw : Test W w) (h : W ⊆ A) : Test A w :=
  ⟨hw.smooth,hw.inside.trans h,hw.compact⟩

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Test.mul_cont (hw : Test W w) (ho : IsOpen W) (hf : ContinuousOn f W) :
    Continuous (fun x => w x * f x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ W
  · exact hw.smooth.continuous.continuousAt.mul (hf.continuousAt (ho.mem_nhds hx))
  apply (continuousAt_const (y:=(0:ℝ))).congr
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hw.inside h))]
    with y hy
  simp [show w y = 0 from hy]

theorem Test.mul_int (hw : Test W w) (D : SmoothInitialData M) (ho : IsOpen W)
    (hf : ContinuousOn f W) : Integrable (fun x => w x * f x) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  exact (hw.mul_cont ho hf).integrable_of_hasCompactSupport hw.compact.mul_right

theorem detect (D : SmoothInitialData M) (ho : IsOpen W) (hf : ContinuousOn f W)
    (hg : ContinuousOn g W)
    (he : ∀ w, Test W w → (∀ x, 0 ≤ w x) →
      (∫ x, w x * f x ∂D.volume) ≤ ∫ x, w x * g x ∂D.volume)
    (hp : p ∈ W) : f p ≤ g p := by
  let : D.volume.IsOpenPosMeasure := D.volume_isOpenPosMeasure
  by_contra! hn
  have h : ∀ᶠ x in 𝓝 p, g x < f x :=
    ((hg.continuousAt (ho.mem_nhds hp)).eventually_lt (hf.continuousAt (ho.mem_nhds hp)) hn)
  obtain ⟨w,_,hw⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=𝓡∂ 3) p).mem_iff.mp
    (inter_mem (ho.mem_nhds hp) h)
  have ht : Test W (w : M → ℝ) :=
    ⟨w.contMDiff,fun _ hx => (hw hx).1,w.hasCompactSupport⟩
  have hpos : ∀ x, 0 ≤ w x * f x - w x * g x := by
    intro x
    by_cases hx : w x = 0
    · simp [hx]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (show g x < f x from
      (hw (subset_closure hx)).2).le w.nonneg)
  have hp' : 0 < ∫ x, w x * f x - w x * g x ∂D.volume := by
    apply (integral_pos_iff_support_of_nonneg hpos
      ((ht.mul_int D ho hf).sub (ht.mul_int D ho hg))).mpr
    exact ((ht.mul_cont ho hf).sub (ht.mul_cont ho hg)).isOpen_support.measure_pos D.volume
      ⟨p,show w p * f p - w p * g p ≠ 0 from by
        rw [w.eq_one,one_mul,one_mul]; exact sub_ne_zero.mpr hn.ne'⟩
  rw [integral_sub (ht.mul_int D ho hf) (ht.mul_int D ho hg)] at hp'
  exact (he _ ht fun _ => w.nonneg).not_gt (sub_pos.mp hp')

theorem detect_eq (D : SmoothInitialData M) (ho : IsOpen W) (hf : ContinuousOn f W)
    (hg : ContinuousOn g W)
    (he : ∀ w, Test W w → (∫ x, w x * f x ∂D.volume) = ∫ x, w x * g x ∂D.volume) :
    EqOn f g W := fun _ hp => le_antisymm
  (detect D ho hf hg (fun w hw _ => (he w hw).le) hp)
  (detect D ho hg hf (fun w hw _ => (he w hw).ge) hp)

theorem WeakOn.mono (hf : WeakOn D W u f) (h : A ⊆ W) : WeakOn D A u f :=
  fun w hw => hf w (hw.mono h)

theorem WeakOn.unique (h : WeakOn D W u f) (h' : WeakOn D W u g) (ho : IsOpen W)
    (hf : ContinuousOn f W) (hg : ContinuousOn g W) : EqOn f g W :=
  detect_eq D ho hf hg fun w hw => tendsto_nhds_unique (h w hw) (h' w hw)

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

