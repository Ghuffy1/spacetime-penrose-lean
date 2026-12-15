import JSPPenrose.VariationCommonSign

/-! The detecting displacements are actual smooth scalar functions supported in the interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable {A S T : Type*}
variable {U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)}

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    [TopologicalSpace T] [CompactSpace T] {x : X} {t : T}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

def InteriorTest (f : X → ℝ) := C∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ (𝓡∂ 3).interior X

namespace TraceFamily
variable (F : TraceFamily X T)

def Detect := {f : X → ℝ // InteriorTest f ∧ ∀ s y, y ∈ F.surface s → 0 ≤ f y * F.trace s y}

lemma signed_bump (hi : x ∈ (𝓡∂ 3).interior X) (ht : x ∈ F.surface t) (hn : F.trace t x ≠ 0) :
    ∃ f : F.Detect, 0 < f.val x * F.trace t x := by
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) x).mem_iff.mp
    (F.shared_sign hi ht hn)
  let f := fun y => F.trace t x * b y
  have hs : tsupport f ⊆ tsupport b := by
    refine closure_mono ?_
    intro y hy h
    exact hy (show F.trace t x * b y = 0 by rw [show b y = 0 from h,mul_zero])
  have hc : HasCompactSupport f := b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs
  have hf : InteriorTest f := ⟨contMDiff_const.mul b.contMDiff,hc,fun _ h => (hb (hs h)).1⟩
  refine ⟨⟨f,hf,?_⟩,?_⟩
  · intro s y hy
    change 0 ≤ F.trace t x * b y * F.trace s y
    by_cases he : b y = 0
    · rw [he,mul_zero,zero_mul]
    have hp := (hb (subset_closure he)).2 s hy
    rw [mul_comm (F.trace t x),mul_assoc]
    exact mul_nonneg b.nonneg hp.le
  change 0 < F.trace t x * b x * F.trace t x
  rw [b.eq_one,mul_one]
  exact mul_self_pos.mpr hn

end TraceFamily
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
