import JSPPenrose.AMOuterWallTrials

/-! Cutting off a minimizing transition at the boundary preserves the one-sided inequality up to twice the discarded trace cost. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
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

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

theorem remove_bound [SecondCountableTopology M] (D : SmoothInitialData M) (hf : Admissible f)
    (hη : SmoothUnit η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior M) :
    (∫ x, η x * speed D f x ∂D.volume) ≤ (∫ x, f x * speed D η x ∂D.volume) +
      (total D f - D.minimumSmoothEnclosingArea) := by
  have hz : SmoothUnit (fun _ : M => (0:ℝ)) :=
    ⟨contMDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have hu := hf.splice hη hc hi hz
  have h₁ := int_speed D hf.unit.1 hf.compact
  have h₂ := mul_speed D hf.unit.1 hf.compact hη.1.continuous
  have h₃ := int_speed D hu.unit.1 hu.compact
  have h₄ := mul_speed D hη.1 hc hf.unit.1.continuous
  have ht := integral_mono h₃ ((h₁.sub h₂).add h₄) (fun x => by
    have hh := blend_bound D hη hz hf.unit x
    have h0 : speed D (fun _ => 0) x = 0 := speed_zero D (EventuallyEq.refl _ _)
    rw [h0,mul_zero,zero_add,zero_sub,abs_neg,abs_of_nonneg (hf.unit.2 x).1,
      mul_comm (speed D η x)] at hh
    exact hh)
  rw [integral_add' (h₁.sub h₂) h₄,integral_sub' h₁ h₂] at ht
  have ha := hu.lower D
  unfold total at ha ⊢
  linarith only [ha,ht]

theorem damp_bound [SecondCountableTopology M] (D : SmoothInitialData M) (hf : Admissible f)
    (hη : SmoothUnit η) (hc : HasCompactSupport η) (hu : SmoothUnit u)
    (hi : tsupport u ⊆ (𝓡∂ 3).interior M) :
    (∫ x, η x * speed D (fun y => u y * f y) x ∂D.volume) ≤
      (∫ x, (u x*f x) * speed D η x ∂D.volume) +
        ((total D f - D.minimumSmoothEnclosingArea) +
          2 * ∫ x, η x * (f x * speed D u x) ∂D.volume) := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hζ := smooth_prod hη hu
  have ht := remove_bound D hf hζ hc.mul_right (tsupport_mul_subset_right.trans hi)
  have ha := mul_speed D hf.unit.1 hf.compact hζ.1.continuous
  have hb := mul_speed D hη.1 hc (smooth_prod hu hf.unit).1.continuous
  have he : Integrable (fun x => η x * (f x * speed D u x)) D.volume :=
    (hη.1.continuous.mul (hf.unit.1.continuous.mul (speed_cont D hu.1))).integrable_of_hasCompactSupport
      hc.mul_right
  have hj := mul_speed D (smooth_prod hu hf.unit).1 hf.compact.mul_left hη.1.continuous
  have hk := mul_speed D hζ.1 hc.mul_right hf.unit.1.continuous
  have h₁ := integral_mono hj (ha.add he) (fun x => by
    apply (mul_le_mul_of_nonneg_left (speed_product D hu hf.unit x) (hη.2 x).1).trans
    simp only [Pi.add_apply]
    exact le_of_eq (by ring))
  have h₂ := integral_mono hk (hb.add he) (fun x => by
    apply (mul_le_mul_of_nonneg_left (speed_product D hη hu x) (hf.unit.2 x).1).trans
    simp only [Pi.add_apply]
    exact le_of_eq (by ring))
  rw [integral_add' ha he] at h₁
  rw [integral_add' hb he] at h₂
  linarith only [h₁,h₂,ht]

theorem damp_fills (e : AsymptoticEnd M) (D : SmoothInitialData M) (hf : Admissible f)
    (hu : SmoothUnit u) (hz : ∀ p ∈ (𝓡∂ 3).boundary M, u =ᶠ[𝓝 p] fun _ => 0)
    (he : ∀ η : M → ℝ, SmoothUnit η → HasCompactSupport η → tsupport η ⊆ S →
      (∫ x, η x * (f x * speed D u x) ∂D.volume) ≤ ε) :
    FillsIn D S (fun y => 1-u y*f y) ((total D f - D.minimumSmoothEnclosingArea)+2*ε) := by
  let : SecondCountableTopology M := e.secondCountableTopology
  have hs := smooth_prod hu hf.unit
  refine ⟨(smooth_compl hs).1,?_,?_⟩
  · intro η hη hc hS
    have hi : tsupport u ⊆ (𝓡∂ 3).interior M := fun y hy =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr fun h =>
        (notMem_tsupport_iff_eventuallyEq.mpr (hz y h)) hy
    simp only [one_minus_speed D hs.1,sub_sub_cancel]
    apply (damp_bound D hf hη hc hu hi).trans
    exact add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left (he η hη hc hS)
      (by norm_num)) _) _
  intro F w hF hw hk _
  simp only [sub_sub_cancel]
  have ht := (D.integral_scalarGreenIntegrand_compact_test e F
    (fun y => (u y*f y)*w y) hF (hs.1.mul hw) hk.mul_left).2.2
  rw [ht]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
    simp only [(hz x hx).self_of_nhds,zero_mul]

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
