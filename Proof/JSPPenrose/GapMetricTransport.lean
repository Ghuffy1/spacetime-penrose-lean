import JSPPenrose.GapStepData
import JSPPenrose.GapUniformTransport

/-! Uniformity for the entire metric chart, all unit directions and all bounded metric difference quotients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}

theorem metric_transport (a₀ : SpatialPoint) (hA : IsCompact A)
    (hg : ContinuousOn g A) (hi : ContinuousOn (fun x => (g x)⁻¹) A)
    (hp : ∀ x ∈ A, (g x).PosDef) (L : ℝ) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∀ x ∈ A, ∀ n : SpatialPoint, ‖n‖ = 1 →
      ∀ T : CovariantTensor, ‖T‖ ≤ L → Tᵀ = T →
      ∀ t : ℝ, |t| ≤ d → ∃ (Q : CovariantTensor) (a : ℝ), ‖Q‖ ≤ C ∧ |a| ≤ C ∧
        Qᵀ *ᵥ n.ofLp = rowData a₀ x ∧ stepMatrix Q t * (g x)⁻¹ * (stepMatrix Q t)ᵀ =
          (1+t*a)^2 • ((g x)⁻¹+t • T) := by
  have hc := (hA.prod ((isCompact_sphere 0 1).prod (isCompact_closedBall 0 L))).image_of_continuousOn
    (input_continuous a₀ hg hi L)
  have hunit (n : SpatialPoint) (hn : ‖n‖ = 1) : n.ofLp ⬝ᵥ n.ofLp = 1 := by
    rw [self_dot,hn,one_pow]
  obtain ⟨C,hC,d,hd,hs⟩ := uniform_transport hc (by
    rintro _ ⟨⟨x,n,T⟩,⟨hx,hn,_⟩,rfl⟩
    change covSquare (g x)⁻¹ n.ofLp ≠ 0
    have hh := hunit n (by simpa only [mem_sphere,dist_zero_right] using hn)
    apply (covSquare_pos (hp x hx).inv _).ne'
    intro he
    simp [he] at hh)
  refine ⟨C,hC,d,hd,?_⟩
  intro x hx n hn T hT ht t h
  have hg' := hp x hx
  exact hs (g x)⁻¹ (g x) T n.ofLp (rowData a₀ x) ⟨(x,n,T),⟨hx,by simpa only [mem_sphere,dist_zero_right] using hn,
    by simpa only [mem_closedBall,dist_zero_right] using hT⟩,rfl⟩ (symmetric_real hg'.inv)
    (symmetric_real hg') (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg'.det_pos.ne'))
      ht (hunit _ hn) t h

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
