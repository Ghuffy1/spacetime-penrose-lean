import JSPPenrose.GapNonlinearTransport

/-! Uniform bounds and exact conformality for the normal constraint. -/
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

theorem solve_residual (hg : Gᵀ = G) (hh : Hᵀ = H) (hi : H * G = 1)
    (ht : Tᵀ = T) (hu : u ⬝ᵥ u = 1) (hp : covSquare G u ≠ 0)
    (hr : residual (((G,H,T,u,w),t),Q,a) = 0) :
    Qᵀ *ᵥ u = w ∧ stepMatrix Q t * G * (stepMatrix Q t)ᵀ = (1+t*a)^2 • (G+t • T) := by
  have he : (Q,a) = linearCorrection G H (correctionSource G T Q a t) u w :=
    sub_eq_zero.mp hr
  have hl := linear_equation hg hh hi (correction_symmetric hg ht Q a t) hu hp w
  rw [← he] at hl
  exact ⟨hl.1,corrected_conformal hl.2⟩


theorem residual_origin (p : TransportInput) (hu : covSquare p.1 p.2.2.2.1 ≠ 0) :
    ∃ x, (∀ y, residual ((p,0),y) = y-x) ∧ ContDiffAt ℝ 1 residual ((p,0),x) :=
  ⟨linearCorrection p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2, residual_zero p,
    residual_smooth ((p,0),_) hu⟩

theorem residual_uniform {K : Set TransportInput} (hK : IsCompact K)
    (hp : ∀ p ∈ K, covSquare p.1 p.2.2.2.1 ≠ 0) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∀ p ∈ K, ∀ t : ℝ, |t| ≤ d →
      ∃ y, ‖y‖ ≤ C ∧ residual ((p,t),y) = 0 :=
  uniform_solve (P:=TransportInput) (X:=TransportUnknown) hK residual
    (fun p hu => residual_origin p (hp p hu))

theorem uniform_transport {K : Set TransportInput} (hK : IsCompact K)
    (hp : ∀ p ∈ K, covSquare p.1 p.2.2.2.1 ≠ 0) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∀ (G H T : CovariantTensor) (u w : CartesianPoint),
      (G,H,T,u,w) ∈ K → Gᵀ = G → Hᵀ = H → H * G = 1 → Tᵀ = T → u ⬝ᵥ u = 1 →
      ∀ t : ℝ, |t| ≤ d → ∃ (Q : CovariantTensor) (a : ℝ),
        ‖Q‖ ≤ C ∧ |a| ≤ C ∧ Qᵀ *ᵥ u = w ∧
          stepMatrix Q t * G * (stepMatrix Q t)ᵀ = (1+t*a)^2 • (G+t • T) := by
  obtain ⟨C,hC,d,hd,hs⟩ := residual_uniform hK hp
  refine ⟨C,hC,d,hd,?_⟩
  intro G H T u w hk hg hh hi ht hu t hb
  obtain ⟨⟨Q,a⟩,hqa,he⟩ := hs _ hk t hb
  change max ‖Q‖ |a| ≤ C at hqa
  exact ⟨Q,a,(max_le_iff.mp hqa).1,(max_le_iff.mp hqa).2,
    solve_residual (w:=w) (t:=t) (a:=a) (Q:=Q) hg hh hi ht hu (hp (G,H,T,u,w) hk) he⟩

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
