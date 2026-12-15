import JSPPenrose.NullBallTimelike

/-! The nonnegative energy theorem for a boundaryless end follows from strict timelikeness after regularized conformal perturbation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open AsymptoticEnd WallExterior
variable {x : X} {f g : X → ℝ} {a s : ℝ}

def ChargesPositive (e : AsymptoticEnd X) : Prop :=
  ∀ (D : SmoothInitialData X) (Q : ADMCharges (e.metricInCoordinates D) (e.tensorInCoordinates D)),
    D.IsComplete → e.HasRequiredDecay D → D.HasIntegrableConstraints →
    D.SatisfiesDominantEnergyCondition → ‖Q.momentum‖ ≤ Q.energy

theorem positive_of_balls (he : (𝓡∂ 3).boundary X = ∅) (hk : e.compactSet.Nonempty)
    (hf : ∀ D : SmoothInitialData X, e.HasRequiredDecay D → Nonempty (BallProfile D))
    (hr : HalfInequality.{u}) : ChargesPositive e := by
  intro D Q hc hd hi hdec
  obtain ⟨_,g,hg,hn,_,_,_,_,_,_,_,_,_,_,s,hs,_,_,_,_,_,_,h1,h2,_,_,q₀,q',h4,_,_⟩ :=
    e.exists_actual_conformal_family D hd hk hi hdec (D.hasMarginalBoundary_of_boundary_empty he) hc
  by_contra! h
  let t : ℝ := (‖Q.momentum‖ - Q.energy) / s
  have ht : 0 < t := div_pos (sub_pos.mpr h) hs
  let a : ℝ≥0 := ⟨t,ht.le⟩
  let F := D.conformalPerturbation g hg hn a a.property
  obtain ⟨hcomp,hdecay,hint⟩ := h1 a
  obtain ⟨hstrict,-⟩ := h2 a ht
  obtain ⟨B⟩ := hf F hdecay
  have htim := B.timelike hcomp hdecay hk hint (fun x => sub_pos.mpr (hstrict x)) (q' a) hr
  obtain ⟨hE,hP⟩ := h4 a
  rw [hE,hP,q₀.energy_unique Q,q₀.momentum_unique Q] at htim
  have hts : (a:ℝ) * s = ‖Q.momentum‖ - Q.energy := div_mul_cancel₀ _ hs.ne'
  linarith only [htim,hts]

end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
