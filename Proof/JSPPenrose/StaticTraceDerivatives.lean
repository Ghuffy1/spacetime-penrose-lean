import JSPPenrose.StaticJet

/-! Two derivative contributions to the ambient Ricci tensor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart


variable (J : StaticJet)

theorem dot_direction (u : E) (i : I) : ⟪u,spatialDirection i⟫ = u i := by
  simp [dot_components,spatialDirection]

theorem direction_dot (i : I) (u : E) : ⟪spatialDirection i,u⟫ = u i :=
  (real_inner_comm u _).trans (dot_direction u i)

theorem direction_self (i : I) : spatialDirection i i = 1 := by simp [spatialDirection]

theorem worldTrace_sub (A B : V → V) :
    worldTrace (fun u => A u - B u) = worldTrace A - worldTrace B := by
  simp only [worldTrace,Prod.fst_sub,Prod.snd_sub,PiLp.sub_apply,Finset.sum_sub_distrib]
  ring

set_option maxHeartbeats 1000000 in
theorem StaticJet.first_trace (w z : V) :
    worldTrace (fun v => J.D v w z) =
      (3*J.a₀ + ‖J.y‖^2*J.a₁)*w.1*z.1 +
      (-2*J.b₀ - ‖J.y‖^2*J.b₁)*⟪w.2,z.2⟫ +
      J.b₁ * ⟪J.y,w.2⟫ * ⟪J.y,z.2⟫ := by
  simp [worldTrace,StaticJet.D,timeDir,spaceDir,spin,radialLin,
    inner_add_left,real_inner_smul_left,
    dot_direction,direction_dot,direction_self]
  simp only [norm_components,dot_components,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 1000000 in
theorem StaticJet.second_trace (w z : V) :
    worldTrace (fun v => J.D w v z) =
      (J.a₀+2*J.b₀)*⟪w.2,z.2⟫ + (J.a₁+2*J.b₁)*⟪J.y,w.2⟫ * ⟪J.y,z.2⟫ := by
  simp [worldTrace,StaticJet.D,timeDir,spaceDir,spin,radialLin,
    inner_add_left,real_inner_smul_left,
    direction_dot,direction_self]
  simp only [dot_components,Fin.sum_univ_three]
  ring

end JSPPenrose.RestCorrection
