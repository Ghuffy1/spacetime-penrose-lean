import JSPPenrose.NullBallEnergy
import JSPPenrose.NullExcision

/-! Strict dominant energy forces strict timelikeness, via compact conformal excision at a point and the trapped boundary inequality. -/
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

open BrayHalf.Diffuse BrayHalf.Diffuse.Capacity

namespace BallProfile
variable (B : BallProfile d)

omit [ConnectedSpace X] [T2Space X] in
lemma shifted (d : SmoothInitialData X) (hg : C∞ g)
    (he : f = fun y => g y - a) (x : X) :
    d.gradient f x = d.gradient g x := by
  have he' : f = (fun y => -a + 1*g y) := by rw [he]; ext; ring
  rw [he',d.gradient_affine (hg.mdifferentiableAt (by simp)),one_smul]

lemma read_change (P : Section X) (ha : 0 < a) (he : P.f = fun y => B.g y - a)
    (hx : P.f x = 0) :
    ∂₃ (B.bump a) x (d.unitGradient P.f x) =
      deriv (weight a) a * spd d B.g x := by
  have hx' : B.g x = a := sub_eq_zero.mp (by simpa only [he] using hx)
  have hg := shifted d B.regular he x
  have hu := d.unitGradient_derivative (P.reg _ hx)
  rw [← d.gradient_pairing,hg] at hu
  rw [bump,← d.gradient_pairing,d.gradient_smooth_scalar_comp (weight_smooth ha) B.regular,
    map_smul,_root_.smul_apply,smul_eq_mul,hu,hx']

include B in
theorem timelike (hc : d.IsComplete) (hd : e.HasRequiredDecay d)
    (hk : e.compactSet.Nonempty) (hi : d.HasIntegrableConstraints)
    (hs : ∀ x, 0 < slack d x)
    (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (hr : HalfInequality.{u}) : ‖q.momentum‖ < q.energy := by
  obtain ⟨s,hp,hc'⟩ := B.allowed hs
  obtain ⟨a,ha,hcost,hb,hsec,ht⟩ :=
    (Eventually.and (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin)
      (hc'.and (B.source.and (B.sections.and (expansion_bound hp))))).exists
  obtain ⟨P,hP,hconn,hwall,hθ⟩ := hsec
  apply excision P (B.smooth ha) (B.nonneg ha) hp.le (B.compact a) hc hd hk hi hwall _ _ q hr
  · intro y hy
    rw [hP] at hy
    exact change_DEC _ _ _ (hs y) (hcost y (sub_nonneg.mp hy))
  intro y hy
  have he : B.g y = a := sub_eq_zero.mp (by simpa only [hP] using hy)
  have hv : 0 < spd d B.g y := by
    unfold spd
    rw [← shifted d B.regular hP y]
    exact d.gradient_norm_pos (P.reg _ hy)
  rw [B.read_change P ha hP hy,bump,Function.comp_apply,he]
  exact ht _ _ hv (hb y he).2.1 (hθ y he)

end BallProfile
end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
