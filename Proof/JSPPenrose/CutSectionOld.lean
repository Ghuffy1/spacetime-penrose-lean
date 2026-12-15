import JSPPenrose.CutSectionArea
import JSPPenrose.AMOuterObstacleOpen
import JSPPenrose.NeumannComparison

/-! The original boundary normal and expansion on the components retained in a selected exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

attribute [local instance 3000] outsideMeasurable outsideBorel
variable {S E : Set X}

open SmoothInitialData Joint
variable {g η f : X → ℝ}
local notation "ι" => (Subtype.val : P.Outside → X)
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {W : CompactExhaustion X} [ConnectedSpace X]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {t : joint d e W}

variable {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign}
    {p : BoundaryPoint X} {z : BoundaryPoint P.Outside}
open Moments

omit [ConnectedSpace X] in
lemma wall_side (hp : P.f p.val = 0) :
    ∀ᶠ x in 𝓝 p.val, 0 ≤ P.f x ∧ (0 < P.f x ↔ (𝓡∂ 3).IsInteriorPoint x) :=
  P.side.side ⟨p.val,hp.ge⟩
    (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint p.val).mp p.property)

omit [ConnectedSpace X] in
lemma old_germ (hp : P.f p.val = 0) :
    ∀ᶠ y : BoundaryPoint X in 𝓝 p, P.f y.val = 0 := by
  filter_upwards [(continuous_subtype_val.tendsto p).eventually (P.wall_side hp)] with y hy
  exact le_antisymm (P.nonpos y.property) hy.1

omit [ConnectedSpace X] in
lemma old_normal (d : SmoothInitialData X) (hp : P.f p.val = 0) :
    d.unitGradient P.f p.val = d.boundaryUnitNormal.value p := by
  have hm : IsLocalMin P.f p.val := by
    filter_upwards [P.wall_side hp] with x hx
    exact hp.trans_le hx.1
  have hn := d.inwardDerivative_nonneg_at_local_minimum P.f p
    (P.smooth.mdifferentiableAt (by simp)) hm
  apply d.boundarySurface.embedded.unitNormal_eq_of_nonneg_pairing d p
    (d.unitGradient_isUnitNormalAt _ p (P.smooth _) (P.reg _ hp)
      ((P.old_germ hp).mono fun _ h => h.trans hp.symm))
    (d.boundaryUnitNormal.isUnitNormal p)
  rw [d.unitGradient_pairing]
  exact mul_nonneg (inv_nonneg.mpr (d.gradient_norm_pos (P.reg _ hp)).le) hn

omit [ConnectedSpace X] in
lemma old_expansion (d : SmoothInitialData X) (hp : P.f p.val = 0) (s : HorizonSign) :
    d.boundaryUnitNormal.nullExpansion s p =
      d.levelMeanCurvature P.f p.val + s.factor * d.levelTensorTrace P.f p.val :=
  d.boundaryUnitNormal.nullExpansion_eq_levelExpansion P.f p (P.smooth _) (P.reg _ hp)
    ((P.old_germ hp).mono fun _ h => P.old_normal d h) s

omit [ConnectedSpace X] in
lemma expansion (d : SmoothInitialData X) (s : HorizonSign) (z : BoundaryPoint P.Outside) :
    (P.data d).boundaryUnitNormal.nullExpansion s z =
      d.levelMeanCurvature P.f z.val.val + s.factor * d.levelTensorTrace P.f z.val.val := by
  unfold EmbeddedSurface.UnitNormalField.nullExpansion
  rw [P.mean,P.boundary_trace]
  rfl

theorem old_mean (hm : z.val.val ∈ phase d (region hb t)ᶜ)
    (hz : (𝓡∂ 3).IsBoundaryPoint z.val.val) :
    0 ≤ (P.data d).boundaryUnitNormal.meanCurvature z := by
  let p : BoundaryPoint X := ⟨z.val.val,hz⟩
  have hp : P.f p.val = 0 := (P.boundary _).mp z.property
  have hold : d.boundaryUnitNormal.meanCurvature p = d.levelMeanCurvature P.f p.val :=
    d.boundaryUnitNormal.meanCurvature_eq_levelSet p (P.smooth _) (P.reg _ hp)
      ((P.old_germ hp).mono fun _ h => P.old_normal d h)
  obtain ⟨g,hg⟩ := boundary_height d
  have hh : d.boundaryUnitNormal.meanCurvature p = d.levelMeanCurvature g p.val :=
    d.boundaryUnitNormal.meanCurvature_eq_levelSet p (hg.smooth _) (hg.regular p)
      (Eventually.of_forall hg.normal)
  rw [P.mean]
  exact (obstacle_mean e (Joint.minimum hb t) p hm hg).trans_eq (hh.symm.trans hold)

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
