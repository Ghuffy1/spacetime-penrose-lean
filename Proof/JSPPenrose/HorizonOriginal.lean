import JSPPenrose.HorizonNullArea
import JSPPenrose.HorizonSection
import JSPPenrose.AMOuterSelectedNoInterior
import JSPPenrose.CutSelectedExterior

/-! The outermost condition forces the selected boundary to coincide with the original one. Hence equality gives Schwarzschild data on the original manifold, subject to the reflected Riemannian comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

open Moments RestCorrection SmoothInitialData
variable [ConnectedSpace X]
    {W : CompactExhaustion X} {t : joint d e W}
    {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}


open Separation Separation.Area

theorem only_of_null {hb : ((𝓡∂ 3).boundary X).Nonempty} (ht : Selected hb t)
    (hv : d.volume (Joint.region hb t) = 0) : OnlyWall d e W hb := by
  intro s hs
  have ha : ∀ᵐ x ∂d.volume, x ∉ Joint.region hb t := by
    rw [ae_iff]
    simpa using hv
  have hle : ∀ᵐ x ∂d.volume, flag (Joint.region hb t) x ≤ flag (Joint.region hb s) x := by
    filter_upwards [ha] with x hx
    rw [flag,indicator_of_notMem hx]
    exact (flag_unit _ x).1
  have hts : JointIndex hb t = JointIndex hb s := by
    by_contra hn
    exact (not_lt_of_ge (ht.maximal s hs))
      (Index.score_strict (s:=JointIndex hb t) (t:=JointIndex hb s) hle hn)
  have he : Joint.region hb t = Joint.region hb s := congrArg Index.set hts
  rwa [← he]

theorem original_rigidity (W : CompactExhaustion X)
    (hq : ‖q.momentum‖ < q.energy) (hd : e.HasRequiredDecay d)
    (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) (hθ : MarginalBoundary d σ)
    (hout : ¬ HasWeaklyTrappedEndEnclosure d ((𝓡∂ 3).boundary X) e)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (hr : HalfInequality.{u}) :
    ∃ Φ, Patch.Realizes d q.mass Φ := by
  let : NoncompactSpace X := e.noncompactSpace_of_decay d hd
  obtain ⟨t,ht⟩ := select_cut W hq hd hc hi hdec hb hθ he hr
  obtain ⟨P,h,hc'⟩ := fitted hd hb hθ ht
  have hconn := P.boundary_connected h ht hq hd hc hi hdec hθ he hr
  have hv := P.selected_no_interior h ht hd hconn hout
  have hA := (Joint.of_null hv).minimal
  have hH (p : BoundaryPoint X) : 0 ≤ d.boundaryUnitNormal.meanCurvature p := by
    obtain ⟨g,hg⟩ := boundary_height d
    have hm := (h.outside p.val).mp (P.whole_outside h ht hd hconn hout p.val)
    rw [d.boundaryUnitNormal.meanCurvature_eq_levelSet p (hg.smooth _) (hg.regular p)
      (Eventually.of_forall hg.normal)]
    exact obstacle_mean e (Joint.minimum hb t) p hm hg
  exact wall_rigidity W hq hd hc hi hdec hb hθ hH (hA.symm.trans he) he (only_of_null ht hv) hr

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
