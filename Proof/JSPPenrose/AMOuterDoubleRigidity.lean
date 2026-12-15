import JSPPenrose.AMOuterDoubleEnclosure
import JSPPenrose.HorizonVerified

/-! A connected doubly marginal end enclosure is the sole additional alternative if outermostness is omitted. -/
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

theorem rigidity_of_no_double (W : CompactExhaustion X)
    (hq : ‖q.momentum‖ < q.energy) (hd : e.HasRequiredDecay d)
    (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) (hθ : MarginalBoundary d σ)
    (hout : ¬ DoubleEnclosure d e)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (hr : HalfInequality.{u}) :
    ∃ Φ, Patch.Realizes d q.mass Φ := by
  let : NoncompactSpace X := e.noncompactSpace_of_decay d hd
  obtain ⟨t,ht⟩ := select_cut W hq hd hc hi hdec hb hθ he hr
  obtain ⟨P,h,hc'⟩ := fitted hd hb hθ ht
  have hconn := P.boundary_connected h ht hq hd hc hi hdec hθ he hr
  have hold (x : X) (hx : P.f x = 0) : (𝓡∂ 3).IsBoundaryPoint x := by
    let : PreconnectedSpace (BoundaryPoint P.Outside) :=
      isPreconnected_iff_preconnectedSpace.mp hconn
    have ha (y : X) (hy : P.f y = 0) :
        ∃ z : BoundaryPoint P.Outside, z.val.val = y :=
      ⟨⟨⟨y,hy.ge⟩,(P.boundary _).mpr hy⟩,rfl⟩
    rcases isClopen_iff.mp P.clopen with h0|h0
    · exfalso
      apply hout
      apply P.interior_double h ht hd hconn
      intro y hy
      obtain ⟨z,rfl⟩ := ha y hy
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr fun h' =>
        (show z ∈ (∅ : Set (BoundaryPoint P.Outside)) from h0.subset h').elim
    obtain ⟨z,rfl⟩ := ha x hx
    exact show z ∈ P.old from h0.symm.subset trivial
  have hwhole (x : X) : 0 ≤ P.f x := by
    have ho : IsOpen {x | 0 ≤ P.f x} := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      rcases (show 0 ≤ P.f x from hx).eq_or_lt with h0|h0
      · exact (P.wall_side (p:=⟨x,hold x h0.symm⟩) h0.symm).mono fun _ hy => hy.1
      exact (P.smooth.continuous.continuousAt.eventually_const_lt h0).mono fun _ hy => hy.le
    obtain ⟨z,_⟩ := P.level_nonempty hb
    have h0 := IsClopen.eq_univ ⟨P.closed,ho⟩ ⟨z.val,z.property⟩
    exact h0.symm.subset (mem_univ x)
  have hv : d.volume (Joint.region hb t) = 0 := by
    rw [measure_congr h.volume]
    exact measure_mono_null (fun y hy => hold y (le_antisymm hy (hwhole y))) (d.volume_boundary e)
  have hA := (Joint.of_null hv).minimal
  have hH (p : BoundaryPoint X) : 0 ≤ d.boundaryUnitNormal.meanCurvature p := by
    obtain ⟨g,hg⟩ := boundary_height d
    have hm := (h.outside p.val).mp (hwhole p.val)
    rw [d.boundaryUnitNormal.meanCurvature_eq_levelSet p (hg.smooth _) (hg.regular p)
      (Eventually.of_forall hg.normal)]
    exact obstacle_mean e (Joint.minimum hb t) p hm hg
  exact wall_rigidity W hq hd hc hi hdec hb hθ hH (hA.symm.trans he) he (only_of_null ht hv) hr

end Robinson.Cuts

open Robinson RestCorrection SmoothInitialData

theorem spacetime_penrose_nonempty_or_double {X : Type u} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hm : d.HasMarginalBoundary) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ < q.energy ∧ penroseAreaRadius d.minimumSmoothEnclosingArea ≤ q.mass ∧
      (q.mass = penroseAreaRadius d.minimumSmoothEnclosingArea →
        (∃ Φ, Patch.Realizes d q.mass Φ) ∨ Cuts.DoubleEnclosure d e) := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have h : MarginalData d e := ⟨hc,hd,hi,hdec,hm⟩
  let hr := BrayHalf.half_inequality.{u}
  refine ⟨e.nonempty_admCharges d hd hi,fun q =>
    ⟨h.timelike_from_half hb q hr,(h.numerical_from_half q hr).1,?_⟩⟩
  intro he
  apply or_iff_not_imp_right.mpr
  intro hout
  obtain ⟨σ,hσ⟩ := d.hasMarginalBoundary_iff_exists_signs.mp hm
  have hp := d.minimumSmoothEnclosingArea_pos e hd hb
  have hA : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2 := by
    rw [he,penroseAreaRadius,Real.sq_sqrt (by positivity)]
    exact (mul_div_cancel₀ _ (by positivity : 16 * Real.pi ≠ 0)).symm
  exact Cuts.rigidity_of_no_double (CompactExhaustion.choice X)
    (h.timelike_from_half hb q hr) hd hc hi hdec hb (σ:=σ) hσ hout hA hr

end JSPPenrose.FixedProfileJet.ExhaustionData
