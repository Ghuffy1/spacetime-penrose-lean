import JSPPenrose.AMOuterDoubleRigidity

/-! The horizon in the equality case is connected and realizes the enclosing infimum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
namespace Robinson.Cuts
open AMOuter.Minimum WallExterior Moments RestCorrection SmoothInitialData
open scoped Classical

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel

/-- At equality the selected connected section is the whole of the original boundary.
There is no residual region between the two, and their areas agree. -/
theorem equality_cut (hq : ‖q.momentum‖ < q.energy) (hd : e.HasRequiredDecay d)
    (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) (hm : d.HasMarginalBoundary)
    (hout : ¬ DoubleEnclosure d e)
    (he : q.mass = penroseAreaRadius d.minimumSmoothEnclosingArea) :
    ConnectedSpace (BoundaryPoint X) ∧
    d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = d.minimumSmoothEnclosingArea := by
  let : NoncompactSpace X := e.noncompactSpace_of_decay d hd
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨σ,hσ⟩ := d.hasMarginalBoundary_iff_exists_signs.mp hm
  have hθ : MarginalBoundary d σ := hσ
  have hp := d.minimumSmoothEnclosingArea_pos e hd hb
  have ha : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2 := by
    rw [he,penroseAreaRadius,Real.sq_sqrt (by positivity)]
    exact (mul_div_cancel₀ _ (by positivity : 16 * Real.pi ≠ 0)).symm
  let hr := BrayHalf.half_inequality.{u}
  obtain ⟨t,ht⟩ := select_cut (CompactExhaustion.choice X) hq hd hc hi hdec hb hθ ha hr
  obtain ⟨P,h,hc'⟩ := fitted hd hb hθ ht
  have hconn := P.boundary_connected h ht hq hd hc hi hdec hθ ha hr
  let : PreconnectedSpace (BoundaryPoint P.Outside) :=
    isPreconnected_iff_preconnectedSpace.mp hconn
  have hw : P.old = univ := by
    refine (isClopen_iff.mp P.clopen).resolve_left ?_
    intro h₀
    apply hout
    apply P.interior_double h ht hd hconn
    intro x hx
    rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x]
    intro h'
    let z : BoundaryPoint P.Outside := ⟨⟨x,hx.ge⟩,(P.boundary _).mpr hx⟩
    exact (show z ∈ (∅ : Set (BoundaryPoint P.Outside)) from h₀.subset h').elim
  have hold (x : X) (hx : P.f x = 0) : (𝓡∂ 3).IsBoundaryPoint x :=
    show (⟨⟨x,hx.ge⟩,(P.boundary _).mpr hx⟩ : BoundaryPoint P.Outside) ∈ P.old from
      hw.symm.subset (mem_univ _)
  have hall : {x | 0 ≤ P.f x} = univ := by
    obtain ⟨z,_⟩ := P.level_nonempty hb
    refine IsClopen.eq_univ ⟨P.closed,isOpen_iff_mem_nhds.mpr ?_⟩ ⟨z.val,z.property⟩
    intro x hx
    rcases (show 0 ≤ P.f x from hx).eq_or_lt with h0|h0
    · exact (P.wall_side (p:=⟨x,hold x h0.symm⟩) h0.symm).mono fun _ hy => hy.1
    exact (P.smooth.continuous.continuousAt.eventually_const_lt h0).mono fun _ hy => hy.le
  have hpos (x : X) : 0 ≤ P.f x := hall.symm.subset (mem_univ _)
  constructor
  · apply isConnected_iff_connectedSpace.mp
    refine ⟨hb,?_⟩
    have hs : (𝓡∂ 3).boundary X =
        (Subtype.val : P.Outside → X) '' (𝓡∂ 3).boundary P.Outside := by
      ext x
      constructor
      · exact fun hx => ⟨⟨x,hpos x⟩,(P.boundary _).mpr (le_antisymm (P.nonpos hx) (hpos x)),rfl⟩
      rintro ⟨z,hz,rfl⟩
      exact hold _ ((P.boundary z).mp hz)
    change IsPreconnected ((𝓡∂ 3).boundary X)
    rw [hs]
    exact hconn.image _ continuous_subtype_val.continuousOn
  · have hv : d.volume (Joint.region hb t) = 0 := by
      rw [measure_congr h.volume]
      exact measure_mono_null (fun y hy => hold y (le_antisymm hy (hpos y))) (d.volume_boundary e)
    exact (Joint.of_null hv).minimal.symm

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
