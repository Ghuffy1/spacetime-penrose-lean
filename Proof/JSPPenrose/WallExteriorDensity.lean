module

public import JSPPenrose.WallExteriorAtlas

/-!
The positive part of the defining function is dense in the retained
closed exterior. Continuity therefore extends scalar identities from
the positive part to its newly created boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Filter Function Manifold Set
open scoped Classical ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

include hsmooth hinterior hregular

theorem positivePart_dense : Dense {point : Retained function | 0 < function point.val} := by
  intro point
  let localChart := adaptedChart function hsmooth hinterior hregular point
  let exterior := exteriorChart function hsmooth hinterior hregular point
  let coordinate := exterior point
  have hsource : point ∈ exterior.source := localChart.mem_source
  have htarget : coordinate ∈ exterior.target := exterior.map_source hsource
  apply mem_closure_iff.mpr
  intro neighborhood hopen hpoint
  let image := exterior '' (exterior.source ∩ neighborhood)
  have himageOpen : IsOpen image := exterior.isOpen_image_source_inter hopen
  have hcoordinate : coordinate ∈ image := ⟨point, ⟨hsource, hpoint⟩, rfl⟩
  obtain ⟨ambientOpen, hambientOpen, hambientImage⟩ := isOpen_induced_iff.mp himageOpen
  have hcoordinateAmbient : coordinate.val ∈ ambientOpen := by
    change coordinate ∈ Subtype.val ⁻¹' ambientOpen
    rw [hambientImage]
    exact hcoordinate
  have hclosure : coordinate.val ∈ closure {coordinate : SpatialPoint | 0 < coordinate 0} := by
    rw [closure_open_halfSpace]
    exact coordinate.property
  obtain ⟨other, hotherOpen, hotherPositive⟩ := mem_closure_iff.mp hclosure
    ambientOpen hambientOpen hcoordinateAmbient
  let halfspace : EuclideanHalfSpace 3 := ⟨other, hotherPositive.le⟩
  have hhalfspace : halfspace ∈ image := by
    rw [← hambientImage]
    exact hotherOpen
  obtain ⟨retained, ⟨hretainedSource, hretainedNeighborhood⟩, hequality⟩ := hhalfspace
  refine ⟨retained, hretainedNeighborhood, ?_⟩
  apply (localChart.positive_iff retained.val hretainedSource).mp
  have hvalue := congrArg (fun coordinate : EuclideanHalfSpace 3 => coordinate.val 0) hequality
  rw [exteriorChart_val function hsmooth hinterior hregular point retained hretainedSource] at hvalue
  exact hvalue.symm ▸ hotherPositive

theorem scalar_eq_of_positivePart {F : Type*} [TopologicalSpace F] [T2Space F]
    {first second : Retained function → F}
    (hfirst : Continuous first) (hsecond : Continuous second)
    (hequality : ∀ point : Retained function, 0 < function point.val → first point = second point) :
    first = second :=
  hfirst.ext_on (positivePart_dense function hsmooth hinterior hregular) hsecond hequality

end

end JSPPenrose.WallExterior
