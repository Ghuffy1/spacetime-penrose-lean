module

public import JSPPenrose.SurfaceRestriction
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
Transporting an atlas through a homeomorphism makes that homeomorphism a
diffeomorphism. This provides the smooth structure on image surfaces.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceChartTransport

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace SurfacePoint Y] [IsManifold (𝓡 2) ∞ Y]

theorem equivalence_contMDiff (equivalence : X ≃ₜ Y) :
    letI := chartedSpace equivalence
    ContMDiff (𝓡 2) (𝓡 2) ∞ equivalence := by
  let := chartedSpace equivalence
  let := isManifold equivalence
  apply contMDiff_iff.mpr
  refine ⟨equivalence.continuous, fun point target => ?_⟩
  have hidentity := (contMDiff_iff.mp
    (contMDiff_id : ContMDiff (𝓡 2) (𝓡 2) ∞ (id : Y → Y))).2
    (equivalence point) target
  simpa +instances [extChartAt, chartAt, chartedSpace, Homeomorph.transOpenPartialHomeomorph,
    Function.comp_def, Set.preimage] using hidentity

theorem inverse_contMDiff (equivalence : X ≃ₜ Y) :
    letI := chartedSpace equivalence
    ContMDiff (𝓡 2) (𝓡 2) ∞ equivalence.symm := by
  let := chartedSpace equivalence
  let := isManifold equivalence
  apply contMDiff_iff.mpr
  refine ⟨equivalence.symm.continuous, fun point target => ?_⟩
  have hidentity := (contMDiff_iff.mp
    (contMDiff_id : ContMDiff (𝓡 2) (𝓡 2) ∞ (id : Y → Y))).2 point (equivalence target)
  simpa +instances [extChartAt, chartAt, chartedSpace, Homeomorph.transOpenPartialHomeomorph,
    Function.comp_def, Set.preimage] using hidentity

def diffeomorph (equivalence : X ≃ₜ Y) :
    letI := chartedSpace equivalence
    X ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y :=
  letI := chartedSpace equivalence
  { toEquiv := equivalence.toEquiv
    contMDiff_toFun := equivalence_contMDiff equivalence
    contMDiff_invFun := inverse_contMDiff equivalence }

end

end JSPPenrose.SurfaceChartTransport
