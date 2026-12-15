import JSPPenrose.BrayHalfRollSeam
import JSPPenrose.BrayHalfSpectralReduction
import JSPPenrose.PreparedRestLimit

/-! The Riemannian Penrose estimate for the chosen end of a reflective
double. No connectedness of the compact minimal seam is required. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Function
open scoped Topology ContDiff Manifold
open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.ExhaustionData.BrayFold
open Diffuse Diffuse.Capacity

universe u

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω H : Set M} {c b : SmoothCoordinateChart M} {q E B : ℝ}

theorem spectral [SigmaCompactSpace M] (h : PositiveExterior D Ω H c q E)
    (hb : ∀ w, Datum Ω w → Disjoint (tsupport w) (obstacle D) → B ≤ scalarEnergy D w) :
    B ≤ 4*Real.pi*E := by
  by_contra! hlt
  obtain ⟨ε,hε⟩ := Shell.gap_exists hlt
  obtain ⟨g,φ,a,hg⟩ := Tilt.strict_exists h hb (half_pos hε.pos)
  obtain ⟨R,D₂,A,ht,hd,hc,hn,hz⟩ :=
    Smoothing.smooth_seam h.interior h.positive hε.pos hg
  exact hc.contradiction (exterior_field h) h.interior ht h.positive
    h.integrable hg.lower hε A hd hn hz

theorem minimal_half {S : ClosedSurface M} (h : MinimalHalf D Ω S c b E) :
    penroseAreaRadius (halfArea D Ω) ≤ E := by
  obtain ⟨_,_,_,_,_,hg⟩ := choose_geometry h
  let : SigmaCompactSpace M := Diffuse.sigma hg
  exact bound_of_spectral h (fun _ _ _ _ _ => spectral)

theorem half_inequality : HalfInequality.{u} := by
  intro Y _ _ _ _ _ D Ω S c b E h
  exact minimal_half h

end JSPPenrose.BrayHalf
