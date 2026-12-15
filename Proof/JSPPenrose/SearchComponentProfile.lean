import JSPPenrose.SearchComponentLapse
import JSPPenrose.SearchProfileData

/-! The product profiles on the full frontier can use exactly the shifted energy margin. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open TopologicalSpace EmbeddedSurface
variable {X : Y.UnitNormalField data} {U : Opens S} {z : U}
set_option maxHeartbeats 400000

open ComponentLapse
variable [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S] [Nonempty S]

open EmbeddedSurface.UnitNormalField
variable {D η : ℝ}

omit [T2Space M] [SigmaCompactSpace M] [T2Space S] in
theorem InterpolatingLapse.profile_at_margin (h : InterpolatingLapse X σ μ)
    (hm : 0 < μ) (hD : 0 < D) (hη : 0 < η) :
    ∃ P : FaceProfile X σ D η, P.gap = μ := by
  obtain ⟨f,g,hf,hg,hfp,hgp,hl⟩ := h
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  have hB : 0 < min D (D / f z) := lt_min hD (div_pos hD (hfp z))
  obtain ⟨a,s,b,l,r,ha,hs,hsB,hb,hl',hll,hr,hbl,hend,huniform⟩ :=
    exists_concrete_collar_parameter_margin_below Y data _ f g _
      (X.signedStabilityDrift_smooth σ) hf hg (X.seamInitialCoefficient_smooth σ)
      hfp hgp _ hB μ η hm hη hl
  have hfit (y : S) : collarLapse f g s (y,0) < D := by
    rw [collarLapse_initial f g s hfp y]
    exact (mul_le_mul_of_nonneg_left (hz (mem_univ y)) hs.le).trans_lt
      ((lt_div_iff₀ (hfp z)).mp (hsB.trans_le (min_le_right _ _)))
  exact ⟨⟨f,g,hf,hg,hfp,hgp,μ,a,s,b,l,r,hm,ha,hs,hsB.trans_le (min_le_left _ _),
    hfit,hb,hl',hll,hr,hbl,hend,huniform⟩,rfl⟩

theorem SearchFace.profile_at_margin (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (hD : 0 < D) (hη : 0 < η) :
    ∃ P : FaceProfile (unshift N) σ D η, P.gap = μ :=
  (h.interpolating_lapse hs).profile_at_margin hs.margin hD hη

end JSPPenrose.FixedProfileJet.ExhaustionData
