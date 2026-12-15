import JSPPenrose.OpenSurfaceComponents
import JSPPenrose.OpenSurfaceOperator
import JSPPenrose.SearchPotentialMargin

/-! A positive interpolation margin on all components of a smooth search face. -/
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

/-- Only a common positive lower bound is needed. Principal eigenvalues may differ. -/
def InterpolatingLapse (X : Y.UnitNormalField data) (σ : HorizonSign) (m : ℝ) : Prop :=
  ∃ f g : S → ℝ,
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g ∧
    (∀ z, 0 < f z) ∧ (∀ z, 0 < g z) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
      m * logLapseInterpolation f g t z ≤
        Y.surfaceDriftOperator data (Y.gaussCurvature data)
          (t • X.signedStabilityDrift σ) (logLapseInterpolation f g t) z

omit [Nonempty S] in
theorem SearchFace.component_lapse (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (i : ConnectedComponents S) :
    InterpolatingLapse ((unshift N).openRestriction (part i)) σ μ :=
  (h.restrict (part i)).lapse_at_margin hs

omit [Nonempty S] in
theorem SearchFace.interpolating_lapse (h : SearchFace N H) (hs : SignedSearch data B σ k μ H) :
    InterpolatingLapse (unshift N) σ μ := by
  have hcomp := h.component_lapse hs
  unfold InterpolatingLapse at hcomp
  choose f g hf hg hfp hgp hl using hcomp
  have hf' := paste_smooth f hf
  have hg' := paste_smooth g hg
  have hfp' : ∀ y, 0 < paste f y := fun y => hfp _ ⟨y,rfl⟩
  have hgp' : ∀ y, 0 < paste g y := fun y => hgp _ ⟨y,rfl⟩
  refine ⟨paste f,paste g,hf',hg',hfp',hgp',?_⟩
  intro t ht y
  let i := ConnectedComponents.mk y
  let z : part i := ⟨y,rfl⟩
  let L := logLapseInterpolation (paste f) (paste g) t
  have he : (fun w : part i => L w.val) = logLapseInterpolation (f i) (g i) t := by
    funext w
    simp only [L,logLapseInterpolation,paste_eq]
  have heq := open_surface_operator (unshift N) σ (part i) L
    (logLapseInterpolation_contMDiff hf' hg' hfp' hgp' t) t z
    (hs.interior_point (h.frontier z.val))
  rw [he] at heq
  have hle := (hl i t ht z).trans_eq heq
  have hz : L y = logLapseInterpolation (f i) (g i) t z := congrFun he z
  exact (congrArg (fun b => μ * b) hz).le.trans hle

end JSPPenrose.FixedProfileJet.ExhaustionData
