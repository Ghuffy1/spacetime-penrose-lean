import JSPPenrose.CollarOffsetParameters
import JSPPenrose.ProfileTraceIdentity

/-! For a fixed search front the incoming constant can vary while the collar parameters and the bound on its normal correction stay fixed. -/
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

open CoupledWarp ProfileHomotopy SmoothCoordinateChart
open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
open CompactFlatHessian IntrinsicFixedProfileSecondMap
open EmbeddedSurface RestCorrection
variable {X : Y.UnitNormalField data} {D η ζ α : ℝ}
  {e₀ : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ} {y : SpatialPoint}
set_option maxHeartbeats 500000

variable [CompactSpace S]
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth
open EmbeddedSurface.UnitNormalField ProductCollar
variable (P : FaceProfile X σ D η)
set_option synthInstance.maxHeartbeats 180000

def normalExtra (f g : S → ℝ) (T b l r s : ℝ) (w : S × Icc (0:ℝ) 1) :=
  collarCorrection T b l r (w.1,w.2.val) / collarLapse f g s (w.1,w.2.val)

omit [CompactSpace S] in
theorem normalExtra_continuous {f g : S → ℝ} {T b l r s : ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g)
    (hfp : ∀ y, 0 < f y) (hgp : ∀ y, 0 < g y)
    (hT : 0 < T) (hr : 0 < r) (hs : 0 < s) :
    Continuous (normalExtra f g T b l r s) := by
  have hi : Continuous (fun w : S × Icc (0:ℝ) 1 => (w.1,w.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact (((collarCorrection_joint_smooth T b l r hT.le hr (S:=S)).continuous.comp hi).div
    ((collarLapse_joint_smooth f g s hf hg hfp hgp).continuous.comp hi)
    (fun w => (collarLapse_positive f g s hs _).ne'))

variable [Nonempty S]

theorem InterpolatingLapse.offset_profile (h : InterpolatingLapse X σ μ)
    (hm : 0 < μ) (hD : 0 < D) (hη : 0 < η) (k : ℝ) :
    ∃ T M₁ : ℝ, 0 < T ∧ 0 < M₁ ∧ ∀ u ∈ Icc (0:ℝ) 1,
      ∃ P : FaceProfile (translatedNormal X σ (k+2*u)) σ D η, P.gap = μ ∧ P.terminal = T ∧
        ∀ w, normalExtra P.first P.second P.terminal P.height P.length P.regularizer P.scale w ≤ M₁ := by
  obtain ⟨f,g,hf,hg,hfp,hgp,hl⟩ := h
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  have hB : 0 < min D (D / f z) := lt_min hD (div_pos hD (hfp z))
  let a := offset (X.seamInitialCoefficient σ) (k/2)
  obtain ⟨T,s,b,l,r,hT,hs,hsB,hb,hl',hll,hr,hbl,hu⟩ :=
    offset_parameters Y data _ f g a (X.signedStabilityDrift_smooth σ) hf hg
      (offset_smooth (X.seamInitialCoefficient_smooth σ) _) hfp hgp _ hB μ η hm hη hl
  have hfit (y : S) : collarLapse f g s (y,0) < D := by
    rw [collarLapse_initial f g s hfp y]
    exact (mul_le_mul_of_nonneg_left (hz (mem_univ y)) hs.le).trans_lt
      ((lt_div_iff₀ (hfp z)).mp (hsB.trans_le (min_le_right _ _)))
  obtain ⟨M₀,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (normalExtra_continuous (b:=b) (l:=l) hf hg hfp hgp hT hr hs).continuousOn
  refine ⟨T,|M₀|+1,hT,by positivity,?_⟩
  intro u hu'
  have he : offset a u = (translatedNormal X σ (k+2*u)).seamInitialCoefficient σ := by
    rw [translatedNormal.initial]
    funext y
    dsimp only [a,offset]
    ring
  obtain ⟨hend,huniform⟩ := hu u hu'
  rw [he] at hend huniform
  rw [← translatedNormal.drift X σ (k+2*u)] at huniform
  refine ⟨⟨f,g,hf,hg,hfp,hgp,μ,T,s,b,l,r,hm,hT,hs,hsB.trans_le (min_le_left _ _),
    hfit,hb,hl',hll,hr,hbl,hend,huniform⟩,rfl,rfl,?_⟩
  intro w
  have hm₀ := hM w (mem_univ w)
  rw [Real.norm_eq_abs] at hm₀
  exact (le_abs_self _).trans (hm₀.trans ((le_abs_self M₀).trans (le_add_of_nonneg_right zero_le_one)))

end JSPPenrose.FixedProfileJet.ExhaustionData
