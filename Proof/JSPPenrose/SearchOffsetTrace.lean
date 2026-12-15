import JSPPenrose.SearchCompactTrace
import JSPPenrose.ProfileSignedTrace

/-! The absolute trace bound depends on the selected front. The signed upper bound and both seam bounds use only the original compact region. -/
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

omit [CompactSpace S] in
theorem CompactTraceCap.translated_initial {L : ℝ} (h : CompactTraceCap data H L)
    (σ : HorizonSign) (X : Y.UnitNormalField data) (z : S) (hz : Y.map z ∈ H)
    (hr : |r| ≤ 1) :
    |(translatedNormal X σ r).seamInitialCoefficient σ z| ≤ L+1 := by
  rw [translatedNormal.initial]
  apply (abs_add_le _ _).trans
  apply add_le_add (h.seam σ X z hz)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem InterpolatingLapse.profile_traces [Nonempty S] {L : ℝ} (h : InterpolatingLapse X σ μ)
    (hm : 0 < μ) (hD : 0 < D) (hη : 0 < η) (hL : CompactTraceCap data H L)
    (hf : Set.range Y.map ⊆ H) (hk : -1 ≤ k) :
    ∃ C > (0 : ℝ), ∀ r ∈ Icc k 0,
      ∃ P : FaceProfile (translatedNormal X σ r) σ D η, P.gap = μ ∧
        (∀ p, |traceValue P.actual p| < C) ∧
        (∀ p, σ.factor * traceValue P.actual p ≤ 3*(L+1)) ∧
        (∀ p : S × Icc (0:ℝ) 1, p.2.val = 0 → |traceValue P.actual p| ≤ 3*(L+1)) := by
  obtain ⟨T,Q,hT,hQ,hh⟩ := h.offset_profile hm hD hη k
  have h₁ := hL.one
  refine ⟨3*T+Q+3*(L+1)+1,by linarith,?_⟩
  intro r hr
  have hj := hh ((r-k)/2) ⟨by linarith only [hr.1],by linarith only [hr.2,hk]⟩
  rw [show k+2*((r-k)/2) = r by ring] at hj
  obtain ⟨P,hg,he,hb⟩ := hj
  have hi (z : S) := hL.translated_initial σ X z (hf ⟨z,rfl⟩)
    (show |r| ≤ 1 from abs_le.mpr ⟨hk.trans hr.1,hr.2.trans zero_le_one⟩)
  have hd (p : S × Icc (0:ℝ) 1) := P.trace_range p (by linarith : 0 ≤ L+1)
    (abs_le.mp (hi p.1)).1
  have ha (p : S × Icc (0:ℝ) 1) :
      |σ.factor * traceValue P.actual p| = |traceValue P.actual p| := by
    rw [abs_mul,show |σ.factor| = 1 by cases σ <;> norm_num [HorizonSign.factor],one_mul]
  refine ⟨P,hg,?_,fun p => (hd p).2,?_⟩
  · intro p
    rw [← ha,abs_lt]
    constructor <;> linarith only [hb p,he,(hd p).1,(hd p).2,h₁,hQ,hT]
  intro p hp
  rw [← ha,P.trace_initial p hp,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  exact mul_le_mul_of_nonneg_left (hi _) (by norm_num)

end JSPPenrose.FixedProfileJet.ExhaustionData
