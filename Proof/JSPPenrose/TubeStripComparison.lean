import JSPPenrose.TubeReferenceVectors
import JSPPenrose.OriginalCollarUpperBound
import JSPPenrose.OriginalCollarHorizontalBound

/-! Uniform comparison to the product form on a narrow ordinary normal tube. -/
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

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
local notation "Q" => ProductCollar.model
variable {x : ℝ × S} {R κ : ℝ}
set_option maxHeartbeats 500000

def FaceTube.Compared (T : FaceTube X) (κ r : ℝ) : Prop :=
  ∀ x : ℝ × S, |x.1| ≤ r → ∀ v : ℝ × SurfacePoint,
    let G := v.1^2 + Y.inducedMetric data x.2 v.2 v.2
    G ≤ κ^2 * stripNorm data T.chart x v ^ 2 ∧
      stripNorm data T.chart x v ^ 2 ≤ κ^2 * G

theorem FaceTube.compare_strip (T : FaceTube X) (hκ : 1 < κ) :
    ∃ r > (0:ℝ), r < T.width ∧ T.Compared κ r := by
  let w := T.width/2
  have hw : 0 < w := half_pos T.positive
  have hwt : w < T.width := half_lt_self T.positive
  let : Fact (-w < w) := ⟨neg_lt_self hw⟩
  have hk : 1 < κ^2 := by nlinarith
  obtain ⟨u,hu,_,hu',huv⟩ :=
    exists_original_collar_metric_upper_bound X T.chart T.forward T.backward
      (T.contains (neg_lt_neg hwt) hwt) T.zero T.velocity (neg_lt_zero.mpr hw) hw _ hk
  obtain ⟨l,hl,_,hl',hlv⟩ :=
    exists_original_collar_metric_lower_bound X T.chart T.forward T.backward
      (T.contains (neg_lt_neg hwt) hwt) T.zero T.velocity (neg_lt_zero.mpr hw) hw _
      (inv_lt_one_of_one_lt₀ hk)
  refine ⟨min l u,lt_min hl hu,(min_le_left _ _).trans_lt (hl'.trans hwt),?_⟩
  intro x hx v
  have ha := abs_lt.mp (hx.trans_lt ((min_le_right _ _).trans_lt hu'))
  obtain ⟨p,hp,y,hy,hg⟩ := T.reference_vectors (neg_lt_neg hwt) hwt ha v
  have h₁ := hlv p (by rw [hp]; exact hx.trans (min_le_left _ _)) y
  have h₂ := huv p (by rw [hp]; exact hx.trans (min_le_right _ _)) y
  change _ * _ ≤ (T.original (neg_lt_neg hwt) hwt).metric.inner p y y at h₁
  change (T.original (neg_lt_neg hwt) hwt).metric.inner p y y ≤ _ at h₂
  rw [hy,hg] at h₁ h₂
  exact ⟨(inv_mul_le_iff₀ (zero_lt_one.trans hk)).mp h₁,h₂⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
