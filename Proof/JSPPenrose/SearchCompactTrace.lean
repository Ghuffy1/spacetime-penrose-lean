import JSPPenrose.SearchTranslatedNormal
import JSPPenrose.SheetBudgetTransport
import JSPPenrose.JangTensorGlobalBound

/-! A uniform normal and trace bound on the compact search core, independent of the number and shape of the surfaces. -/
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

structure CompactTraceCap (data : SmoothInitialData M) (H : Set M) (L : ℝ) : Prop where
  one : 1 ≤ L
  trace : ∀ p ∈ H, |traceValue data p| ≤ L
  normal : ∀ p ∈ H, ∀ v : SpatialTangent p, data.metric.inner p v v = 1 →
    |data.secondFundamentalForm p v v| ≤ L

theorem compact_trace_cap (data : SmoothInitialData M) (hc : IsCompact H) :
    ∃ L : ℝ, CompactTraceCap data H L := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (trace_continuous data).continuousOn
  obtain ⟨C,_,hC⟩ := data.exists_compact_tensor_pair_bound H hc
  refine ⟨max 1 (max A C),le_max_left _ _,?_,?_⟩
  · intro p hp
    rw [← Real.norm_eq_abs]
    exact (hA p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro p hp v hv
  have hu : data.tangentNorm p v = 1 := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    change inner ℝ v v = 1 at hv
    rw [real_inner_self_eq_norm_sq] at hv
    rw [data.tangentNorm_eq_bundle_norm]
    nlinarith [norm_nonneg v]
  have he := hC p hp v v
  rw [hu,mul_one,mul_one] at he
  exact he.trans ((le_max_right _ _).trans (le_max_right _ _))

variable {L : ℝ}

theorem CompactTraceCap.seam (h : CompactTraceCap data H L)
    (σ : HorizonSign) (X : Y.UnitNormalField data) (z : S) (hz : Y.map z ∈ H) :
    |X.seamInitialCoefficient σ z| ≤ L := by
  have hn := h.normal _ hz _ (X.isUnitNormal z).1
  have ht := h.trace _ hz
  have hf : |σ.factor| = 1 := by cases σ <;> norm_num [HorizonSign.factor]
  rw [UnitNormalField.seamInitialCoefficient,Y.tangentialTrace_eq]
  change |-(σ.factor * (traceValue data (Y.map z) -
    data.secondFundamentalForm (Y.map z) (X.value z) (X.value z)))/2| ≤ L
  rw [abs_div,abs_neg,abs_mul,hf,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((abs_sub _ _).trans ((add_le_add ht hn).trans_eq (by ring)))

theorem CompactTraceCap.translated (h : CompactTraceCap data H L) (σ : HorizonSign)
    (hr : |r| ≤ 1) (hp : p ∈ H) :
    |traceValue (translateData data σ r) p| ≤ L+2 := by
  rw [translateData.trace]
  apply (abs_sub _ _).trans
  apply add_le_add (h.trace _ hp)
  rw [abs_div,abs_mul,abs_mul,show |σ.factor| = 1 by cases σ <;> norm_num [HorizonSign.factor],
    abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

end JSPPenrose.FixedProfileJet.ExhaustionData
