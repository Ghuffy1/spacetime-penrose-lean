import JSPPenrose.ScaledZone

/-! Length comparison beyond the rescaled band using the common pointwise metric error. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

variable (P : SelectedPair data B K b μ C)

namespace SelectedPair
theorem remote_length (h : SheetComponent P.region W) (D : MirrorCollar P.result W)
    {z : D.Double} (hz : z ∈ closure (D.half false)) (hf : D.port false z ∉ P.trapped)
    (v : SpatialTangent z) :
    data.tangentNorm (D.port false z) (mfderiv (𝓡∂ 3) (𝓡∂ 3) (D.port false) z v) ≤
      C * D.doubled.tangentNorm z v := by
  have ht := D.half_source hz
  have hu := closure_mono h.subset ((D.port_closure_iff ht).mp hz)
  let w := mfderiv (𝓡∂ 3) (𝓡∂ 3) (D.port false) z v
  have hm := (abs_le.mp (P.metric hu hf w)).1
  have hC : 0 < C := zero_lt_one.trans P.accuracy.enlargement
  apply le_of_sq_le_sq _ (mul_nonneg hC.le (D.doubled.tangentNorm_nonneg z v))
  rw [mul_pow,D.doubled.tangentNorm_sq,data.tangentNorm_sq,D.metric_value ht]
  have hn : 0 ≤ data.metric.inner (D.port false z) w w := by
    rw [← data.tangentNorm_sq]; exact sq_nonneg _
  have hc := mul_le_mul_of_nonneg_right P.accuracy.remote hn
  rw [one_mul,mul_assoc] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by linarith only [hm]) (sq_nonneg _))

end SelectedPair

end JSPPenrose.FixedProfileJet.ExhaustionData
