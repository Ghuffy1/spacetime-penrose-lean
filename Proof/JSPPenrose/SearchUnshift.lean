import JSPPenrose.SearchFace
import JSPPenrose.SurfaceStabilityGap

/-! Restore the original tensor on a smooth search face. The drift is invariant and the signed expansion is strictly negative. -/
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

def unshift (N : Y.UnitNormalField (data.traceShift σ k)) : Y.UnitNormalField data :=
  ⟨N.value,N.isUnitNormal,N.exists_extension⟩

theorem unshift_drift (N : Y.UnitNormalField (data.traceShift σ k)) :
    N.signedStabilityDrift .future = (unshift N).signedStabilityDrift σ := by
  funext z
  have hpair (v : SurfaceTangent z) :
      Y.inducedMetric data z (N.mixedTensorVector z) v =
        Y.inducedMetric data z (σ.factor • (unshift N).mixedTensorVector z) v := by
    change Y.inducedMetric (data.traceShift σ k) z (N.mixedTensorVector z) v = _
    rw [N.mixedTensorVector_pairing,data.traceShift_apply,map_smul,_root_.smul_apply,
      smul_eq_mul,(unshift N).mixedTensorVector_pairing]
    have hz : data.metric.inner (Y.map z) (N.value z) (Y.differential z v) = 0 :=
      (N.isUnitNormal z).2 v
    rw [hz,mul_zero,sub_zero]
    rfl
  change (1:ℝ) • N.mixedTensorVector z = σ.factor • (unshift N).mixedTensorVector z
  rw [one_smul]
  by_contra hne
  let d := N.mixedTensorVector z - σ.factor • (unshift N).mixedTensorVector z
  have ht := Y.inducedMetric_pos data z d (sub_ne_zero.mpr hne)
  have hzero : Y.inducedMetric data z d d = 0 := by
    dsimp only [d]
    rw [map_sub (Y.inducedMetric data z),_root_.sub_apply,hpair,sub_self]
  exact ht.ne' hzero

theorem SearchFace.expansion [T2Space M] (h : SearchFace N H)
    (hs : SignedSearch data B σ k μ H) (z : S) :
    (unshift N).nullExpansion σ z = k := by
  obtain ⟨g,hg,hg',hz,he,hn⟩ := h.defining z
  rw [(unshift N).nullExpansion_eq_levelExpansion g z hg hg' hn σ]
  exact hs.classical (h.frontier z) (hg.of_le (by norm_num)) hg' (by rwa [hz])

theorem SearchFace.trapped [T2Space M] (h : SearchFace N H)
    (hs : SignedSearch data B σ k μ H) (z : S) :
    (unshift N).nullExpansion σ z < 0 :=
  (h.expansion hs z).trans_lt hs.negative

end JSPPenrose.FixedProfileJet.ExhaustionData
