import JSPPenrose.AMOuterLayer

/-! Weak maximality and comparison clearance remove both forcing terms on the entire regular strip. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


variable [T2Space M] {I O H : Set M} {f : M → ℝ} {v : ℝ}
 {F : M → ℝ} {T : Set M}
    {ν m z L ε δ : ℝ} {n : ℕ}

open JSPPenrose.AMOuter.Chart

variable {U : Set M}

theorem release (h : Shell I O D H)
    (hε : 0 < ε) (hε' : ε ≤ 1/8)
    (hb : Belt (data.affineSecondFundamental (-s) (k/2)) T f F ν m z (-4*ε) L ε δ n)
    (ht : band I O ⊆ T)
    (ha : ∀ p ∈ band I O ∩ D, m * f p ≤ -1)
    (hc : ∀ p ∈ frontier O, 1 ≤ m * f p)
    (hp : ∀ p ∈ supportRegion data s k H, 0 ≤ F p)
    (hn : ∀ p ∉ U, F p ≤ 0)
    (hu : ∀ E, IsClosed E → D ⊆ interior E →
      LowerFaceTest data s (k - 6*ε) E (supportRegion data s k H) → U ⊆ interior E) :
    Layer data s k I O D H f ν m z L ε δ n := by
  have hmv (v) (hv : |v - z| ≤ 4) : -1 < m * v ∧ m * v < 1 := by
    obtain ⟨a,b⟩ := abs_le.mp (hb.close v hv)
    constructor <;> linarith
  have hs (v) (hv : |v - z| ≤ 4) : Slice I O D H f v := by
    refine ⟨h,hb.smooth,fun p hq => ?_,fun p hq => ?_,?_⟩
    · exact lt_of_mul_lt_mul_left ((ha p hq).trans_lt (hmv v hv).1) hb.mass.le
    · exact lt_of_mul_lt_mul_left ((hmv v hv).2.trans_le (hc p hq)) hb.mass.le
    · intro p hq he
      exact hb.regular p (ht hq) (by rwa [he])
  have he (p) (hq : p ∈ band I O) (hz : |f p - z| ≤ 4) :
      k - 6*ε + 2 * F p ≤ data.levelMeanCurvature f p + s * data.levelTensorTrace f p ∧
      data.levelMeanCurvature f p + s * data.levelTensorTrace f p ≤ k - 2*ε + 2 * F p := by
    have hh := hb.expansion p (ht hq) hz
    rw [JSPPenrose.AMOuter.Gradient.affine_level data (hb.regular p (ht hq) hz)] at hh
    change |data.levelMeanCurvature f p - _ - _ - _| ≤ ε at hh
    obtain ⟨a,b⟩ := abs_le.mp hh
    obtain ⟨c,d⟩ := abs_le.mp (hb.close (f p) hz)
    constructor <;> linarith
  have hneg (p) (hq : p ∈ band I O) (hz : |f p - z| ≤ 4) : F p ≤ 0 := by
    have hh := hs _ hz
    refine hn p (fun hpu => (hh.front_of_level hq rfl).2 (hu _ hh.compact.isClosed hh.contains
      (hh.lower_face ?_) hpu))
    intro x hx hy hxZ
    linarith [(he x hx (by rwa [hy])).1,hp x hxZ]
  have hupper (p) (hq : p ∈ band I O) (hz : |f p - z| ≤ 4) :
      data.levelMeanCurvature f p + s * data.levelTensorTrace f p ≤ k - 2*ε := by
    linarith [(he p hq hz).2,hneg p hq hz]
  have hzero (p) (hq : p ∈ band I O) (hz : |f p - z| ≤ 4) : F p = 0 := by
    have hh := hs _ hz
    refine le_antisymm (hneg p hq hz) (hp p ?_)
    apply hh.region _ (Or.inr ⟨hq.1,le_refl (f p)⟩)
    intro x hx hy
    linarith [hupper x hx (by rwa [hy])]
  refine ⟨⟨h.compact,h.free,hb.smooth,hb.mass,hb.visc,hb.visc5,fun p hq => hb.visc3 p (ht hq),
    fun p hq hz => (hs _ hz).middle hq rfl,?_,fun p hq hz => hb.equation p (ht hq)
      (hzero p hq hz)⟩,hb.small,fun p hq => hb.high p (ht hq),
      fun p hq => hb.steep p (ht hq),hb.close,hs,?_⟩
  · intro p hq hz
    exact abs_le.mpr ⟨(hmv _ hz).1.le,(hmv _ hz).2.le⟩
  intro p hq hz
  simpa only [hzero p hq hz,mul_zero,add_zero] using he p hq hz

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
