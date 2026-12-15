import JSPPenrose.ReflectedAtlas

/-! A reflection exchanging the two exterior charts preserves equal-radius cuts and all of the selected weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.SheetReflection
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
variable (R : SheetReflection data)

open OuterAtlas

def Exchanges (c b : SmoothCoordinateChart M) : Prop :=
  (∀ x, R.map x ∈ b.chart.source ↔ x ∈ c.chart.source) ∧
    ∀ x ∈ c.chart.source, b.chart (R.map x) = c.chart x

theorem exchange_reverse {c b : SmoothCoordinateChart M} (h : R.Exchanges c b) :
    R.Exchanges b c := by
  constructor
  · intro x
    have s := h.1 (R.map x)
    rw [R.twice] at s
    exact s.symm
  · intro x hx
    have hit := (h.1 (R.map x)).mp (by rwa [R.twice])
    have e := h.2 _ hit
    rw [R.twice] at e
    exact e.symm

theorem tail_exchange {c b : SmoothCoordinateChart M} (h : R.Exchanges c b)
    (r : ℝ) (x : M) :
    R.map x ∈ chartOuterTail b r ↔ x ∈ chartOuterTail c r := by
  constructor
  · rintro ⟨hx,hr⟩
    have hq := (h.1 x).mp hx
    change r < ‖b.chart (R.map x)‖ at hr
    exact ⟨hq,by rwa [h.2 x hq] at hr⟩
  · rintro ⟨hx,hr⟩
    exact ⟨(h.1 x).mpr hx,by change r < ‖b.chart (R.map x)‖; rwa [h.2 x hx]⟩

theorem cut_invariant {c b : SmoothCoordinateChart M} (h : R.Exchanges c b)
    (r : ℝ) : R.map ⁻¹' twoEndTruncation c b r r = twoEndTruncation c b r r := by
  ext x
  simp only [mem_preimage,twoEndTruncation,mem_compl_iff,mem_union,
    R.tail_exchange h,R.tail_exchange (R.exchange_reverse h),or_comm]

theorem weight_invariant {c b : SmoothCoordinateChart M} (h : R.Exchanges c b)
    (hd : Disjoint c.chart.source b.chart.source) (r q : ℝ) (x : M) :
    twoEndWeight c b r q (R.map x) = twoEndWeight c b r q x := by
  classical
  have g := R.exchange_reverse h
  by_cases hx : x ∈ c.chart.source
  · have hy := (h.1 x).mpr hx
    have hn : R.map x ∉ c.chart.source := fun k => Set.disjoint_left.mp hd k hy
    simp only [twoEndWeight,ite_eq_left hx,ite_eq_left hy,ite_eq_right hn,h.2 x hx]
  by_cases hy : x ∈ b.chart.source
  · have hk := (g.1 x).mpr hy
    simp only [twoEndWeight,ite_eq_left hk,ite_eq_right hx,ite_eq_left hy,g.2 x hy]
  simp only [twoEndWeight,h.1,g.1,ite_eq_right hx,ite_eq_right hy]

end JSPPenrose.FixedProfileJet.SheetReflection
