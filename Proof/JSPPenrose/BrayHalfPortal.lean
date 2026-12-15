import JSPPenrose.BrayHalfWallUnion

/-! Coordinate data on one exact end of a two-ended manifold. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfPortalMeas : MeasurableSpace M := borel M
local instance BrayHalfPortalBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}


structure Portal (c : SmoothCoordinateChart M) (r : ℝ) where
  positive : 0 < r
  target : ∀ x : SpatialPoint, r < ‖x‖ → x ∈ c.chart.target
  weight : M → ℝ
  smooth : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ weight
  range : ∀ p, weight p ∈ Icc 0 1
  zero : ∀ p ∉ chartOuterTail c r, ∀ᶠ y in 𝓝 p, weight y = 0
  one : ∀ p ∈ chartOuterTail c (2*r), weight p = 1

namespace Portal

theorem exists_of_proper [T2Space M] [SigmaCompactSpace M] (hr : 0 < r)
    (ht : ∀ x : SpatialPoint, r < ‖x‖ → x ∈ c.chart.target)
    (hp : ∀ p ∉ c.chart.source, ∀ᶠ y in 𝓝 p, y ∉ chartOuterTail c r) :
    Nonempty (Portal c r) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have hc : closure (chartOuterTail c (2*r)) ⊆ chartOuterTail c r := by
    intro p hh
    by_cases h : p ∈ c.chart.source
    · refine ⟨h,?_⟩
      change r < ‖c.chart p‖
      by_contra! hle
      have hv := (c.chart.continuousAt h).norm.eventually_lt_const (show ‖c.chart p‖ < 2*r by linarith)
      obtain ⟨x,hx,hy⟩ := mem_closure_iff_nhds.mp hh _ hv
      exact (show ‖c.chart x‖ < 2*r from hx).not_ge hy.2.le
    obtain ⟨x,hx,hy⟩ := mem_closure_iff_nhds.mp hh _ (hp p h)
    exact (hx (tail_mono c (by linarith : r ≤ 2*r) hy)).elim
  obtain ⟨f,h₀,h₁,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I₃
    (tail_open c r).isClosed_compl isClosed_closure
    (Set.disjoint_left.mpr fun _ hx hy => hx (hc hy)) (n := (⊤ : ℕ∞))
  refine ⟨?_⟩
  exact ⟨hr,ht,f,f.contMDiff,hb,fun p h =>
    h₀.filter_mono (nhds_le_nhdsSet (show p ∈ (chartOuterTail c r)ᶜ from h)),
    fun _ h => (h₁.filter_mono (nhds_le_nhdsSet (subset_closure h))).self_of_nhds⟩

variable (P : Portal c r) {F : SpatialPoint → ℝ} {H : SpatialPoint → SpatialPoint}

def value (F : SpatialPoint → ℝ) (p : M) := P.weight p * F (c.chart p)

def move (c : SmoothCoordinateChart M) (H : SpatialPoint → SpatialPoint) :=
  c.chart.symm ∘ H ∘ c.chart

theorem value_zero (hp : p ∉ chartOuterTail c r) (F : SpatialPoint → ℝ) :
    P.value F p = 0 := by
  rw [value,(P.zero _ hp).self_of_nhds,zero_mul]

theorem value_one (hp : p ∈ chartOuterTail c (2*r)) (F : SpatialPoint → ℝ) :
    P.value F p = F (c.chart p) := by
  rw [value,P.one _ hp,one_mul]

theorem value_local (hp : p ∈ chartOuterTail c (2*r)) (F : SpatialPoint → ℝ) :
    P.value F =ᶠ[𝓝 p] F ∘ c.chart :=
  ((tail_open c _).eventually_mem hp).mono fun _ hy => P.value_one hy F

theorem value_le (p : M) (F : SpatialPoint → ℝ) :
    |P.value F p| ≤ |F (c.chart p)| := by
  rw [value,abs_mul,abs_of_nonneg (P.range p).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (P.range p).2

theorem value_smooth (hF : ∀ x, r < ‖x‖ → ContDiffAt ℝ ∞ F x) :
    ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ (P.value F) := by
  intro p
  by_cases h : p ∈ chartOuterTail c r
  · exact (P.smooth _).mul ((hF _ h.2).contMDiffAt.comp p
      (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds h.1)))
  apply (show ContMDiffAt I₃ 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) p from
    contMDiffAt_const).congr_of_eventuallyEq
  filter_upwards [P.zero _ h] with y hy
  rw [value,hy,zero_mul]

theorem move_smooth (hx : p ∈ c.chart.source) (ht : H (c.chart p) ∈ c.chart.target)
    (hH : ContDiffAt ℝ ∞ H (c.chart p)) : ContMDiffAt I₃ I₃ ∞ (move c H) p :=
  (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds ht)).comp p
    (hH.contMDiffAt.comp p (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hx)))

end Portal

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
