import JSPPenrose.BrayHalfChartScalar

/-! Splitting compact core and annuli, including the contribution of a constant end value. -/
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

local instance BrayHalfCoreIntegralMeas : MeasurableSpace M := borel M
local instance BrayHalfCoreIntegralBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}


theorem Tail.guard (he : Tail U c a) (ha : a ≤ r) (hr : r < R)
    (hp : p ∉ chartOuterTail c r) :
    ∀ᶠ y in 𝓝 p, y ∉ chartOuterTail c R := by
  by_cases hs : p ∈ c.chart.source
  · have hl : ‖c.chart p‖ ≤ r := le_of_not_gt fun h => hp ⟨hs,h⟩
    have hc := (c.chart.continuousAt hs).norm
    filter_upwards [hc.eventually (gt_mem_nhds (hl.trans_lt hr))] with y hy
    exact fun h => (not_lt.mpr hy.le) h.2
  exact (he.mono (ha.trans hr.le)).proper p hs

theorem Tail.cutTo_germ (he : Tail U c a) (hr : a ≤ r*4)
    (hp : p ∉ chartOuterTail c (r*4)) (m : ℝ) (f : M → ℝ) :
    cutTo c r m f =ᶠ[𝓝 p] f := by
  have h : 0 < r := by linarith only [hr,he.positive]
  filter_upwards [he.guard hr (by linarith : r*4 < r*(33/8)) hp] with y hy
  exact cutTo_core h m f hy

theorem core_union (he : Tail U c a) (hr : a ≤ r) (hR : r ≤ R) :
    (U \ chartOuterTail c r) ∪ annulus c r R = U \ chartOuterTail c R := by
  have h := (he.mono hr).inside
  have h' := tail_mono c hR
  unfold annulus
  tauto_set

theorem core_disjoint (U : Set M) (c : SmoothCoordinateChart M) (r R : ℝ) :
    Disjoint (U \ chartOuterTail c r) (annulus c r R) :=
  disjoint_left.mpr fun _ hx hy => hx.2 hy.1

variable [T2Space M]

def coreEnergy (D : SmoothInitialData M) (U : Set M) (c : SmoothCoordinateChart M)
    (r : ℝ) (f : M → ℝ) := setEnergy D (U \ chartOuterTail c r) f

theorem core_split (D : SmoothInitialData M) (he : Tail U c a) (hr : a ≤ r)
    (hR : r ≤ R) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    coreEnergy D U c R f = coreEnergy D U c r f + setEnergy D (annulus c r R) f := by
  unfold coreEnergy setEnergy
  rw [← core_union he hr hR,setIntegral_union (core_disjoint _ _ _ _) (measurable_annulus _ _ _)
    (integrable_core D he _ (density_continuous D hf))
    (integrable_annulus D (he.mono hr) _ (density_continuous D hf))]

theorem core_congr (D : SmoothInitialData M) (ho : IsOpen U)
    (h : ∀ x ∈ U \ chartOuterTail c r, f =ᶠ[𝓝 x] g) :
    coreEnergy D U c r f = coreEnergy D U c r g := by
  apply setIntegral_congr_fun (ho.measurableSet.diff (tail_open c r).measurableSet)
  intro x hx
  unfold Capacity.density speed
  rw [D.gradient_eq_of_eventuallyEq (h x hx),(h x hx).eq_of_nhds]

theorem core_positive (hp : ∀ x, 0 < D.scalarCurvature x) (U : Set M)
    (c : SmoothCoordinateChart M) (r : ℝ) (f : M → ℝ) : 0 ≤ coreEnergy D U c r f :=
  integral_nonneg (density_nn hp _)

theorem Tail.cutTo_split (he : Tail U c a) (ho : IsOpen U)
    (hr : a ≤ r*4) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (m : ℝ)
    (hi : Integrable D.scalarCurvature D.volume) :
    setEnergy D U (cutTo c r m f) = coreEnergy D U c (r*4) f +
      setEnergy D (annulus c (r*4) (r*(9/2))) (cutTo c r m f) +
      (∫ p in chartOuterTail c (r*(9/2)), D.scalarCurvature p ∂D.volume)*m^2/8 := by
  have hr' : 0 < r := by linarith only [he.positive,hr]
  have hr'' : r*4 ≤ r*(9/2) := by linarith
  let V := chartOuterTail c (r*(9/2))
  have hv : V ⊆ U := (he.mono (hr.trans hr'')).inside
  have hV : MeasurableSet V := (tail_open _ _).measurableSet
  have hu : (U \ V) ∪ V = U := sdiff_union_of_subset hv
  have hj := he.end_value hr hf m
  have hk := hj.integrable ho hi
  have hn : setEnergy D V (cutTo c r m f) =
      (∫ p in V, D.scalarCurvature p ∂D.volume)*m^2/8 := by
    rw [setEnergy,← integral_mul_const,← integral_div]
    apply setIntegral_congr_fun hV
    intro p hp
    have hh : cutTo c r m f =ᶠ[𝓝 p] fun _ => m := by
      filter_upwards [(tail_open _ _).mem_nhds hp] with y hy
      exact cutTo_zero hr' m f hy
    simp only [Capacity.density,speed_zero D hh,hh.eq_of_nhds,zero_pow two_ne_zero,zero_add]
  calc
    _ = coreEnergy D U c (r*(9/2)) (cutTo c r m f) + setEnergy D V (cutTo c r m f) := by
      unfold coreEnergy setEnergy
      rw [← setIntegral_union (show Disjoint (U \ V) V from disjoint_sdiff_left) hV
        (hk.mono_set sdiff_subset) (hk.mono_set hv),hu]
    _ = _ := by
      rw [core_split D he hr hr'' hj.smooth,
        core_congr D ho (fun _ hx => he.cutTo_germ hr hx.2 m f),hn]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
