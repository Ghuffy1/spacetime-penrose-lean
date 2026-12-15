import JSPPenrose.BrayHalfLayerStore

/-! A nonzero test cannot have both zero core cost and zero selected annular energy. -/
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

local instance BrayHalfLayerLiveMeas : MeasurableSpace M := borel M
local instance BrayHalfLayerLiveBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}
variable [T2Space M] {B Z δ : ℝ} {w v φ : M → ℝ}


theorem core_trivial (he : Tail U c a) (ho : IsOpen U) (hr : a ≤ r) (hR : r < R)
    (hp : ∀ x, 0 < D.scalarCurvature x) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f)
    (hz : coreEnergy D U c R f = 0) (p : M) (hx : p ∈ U \ chartOuterTail c r) :
    f p = 0 := by
  let : Measure.IsOpenPosMeasure D.volume := D.volume_isOpenPosMeasure
  let W := U \ chartOuterTail c R
  have hi := integrable_core D he R (density_continuous D hf)
  have h₀ : Capacity.density D f =ᵐ[D.volume.restrict W] 0 :=
    (integral_eq_zero_iff_of_nonneg (density_nn hp _) hi).mp hz
  have h₁ : Capacity.density D f =ᵐ[D.volume.restrict (_root_.interior W)] 0 :=
    h₀.filter_mono (ae_mono (Measure.restrict_mono interior_subset le_rfl))
  have hW : p ∈ _root_.interior W :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (ho.mem_nhds hx.1) (he.guard hr hR hx.2))
  have hh : Capacity.density D f p = 0 := Measure.eqOn_open_of_ae_eq h₁ isOpen_interior
    (density_continuous D hf).continuousOn continuousOn_const hW
  unfold Capacity.density at hh
  by_contra hn
  linarith only [hh,sq_nonneg (speed D f p),mul_pos (hp p) (sq_pos_of_ne_zero hn)]

theorem OnTail.live (hf : OnTail c a f F)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (ho : IsOpen U)
    (hr : a < r) (hR : r < R/2) (hp : ∀ p, 0 < D.scalarCurvature p)
    (ht : SmallTail D c a ε) (hx : p ∈ U \ chartOuterTail c R) (hn : f p ≠ 0) :
    0 < coreEnergy D U c (R/2) f + Shell.energy (band r (R*5)) F := by
  have hR' : 0 < R := by linarith only [he.positive,hr,hR]
  by_contra! hh
  have hz : coreEnergy D U c (R/2) f = 0 := by
    linarith only [hh,core_positive hp U c (R/2) f,energy_nn (band r (R*5)) F]
  have hy : p ∈ U ∩ sideRegion c (R*5) (R*5) true :=
    ⟨hx.1,Cylindrical.core_ball (by linarith : R < R*5) hx⟩
  have h₁ := kinetic_live (data:=D) he hr (by linarith : r < R*5) hf.smooth hy hn
    (core_trivial he ho hr.le hR hp hf.smooth hz)
  have h₂ := integrable_annulus D (he.mono hr.le) (R*5) (speed_sq_continuous D hf.smooth)
  have h₃ : 0 < kinetic D (annulus c r (R*5)) f := by
    refine h₁.trans_le (kinetic_mono ?_ h₂)
    intro y h
    exact ⟨h.1,fun hu => (not_lt.mpr (le_of_lt (h.2 h.1.1))) hu.2⟩
  have h₄ := (hf.kinetic_compare hi he hr (R:=R*5)
    (fun _ hx => ht.base (hr.trans hx.1))).2
  linarith only [hh,hz,h₃,h₄]

theorem live_store (hf : OnTail c a f F) (hg : OnTail c a g G)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (ho : IsOpen U)
    (hr : a < r) (hR : r < R/2) (hp : ∀ p, 0 < D.scalarCurvature p)
    (ht : SmallTail D c a ε) (hx : ∃ p ∈ U \ chartOuterTail c R, f p ≠ 0 ∨ g p ≠ 0) :
    0 < sumCore D U c (R/2) f g + Shell.store r R F G := by
  unfold sumCore Shell.store pairEnergy
  have hl := low_nn R G 0
  obtain ⟨p,hx,hf'|hg'⟩ := hx
  · linarith only [hf.live hi he ho hr hR hp ht hx hf',core_positive hp U c (R/2) g,
      energy_nn (band r (R*5)) G,hl]
  linarith only [hg.live hi he ho hr hR hp ht hx hg',core_positive hp U c (R/2) f,
    energy_nn (band r (R*5)) F,hl]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
