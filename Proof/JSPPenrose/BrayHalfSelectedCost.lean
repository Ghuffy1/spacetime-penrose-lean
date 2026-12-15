import JSPPenrose.BrayHalfCutCost

/-! A spectral lower bound survives the selected truncation. -/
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

local instance BrayHalfSelectedCostMeas : MeasurableSpace M := borel M
local instance BrayHalfSelectedCostBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}
variable [T2Space M] {B Z δ : ℝ} {w v φ : M → ℝ}


theorem LowerCost.selected (hb : LowerCost D U B)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (ho : IsOpen U)
    (hr : a < r*4) (hp : ∀ p, 0 < D.scalarCurvature p)
    (hint : Integrable D.scalarCurvature D.volume) (ht : SmallTail D c a ε)
    (hc : ChopConstant Z) (hZ : 0 < Z) (hε : 0 < ε)
    (hf : OnTail c a f F) (hg : OnTail c a g G) (hz : ∀ p ∈ frontier U, f p = g p)
    (hs : Selection ρ t C R r F G m) :
    m^2 * B ≤ 2*(sumCore D U c (r*4) f g +
      (3*Z+1)*t*Shell.store (R*ρ) R F G + ε*m^2) := by
  have hz' (p : M) (hx : p ∈ frontier U) : cutTo c r m f p = cutTo c r 0 g p := by
    rw [he.cutTo_frontier ho hr.le hx,he.cutTo_frontier ho hr.le hx,hz _ hx]
  have h₁ := hf.cutTo_cost hi he ho hr hp hint ht hc hε m
  have h₂ := hg.cutTo_cost hi he ho hr hp hint ht hc hε 0
  have h₃ := mul_le_mul_of_nonneg_left hs.small (by positivity : 0 ≤ 3*Z+1)
  refine (hb _ _ m (he.end_value hr.le hf.smooth m) (he.end_value hr.le hg.smooth 0) hz').trans ?_
  unfold pairEnergy at h₃
  unfold sumCore
  linarith only [h₁,h₂,h₃]

theorem sumCore_nonneg (hp : ∀ p, 0 < D.scalarCurvature p)
    (U : Set M) (c : SmoothCoordinateChart M) (r : ℝ) (f g : M → ℝ) :
    0 ≤ sumCore D U c r f g :=
  add_nonneg (core_positive hp _ _ _ _) (core_positive hp _ _ _ _)

def pairKinetic (D : SmoothInitialData M) (W : Set M) (f g : M → ℝ) :=
  kinetic D W f + kinetic D W g

theorem pairKinetic_nonneg (D : SmoothInitialData M) (W : Set M) (f g : M → ℝ) :
    0 ≤ pairKinetic D W f g := add_nonneg (kinetic_nn _ _ _) (kinetic_nn _ _ _)

theorem sumCore_split (D : SmoothInitialData M) (he : Tail U c a) (hr : a ≤ r)
    (hR : r ≤ R) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) :
    sumCore D U c R f g = sumCore D U c r f g + pairKinetic D (annulus c r R) f g +
      (scalarPart D (annulus c r R) f + scalarPart D (annulus c r R) g)/8 := by
  unfold sumCore pairKinetic
  rw [core_split D he hr hR hf,core_split D he hr hR hg,annulus_energy D (he.mono hr) _ hf,
    annulus_energy D (he.mono hr) _ hg]
  ring

theorem sumCore_growth (hp : ∀ p, 0 < D.scalarCurvature p)
    (he : Tail U c a) (hr : a ≤ r) (hR : r ≤ R) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) :
    sumCore D U c r f g + pairKinetic D (annulus c r R) f g ≤ sumCore D U c R f g := by
  rw [sumCore_split D he hr hR hf hg]
  exact le_add_of_nonneg_right (div_nonneg (add_nonneg
    (scalarPart_nonnegative hp _ _) (scalarPart_nonnegative hp _ _)) (by norm_num))

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
