import JSPPenrose.BrayHalfBandGeometry

/-! Integrated kinetic and mean-value comparison on a single chart band. -/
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

local instance BrayHalfBandComparisonMeas : MeasurableSpace M := borel M
local instance BrayHalfBandComparisonBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}


theorem bend_norm (A : TensorField) (R : ℝ) (x : SpatialPoint) :
    ‖bend A R x - 1‖ ≤ ‖A x-1‖ := by
  rw [bend,add_sub_cancel_right,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (zoom_norm _ _ _)

variable [T2Space M]

theorem OnTail.kinetic_compare (h : OnTail c a f F) (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (he : Tail U c a) (hr : a < r) (hb : ∀ x ∈ band r R, ComparableAt D c x) :
    energy (band r R) F ≤ 4 * kinetic D (annulus c r R) f ∧
      kinetic D (annulus c r R) f ≤ 3 * energy (band r R) F := by
  have hs := speed_sq_continuous D h.smooth
  have hu := he.band_integrable D hr R hs
  have hv := integrable_energy (band_bdd r R) h.euclidean
  have hp (x : SpatialPoint) (hx : x ∈ band r R) :=
    (hb x hx).speed ((he.mono hr.le).target_band hx) h (hr.trans hx.1)
  unfold Shell.energy kinetic
  rw [integral_band hi D (he.mono hr.le) R hs,← integral_const_mul,← integral_const_mul]
  exact ⟨setIntegral_mono_on hv (hu.const_mul _) (band_meas _ _) (fun x hx => (hp x hx).1),
    setIntegral_mono_on hu (hv.const_mul _) (band_meas _ _) (fun x hx => (hp x hx).2)⟩

theorem OnTail.osc_compare (h : OnTail c a f F) (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (he : Tail U c a) (hr : a < r) (hb : ∀ x ∈ band r R, ComparableAt D c x) :
    osc (band r R) F 0 ≤ 2 * squareMass D (annulus c r R) f := by
  have hs : Continuous (fun p => (f p)^2) := h.smooth.continuous.pow 2
  have hu := he.band_integrable D hr R hs
  unfold osc squareMass
  rw [integral_band hi D (he.mono hr.le) R hs,← integral_const_mul]
  apply setIntegral_mono_on (integrable_osc (band_bdd _ _) h.euclidean.continuous 0)
    (hu.const_mul _) (band_meas _ _)
  intro x hx
  rw [h.agree _ (hr.trans hx.1),sub_zero]
  linarith [mul_le_mul_of_nonneg_right (hb _ hx).lower (sq_nonneg (F x))]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
