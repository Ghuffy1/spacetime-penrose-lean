import JSPPenrose.BrayHalfChartValues

/-! Constant values and the weighted scalar term on a chart annulus. -/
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

local instance BrayHalfChartScalarMeas : MeasurableSpace M := borel M
local instance BrayHalfChartScalarBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}


theorem Tail.map_target (he : Tail U c a) (hx : a < ‖x‖) :
    c.chart.symm x ∈ chartOuterTail c a := by
  have ht := he.target _ hx
  exact ⟨c.chart.map_target ht,by change a < ‖c.chart (c.chart.symm x)‖; rwa [c.chart.right_inv ht]⟩

theorem OnTail.congr (h : OnTail c a f F) (he : Tail U c a)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) (heq : EqOn f g (chartOuterTail c a)) :
    OnTail c a g F :=
  ⟨hg,h.euclidean,fun _ hx => (heq (he.map_target hx)).symm.trans (h.agree _ hx)⟩

theorem OnTail.mono (h : OnTail c a f F) (hb : a ≤ b) : OnTail c b f F :=
  ⟨h.smooth,h.euclidean,fun x hx => h.agree x (hb.trans_lt hx)⟩

variable [T2Space M]

def scalarPart (D : SmoothInitialData M) (U : Set M) (f : M → ℝ) :=
  ∫ p in U, D.scalarCurvature p * (f p)^2 ∂D.volume

theorem scalarPart_nonnegative (hp : ∀ x, 0 < D.scalarCurvature x)
    (U : Set M) (f : M → ℝ) : 0 ≤ scalarPart D U f :=
  integral_nonneg fun x => mul_nonneg (hp x).le (sq_nonneg _)

theorem annulus_energy (D : SmoothInitialData M) (he : Tail U c r) (R : ℝ)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    setEnergy D (annulus c r R) f =
      kinetic D (annulus c r R) f + scalarPart D (annulus c r R) f / 8 := by
  have h₁ := integrable_annulus D he R (speed_sq_continuous D hf)
  have h₂ := integrable_annulus (f:=fun p => D.scalarCurvature p * (f p)^2) D he R (D.scalarCurvature_smooth.continuous.mul
    (hf.continuous.pow 2))
  unfold setEnergy kinetic scalarPart Capacity.density
  rw [integral_add h₁ (h₂.div_const _),integral_div]

theorem OnTail.scalar (h : OnTail c a f F) (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (D : SmoothInitialData M) (he : Tail U c r) (hr : a ≤ r) (R : ℝ) :
    scalarPart D (annulus c r R) f =
      potential (band r R) (curvature (c.metricInCoordinates D)) F := by
  unfold scalarPart potential
  rw [integral_band (f:=fun p => D.scalarCurvature p * (f p)^2) hi D he R (D.scalarCurvature_smooth.continuous.mul (h.smooth.continuous.pow 2))]
  apply setIntegral_congr_fun (band_meas _ _)
  intro x hx
  dsimp only
  rw [c.scalarCurvature_eq_coordinates D (he.target_band hx),h.agree _ (hr.trans_lt hx.1),
    ← mul_assoc]
  rfl

theorem OnTail.square (h : OnTail c a f F) (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (D : SmoothInitialData M) (he : Tail U c r) (hr : a ≤ r) (R : ℝ) :
    squareMass D (annulus c r R) f =
      potential (band r R) (c.volumeDensity D) F := by
  unfold squareMass potential
  rw [integral_band (f:=fun p => (f p)^2) hi D he R (h.smooth.continuous.pow 2)]
  apply setIntegral_congr_fun (band_meas _ _)
  intro x hx
  dsimp only
  rw [h.agree _ (hr.trans_lt hx.1)]

theorem annulus_curvature (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (D : SmoothInitialData M) (he : Tail U c r) (R : ℝ) :
    (∫ p in annulus c r R, D.scalarCurvature p ∂D.volume) =
      ∫ x in band r R, curvature (c.metricInCoordinates D) x := by
  rw [integral_band hi D he R D.scalarCurvature_smooth.continuous]
  apply setIntegral_congr_fun (band_meas _ _)
  intro x hx
  dsimp only
  rw [c.scalarCurvature_eq_coordinates D (he.target_band hx)]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
