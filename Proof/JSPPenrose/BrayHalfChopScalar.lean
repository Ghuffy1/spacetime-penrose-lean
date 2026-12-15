import JSPPenrose.BrayHalfBandComparison

/-! Scalar cost of joining an end test to a constant. -/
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

local instance BrayHalfChopScalarMeas : MeasurableSpace M := borel M
local instance BrayHalfChopScalarBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}


theorem Tail.curvature_chart (he : Tail U c a) (D : SmoothInitialData M)
    (hr : a < r) (R : ℝ) :
    ContinuousOn (curvature (c.metricInCoordinates D))
      {x : SpatialPoint | r ≤ ‖x‖ ∧ ‖x‖ ≤ R} := by
  have hh : {x : SpatialPoint | r ≤ ‖x‖ ∧ ‖x‖ ≤ R} ⊆ c.chart.target :=
    fun _ hx => he.target _ (hr.trans_le hx.1)
  apply ((c.volumeDensity_continuousOn D).mul
    (D.scalarCurvature_smooth.continuous.comp_continuousOn c.chart.continuousOn_symm)).mono hh |>.congr
  intro x hx
  change curvature (c.metricInCoordinates D) x = c.volumeDensity D x * D.scalarCurvature (c.chart.symm x)
  rw [c.scalarCurvature_eq_coordinates D (hh hx)]
  rfl

theorem Tail.curvature_positive (he : Tail U c a) (hp : ∀ p, 0 < D.scalarCurvature p)
    (hx : a < ‖x‖) : 0 ≤ curvature (c.metricInCoordinates D) x := by
  have h := (hp (c.chart.symm x)).le
  rw [c.scalarCurvature_eq_coordinates D (he.target _ hx)] at h
  exact mul_nonneg (Real.sqrt_nonneg _) h

theorem scalar_chop_bound {P : SpatialPoint → ℝ} (hf : ContDiff ℝ ∞ F) (m : ℝ)
    (hc : ContinuousOn P {x : SpatialPoint | r*4 ≤ ‖x‖ ∧ ‖x‖ ≤ r*(9/2)})
    (hp : ∀ x ∈ side r, 0 ≤ P x) (hb : ∀ x ∈ side r, P x ≤ 1/r^2) :
    potential (side r) P (chop r m F) ≤
      (∫ x in side r, P x) * (2*m^2) + 2*low r F m := by
  have hs : side r ⊆ {x : SpatialPoint | r*4 ≤ ‖x‖ ∧ ‖x‖ ≤ r*(9/2)} :=
    fun _ hx => ⟨hx.1.le,hx.2⟩
  have hk := isCompact_norm_band (r*4) (r*(9/2))
  have hi : IntegrableOn P (side r) := (hc.integrableOn_compact hk).mono_set hs
  have hj : IntegrableOn (fun x => P x * chop r m F x ^2) (side r) :=
    ((hc.mul ((chop_smooth hf r m).continuous.pow 2).continuousOn).integrableOn_compact hk).mono_set hs
  have hu := (integrable_osc (side_bdd r) hf.continuous m).div_const (r^2)
  unfold Shell.potential low osc
  rw [← integral_mul_const,← integral_div,← integral_const_mul,
    ← integral_add (hi.mul_const _) (hu.const_mul _)]
  apply setIntegral_mono_on hj ((hi.mul_const _).add (hu.const_mul _)) (band_meas _ _)
  intro x hx
  have hx' := chop_error r m F x
  have h₁ : (chop r m F x)^2 ≤ 2*m^2 + 2*(F x-m)^2 := by
    nlinarith [sq_nonneg (chop r m F x - 2*m)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (hp x hx)
  have h₃ := mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg (F x-m))
  rw [one_div,← div_eq_inv_mul] at h₃
  change P x * chop r m F x ^2 ≤ P x * (2*m^2) + 2*((F x-m)^2/r^2)
  linarith

variable [T2Space M]

theorem OnTail.chop_scalar (h : OnTail c a f F) (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (he : Tail U c a) (hr : a < r*4) (hp : ∀ p, 0 < D.scalarCurvature p)
    (hb : ∀ x ∈ side r, curvature (c.metricInCoordinates D) x ≤ 1/r^2) (m : ℝ) :
    scalarPart D (annulus c (r*4) (r*(9/2))) (cutTo c r m f) ≤
      (∫ p in annulus c (r*4) (r*(9/2)), D.scalarCurvature p ∂D.volume) * (2*m^2) + 2*low r F m := by
  have hv := h.chopped he hr.le m
  rw [hv.scalar hi D (he.mono hr.le) hr.le,annulus_curvature hi D (he.mono hr.le)]
  exact scalar_chop_bound h.euclidean m (he.curvature_chart D hr _) (fun _ hx =>
    he.curvature_positive hp (hr.trans hx.1)) hb

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
