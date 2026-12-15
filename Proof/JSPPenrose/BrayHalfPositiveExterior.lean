import JSPPenrose.BrayHalfScaleBarrier
import JSPPenrose.BrayHalfConformalMass

/-! Normalization produces a single positive scalar curvature exterior with the same obstacles. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfPositiveExteriorMeas : MeasurableSpace M := borel M
local instance BrayHalfPositiveExteriorBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

variable {E : ℝ} {S : ClosedSurface M} {H : Set M}

structure PositiveExterior (D : SmoothInitialData M) (Ω H : Set M)
    (c : SmoothCoordinateChart M) (q E : ℝ) : Prop where
  interior : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p
  isOpen : IsOpen Ω
  connected : IsConnected Ω
  nonempty : (frontier Ω).Nonempty
  exterior : EndOfHalf Ω c
  rate : 1/2 < q
  rate_one : q < 1
  decay : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1)
  energy : Tendsto (admEnergyFlux (c.metricInCoordinates D)) atTop (𝓝 E)
  positive : ∀ p, 0 < D.scalarCurvature p
  integrable : Integrable D.scalarCurvature D.volume
  zero : ∀ p, D.secondFundamentalForm p = 0
  window : Window D H
  seam : frontier Ω ⊆ obstacle D

theorem SuperharmonicFactor.scalar_integrable [SigmaCompactSpace M]
    (h : SuperharmonicFactor D Ω U) (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hR : Integrable D.scalarCurvature D.volume) (hb : ∀ x, U x ≤ a) :
    Integrable (D.conformal U h.smooth h.positive).scalarCurvature
      (D.conformal U h.smooth h.positive).volume := by
  have ht : Integrable (fun x => D.scalarCurvature x * U x^2) D.volume := by
    apply (hR.norm.mul_const (a ^ 2)).mono'
    · exact hR.aestronglyMeasurable.mul (h.smooth.continuous.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [norm_mul,norm_pow,Real.norm_eq_abs (U x),abs_of_pos (h.positive _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.positive _).le (hb x) _) (norm_nonneg _)
  rw [conformal_volume D _ _ hi]
  apply (integrable_withDensity_iff_integrable_smul'
    (h.smooth.continuous.measurable.pow_const 6).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  apply (ht.sub ((h.lap_int h.smooth.continuous).const_mul 8)).congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ U x ^ 6),smul_eq_mul,
    D.conformal_scalarCurvature]
  dsimp only [Pi.sub_apply]
  field_simp [(h.positive x).ne']

theorem normalized_obstacle [SigmaCompactSpace M] (h : Source D Ω c q a F) (ha : 0 < a)
    (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hu : SuperharmonicFactor D Ω (normalizedFactor a F)) :
    obstacle (D.conformal (normalizedFactor a F) hu.smooth hu.positive) =
      obstacle (h.physical ha) := by
  ext x
  simp only [obstacle,mem_ofPred_eq,normalized_expansion h ha hz hu]

theorem normalized_exterior [SigmaCompactSpace M] (hm : MinimalHalf D Ω S c b E)
    (hg : PreparedHeightGeometry D c b r R q) (hq : 1/2 < q) (h₁ : q < 1)
    (h : Source D Ω c q a F) (ha : 0 < a) (hH : Window (h.physical ha) H)
    (hu : SuperharmonicFactor D Ω (normalizedFactor a F)) :
    PositiveExterior (D.conformal (normalizedFactor a F) hu.smooth hu.positive) Ω H c q
      (E - charge D (normalizedFactor a F) / (2*Real.pi)) := by
  obtain ⟨J,hex,hΩ⟩ := hm.symmetry
  have he := of_half hg hΩ hex
  have hd : Decays c q 1 (normalizedFactor a F) := by
    have hn : normalizedFactor a F = fun x => a⁻¹ + (-a⁻¹) * F x := by
      ext x
      unfold normalizedFactor factor
      ring
    rw [hn,← show a⁻¹ + (-a⁻¹)*(1-a) = 1 by field_simp; ring]
    exact h.decay.linear he h.smooth _ _
  refine ⟨hg.interior,hΩ.isOpen,hΩ.connected,hΩ.boundary.symm ▸ hΩ.nonempty,he,hq,h₁,
    conformal_decay he hg.positive_rate hg.first_decay hu.smooth hu.positive hd,
    conformal_mass D he hq hg.first_decay hu.smooth hu.positive hd hm.energy ?_,?_,
    hu.scalar_integrable hg.interior hm.integrable (a := a⁻¹) ?_,conformal_zero hm.zero _ _,
    ⟨hH.1,fun L hl hb => hH.2 L hl ((normalized_expansion h ha hm.zero hu).mp hb)⟩,?_⟩
  · apply shifted_charge D hg.interior hΩ.isOpen he hu.smooth (a := a⁻¹) _ hu.compact
    apply Subset.trans _ h.inside
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport
    intro hx'
    exact hx (by simp [normalizedFactor,factor,hx'])
  · intro x
    rw [D.conformal_scalarCurvature]
    have hp := hu.positive x
    exact mul_pos (by positivity) (sub_pos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (hu.sign x)).trans_lt (hm.positive x)))
  · intro x
    exact mul_le_of_le_one_right (inv_nonneg.mpr ha.le) (h.factor_bounds x).2
  rw [normalized_obstacle h ha hm.zero hu]
  exact h.obstacle_seam ha hΩ hm.zero

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

