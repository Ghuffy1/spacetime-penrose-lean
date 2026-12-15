import JSPPenrose.TwistFluxEstimate

/-! Finite annular majorants with arbitrarily small mass for the corrected flux. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

variable {δ : ℝ} {ℓ : Develop.Dual SpatialPoint}

lemma allowance_finite (d : SmoothInitialData X) (h : e.radius < L) (δ : ℝ) :
    Integrable (allowance e L δ) d.volume := by
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  have hc := bandCompact h
  exact (integrable_indicator_iff hc.measurableSet).mpr (continuousOn_const.integrableOn_compact hc)

lemma allowance_small (d : SmoothInitialData X) (h : e.radius < L)
    (hδ : 0 < δ) (hd : ∀ z : SpatialPoint, L ≤ ‖z‖ → e.volumeDensity d z ≤ 2) :
    (∫ x, allowance e L δ x ∂d.volume) ≤ bandConstant * δ := by
  have hL := e.radius_pos.trans h
  rw [allowance,integral_indicator (bandCompact h).measurableSet,setIntegral_const,
    smul_eq_mul,measureReal_def]
  exact (mul_le_mul_of_nonneg_right (bandVolume d h hd) (by positivity : 0 ≤ δ / L^3)).trans
    (le_of_eq (by field_simp))

theorem small_tails [ConnectedSpace X] (hd : e.HasRequiredDecay d)
    (hc : e.compactSet.Nonempty) (hn : Tendsto R.N (cocompact X) (𝓝 1))
    (h : FluxDecay e R ℓ) : SmallTails R := by
  intro K hK ε hε
  have hb : 0 ≤ bandConstant := by unfold bandConstant; positivity
  let δ := ε / (bandConstant + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : bandConstant * δ < ε := by
    unfold δ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨r,_,hr⟩ := e.exists_radius_volumeDensity_bounds d hd
  have hl : Tendsto (fun L : ℝ => L / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4)
  obtain ⟨L,A,hinside,hb',hvol⟩ := (((hl.eventually (plateau_large e hd hn)).and
    ((within_large e hd hK).and ((flux_band hd h hδ).and (eventually_gt_atTop r))))).exists
  have hL : 0 < L := by linarith [A.positive]
  have B := A.inc (show L/4 ≤ L by linarith)
  let T : Tail R K :=
    { cutoff := testAt e L
      fn := gaugeAt e (L/4) ℓ
      majorant := allowance e L δ
      smooth := B.test_reg
      gauge := A.gauge_reg ℓ
      support := B.compact hd hc
      range := test_range e L
      onSet := fun _ hx => (B.test_one (hinside hx)).self_of_nhds
      inner := fun _ hz => B.test_zero hz
      away := fun _ hz => A.gauge_zero _ hz
      finite := allowance_finite d B.far _
      bound := hb' A }
  exact ⟨T,(allowance_small d B.far hδ (fun z hz => (hr z (hvol.trans_le hz)).2)).trans_lt he⟩

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
