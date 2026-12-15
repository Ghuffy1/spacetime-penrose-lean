import JSPPenrose.TwistMetricRates

/-! Derive the end estimates on the normalized one-form from the original lapse, shift and metric. -/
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



open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

variable {u : ℝ} {v : E}

lemma Falloff.congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {p : F} (A : Falloff f p) (he : f =ᶠ[cocompact E] g) :
    Falloff g p := by
  have hn : ∀ᶠ y in cocompact E, f =ᶠ[𝓝 y] g := by
    obtain ⟨K,hK,h⟩ := mem_cocompact.mp he
    filter_upwards [hK.compl_mem_cocompact] with y hy
    exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hy) h
  constructor
  · filter_upwards [A.regular,hn] with y hy hz using hy.congr_of_eventuallyEq hz.symm
  · apply A.value.congr'
    filter_upwards [he] with y hy
    rw [hy]
  apply A.slope.congr'
  filter_upwards [hn] with y hy
  rw [hy.fderiv_eq]

abbrev State := Develop.Form E × ℝ × E

def state (e : AsymptoticEnd X) (R : Potentials d) (y : E) : State :=
  (form e.toSmoothCoordinateChart d y,R.u (e.chart.symm y),
    e.toSmoothCoordinateChart.vectorInCoordinates R.Y y)

def gap (p : State) := p.2.1 ^ 2 - p.1 p.2.2 p.2.2
def ratio (p : State) : Λ := (gap p)⁻¹ • p.1 p.2.2

lemma smooth_gap : ContDiff ℝ 1 gap := by
  have hg : ContDiff ℝ 1 (fun p : State => p.1) := contDiff_fst
  have hv : ContDiff ℝ 1 (fun p : State => p.2.2) := contDiff_snd.comp contDiff_snd
  exact ((contDiff_fst.comp contDiff_snd).pow 2).sub ((hg.clm_apply hv).clm_apply hv)

lemma smooth_ratio {p : State} (h : gap p ≠ 0) : ContDiffAt ℝ 1 ratio p := by
  have hg : ContDiff ℝ 1 (fun p : State => p.1) := contDiff_fst
  have hv : ContDiff ℝ 1 (fun p : State => p.2.2) := contDiff_snd.comp contDiff_snd
  exact (smooth_gap.contDiffAt.inv h).smul (hg.contDiffAt.clm_apply hv.contDiffAt)

lemma gap_state (hy : y ∈ e.chart.target) :
    gap (state e R y) = R.N (e.chart.symm y) := by
  unfold state gap
  dsimp only
  rw [form_at,e.toSmoothCoordinateChart.inverseDifferential_vectorInCoordinates R.Y hy]
  rfl

structure StationaryEnd (e : AsymptoticEnd X) (R : Potentials d) (u : ℝ) (v : E) : Prop
    extends End e d where
  time : 0 < u
  unit : u ^ 2 - ‖v‖ ^ 2 = 1
  lapse : Falloff (R.u ∘ e.chart.symm) u
  shift : Falloff (e.toSmoothCoordinateChart.vectorInCoordinates R.Y) v

namespace StationaryEnd
variable (A : StationaryEnd e R u v)
include A

lemma original : Falloff (state e R) (euclidean E,u,v) :=
  (form_rates A.decay).prod (A.lapse.prod A.shift)

lemma normalized : gap (euclidean E,u,v) = 1 := by
  change u ^ 2 - inner ℝ v v = 1
  rw [real_inner_self_eq_norm_sq,A.unit]

lemma norm : Falloff (R.N ∘ e.chart.symm) 1 := by
  have h := A.original.comp smooth_gap.contDiffAt
  rw [A.normalized] at h
  have he : gap ∘ state e R =ᶠ[cocompact E] R.N ∘ e.chart.symm :=
    (far_target e).mono fun _ hy => gap_state hy
  exact h.congr he

lemma form : Falloff (shiftForm e.toSmoothCoordinateChart R) (euclidean E v) := by
  have h := A.original.comp (smooth_ratio (by rw [A.normalized]; norm_num))
  have he : ratio ∘ state e R =ᶠ[cocompact E] shiftForm e.toSmoothCoordinateChart R := by
    filter_upwards [far_target e] with z hz
    rw [Function.comp_apply,ratio,gap_state hz]
    rfl
  have h₁ : ratio (euclidean E,u,v) = euclidean E v := by
    rw [ratio,A.normalized,inv_one,one_smul]
  rw [h₁] at h
  exact h.congr he

end StationaryEnd
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
