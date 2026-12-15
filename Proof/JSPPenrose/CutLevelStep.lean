import JSPPenrose.CutJointFlux

/-! Smooth one-sided approximations to arbitrary smooth local sublevels and their exact directional identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


namespace Level

def sub (g : X → ℝ) := {x | g x ≤ 0}

def step (g : X → ℝ) (n : ℕ) := down (1 / ((n:ℝ)+1)) ∘ g

section
omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X]
lemma unit (hg : C∞ g) (n : ℕ) : SmoothUnit (step g n) :=
  ⟨(down_smooth _).contMDiff.comp hg,fun _ => down_value _ _⟩

lemma meas (hg : C∞ g) : MeasurableSet (sub g) :=
  (isClosed_le hg.continuous continuous_const).measurableSet

lemma value (g : X → ℝ) (x : X) :
    Tendsto (fun n => step g n x) atTop (𝓝 (flag (sub g) x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : g x ≤ 0
  · refine Eventually.of_forall fun n => ?_
    rw [flag,indicator_of_mem (show x ∈ sub g from hx)]
    exact (down_left (by positivity : 0 < 1 / ((n:ℝ)+1)) hx).symm
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds (lt_of_not_ge hx))] with n hn
  rw [flag,indicator_of_notMem (show x ∉ sub g from hx)]
  exact (down_right (by positivity : 0 < 1 / ((n:ℝ)+1)) hn.le).symm

end

lemma near_sub (D : SmoothInitialData X) (hg : C∞ g) : Near D (sub g) (step g) atTop :=
  localL1_of_ae (fun n => (unit hg n).1.continuous.measurable) (fun n => (unit hg n).2)
    (meas hg) (Eventually.of_forall (value g))

lemma probe (D : SmoothInitialData X) (hg : C∞ g) (hv : Continuous v) (hc : HasCompactSupport v) :
    Tendsto (fun n => ∫ x, v x * step g n x ∂D.volume) atTop
      (𝓝 (∫ x in sub g, v x ∂D.volume)) := by
  have h := weighted_L1 D (f:=flag (sub g)) (H:=step g)
    (fun K hk => integrable_flag D hk (meas hg))
    (fun n K hk => D.continuous_integrableOn_compact (unit hg n).1.continuous hk)
    (near_sub D hg) hv hc
  have he : (∫ x, v x * flag (sub g) x ∂D.volume) = ∫ x in sub g, v x ∂D.volume := by
    rw [← integral_indicator (meas hg)]
    exact integral_congr_ae (Eventually.of_forall fun x => by by_cases hx : x ∈ sub g <;> simp [flag,hx])
  rwa [he] at h

lemma direction (D : SmoothInitialData X) (hg : C∞ g) (n : ℕ) (x : X) :
    ∂₃ (step g n) x (D.gradient g x) = -(speed D g x * speed D (step g n) x) := by
  unfold speed step
  rw [← D.gradient_pairing,D.gradient_smooth_scalar_comp (down_smooth _) hg,
    map_smul,_root_.smul_apply,smul_eq_mul,← D.tangentNorm_sq,D.tangentNorm_smul,
    abs_of_nonpos (down_mono (by positivity)).deriv_nonpos]
  ring

end Level
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
