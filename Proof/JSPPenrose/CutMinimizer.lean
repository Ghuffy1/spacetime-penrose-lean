import JSPPenrose.CutTotal
import JSPPenrose.CutCompare

/-! Local convergence of scalar cuts and optimality under intrinsic comparisons. -/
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

def flag (E : Set X) := E.indicator (fun _ => (1:ℝ))

structure Approaches (d : SmoothInitialData X) (E : Set X) (F : ℕ → X → ℝ) : Prop where
  meas : MeasurableSet E
  adm : ∀ i, Admissible (F i)
  converge : LocalL1 d E F
  cost : Tendsto (fun n => total d (F n)) atTop (𝓝 d.minimumSmoothEnclosingArea)

def Minimizer (d : SmoothInitialData X) (E : Set X) : Prop :=
  ∃ F, Approaches d E F

lemma Minimizer.optimal [SecondCountableTopology X] (h : Minimizer d E) :
    Optimal d E := by
  obtain ⟨F,h⟩ := h
  exact ⟨h.meas,F,fun n => total d (F n) - d.minimumSmoothEnclosingArea,
    fun n => (h.adm n).unit,h.converge,
    by simpa using h.cost.sub_const d.minimumSmoothEnclosingArea,
    fun n => (h.adm n).comparison d⟩

variable {D : SmoothInitialData X}

lemma int_error (D : SmoothInitialData X) (hK : IsCompact K) (hE : MeasurableSet E)
    (hf : C∞ f) : IntegrableOn (fun x => |f x - flag E x|) K D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have h : IntegrableOn (flag E) K D.volume :=
    (integrableOn_const (C:=(1:ℝ)) (μ:=D.volume) hK.measure_lt_top.ne).indicator hE
  exact ((hf.continuous.continuousOn.integrableOn_compact hK).sub h).abs

lemma local_limit (hE : Approaches d E F) (hG : Approaches d G Q)
    (ht : Tendsto κ atTop (𝓝 0)) {L : ℕ → X → ℝ}
    (hH : MeasurableSet H) (hL : ∀ n, C∞ (L n))
    (he : ∀ n y, |L n y - flag H y| ≤
      |F n y - flag E y| + |Q n y - flag G y| + κ n) :
    LocalL1 d H L := by
  intro K hK
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  have hx : Tendsto (fun n => ∫ _ in K, κ n ∂d.volume) atTop (𝓝 0) := by
    simp only [setIntegral_const]
    simpa using ht.const_smul (d.volume.real K)
  have hg := ((hE.converge K hK).add (hG.converge K hK)).add hx
  rw [zero_add,zero_add] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun n => integral_nonneg (fun _ => abs_nonneg _)) ?_
  intro n
  have ha := int_error d hK hE.meas (hE.adm n).unit.1
  have hb := int_error d hK hG.meas (hG.adm n).unit.1
  have hc : IntegrableOn (fun _ => κ n) K d.volume := integrableOn_const hK.measure_lt_top.ne
  have h := integral_mono (int_error d hK hH (hL n)) ((ha.add hb).add hc) (he n)
  rw [integral_add' (ha.add hb) hc,integral_add' ha hb] at h
  exact h

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
