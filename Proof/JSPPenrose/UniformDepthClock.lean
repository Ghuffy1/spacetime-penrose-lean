import JSPPenrose.CollarVariableTranslation

/-! One smooth change of normal coordinate sends every negative terminal depth to minus one. It remains a translation across each terminal point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
variable {c : ℝ} {w : S → ℝ}


structure DepthClock (d : S → ℝ) where
  smooth : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ d
  positive : ∀ z, 0 < d z
  small : ∀ z, d z < 1
  c : ℝ
  width : 0 < c
  near : ∀ z, c < d z

namespace DepthClock
variable {d : S → ℝ}

theorem exists_of_compact [CompactSpace S] (hd : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ d)
    (hp : ∀ z, 0 < d z) (hs : ∀ z, d z < 1) : Nonempty (DepthClock d) := by
  cases isEmpty_or_nonempty S with
  | inl h => exact ⟨⟨hd,hp,hs,1,zero_lt_one,fun z => isEmptyElim z⟩⟩
  | inr h =>
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α:=S))
      hd.continuous.continuousOn
    exact ⟨⟨hd,hp,hs,d z/2,half_pos (hp z),fun y => (half_lt_self (hp z)).trans_le (hz (mem_univ y))⟩⟩

variable (A : DepthClock d) {s t : ℝ} {z : S}

def gap (_A : DepthClock d) (z : S) : ℝ := 1 - d z
theorem gap_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ A.gap := contMDiff_const.sub A.smooth
theorem gap_pos (z : S) : 0 < A.gap z := sub_pos.mpr (A.small z)

def chart : (ℝ × S) ≃ₘ⟮𝓟₃, 𝓟₃⟯ (ℝ × S) := variableShift A.width A.gap_smooth A.gap_pos

theorem monotone (z : S) : StrictMono (fun t => (A.chart (t,z)).1) :=
  variableShift.strict _ _ _ _

theorem room (z : S) : -d z < -A.c * A.gap z := by
  unfold gap
  nlinarith only [A.width,A.near z,A.positive z]

theorem inner (ht : t ≤ -d z) :
    A.chart (t,z) = (t+d z-1,z) := by
  rw [chart,variableShift.inner A.width A.gap_smooth A.gap_pos (ht.trans (A.room z).le)]
  unfold gap
  congr 1
  ring

theorem outer (z : S) (ht : 0 ≤ t) : A.chart (t,z) = (t,z) :=
  variableShift.outer _ _ _ ((mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos A.width).le) (A.gap_pos z).le).trans ht)

theorem terminal (z : S) : A.chart (-d z,z) = (-1,z) := by
  rw [A.inner le_rfl,neg_add_cancel,zero_sub]

theorem inv_inner (z : S) (ht : t ≤ -1) :
    A.chart.symm (t,z) = (t+1-d z,z) := by
  have hu : t + A.gap z ≤ -A.c * A.gap z :=
    (show t + A.gap z ≤ -d z by unfold gap; linarith).trans (A.room z).le
  rw [chart,variableShift.inv_inner A.width A.gap_smooth A.gap_pos hu]
  unfold gap
  congr 1
  ring

theorem inv_outer (z : S) (ht : 0 ≤ t) : A.chart.symm (t,z) = (t,z) :=
  variableShift.inv_outer _ _ _ ((mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos A.width).le) (A.gap_pos z).le).trans ht)

theorem inv_outer_near (z : S) (ht : 0 ≤ t) :
    (A.chart.symm : ℝ × S → ℝ × S) =ᶠ[𝓝 (t,z)] id := by
  have hn : Continuous (fun x : ℝ × S => -(A.c/2) * A.gap x.2) :=
    continuous_const.mul (A.gap_smooth.continuous.comp continuous_snd)
  have hh : -(A.c/2) * A.gap z < t :=
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos A.width)) (A.gap_pos z)).trans_le ht
  filter_upwards [(hn.continuousAt (x:=(t,z))).eventually_lt continuous_fst.continuousAt hh] with x hx
  exact variableShift.inv_outer A.width A.gap_smooth A.gap_pos (le_of_lt hx)

theorem inv_inner_near (z : S) (ht : t ≤ -1) :
    (A.chart.symm : ℝ × S → ℝ × S) =ᶠ[𝓝 (t,z)] fun x => (x.1+1-d x.2,x.2) := by
  have h : Continuous (fun x : ℝ × S => x.1 + A.gap x.2) :=
    continuous_fst.add (A.gap_smooth.continuous.comp continuous_snd)
  have g : Continuous (fun x : ℝ × S => -A.c * A.gap x.2) :=
    continuous_const.mul (A.gap_smooth.continuous.comp continuous_snd)
  have hh : t+A.gap z < -A.c * A.gap z :=
    lt_of_le_of_lt (by unfold gap; linarith : t + A.gap z ≤ -d z) (A.room z)
  filter_upwards [(h.continuousAt (x:=(t,z))).eventually_lt g.continuousAt hh] with x hx
  change A.chart.symm (x.1,x.2) = _
  rw [chart,variableShift.inv_inner A.width A.gap_smooth A.gap_pos
    (show x.1 + A.gap x.2 ≤ -A.c * A.gap x.2 from le_of_lt hx)]
  unfold gap
  congr 1
  ring

end DepthClock

end JSPPenrose.FixedProfileJet.ExhaustionData
