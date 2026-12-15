import JSPPenrose.CompactLinearCorrection
import JSPPenrose.EuclideanAnnulus

/-! Uniform annular correction with two independent scales. The C¹ size of the sources controls the corrections. Only the ten affine and Killing moments control the remaining error. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {K : Set E} {F : T → Source} {g : Source}

variable {V : T → I → Source}

def MomentSize (b : T → ℝ) (F : T → Source) (V : T → I → Source) : Prop :=
  Size b (fun r => (F r).total) ∧ (∀ i, Size b (fun r => (F r).moment i)) ∧
  (∀ i, Size b (fun r => (V r i).total)) ∧
  ∀ i j, Size b (fun r => rotation (V r) i j)

theorem annular_linear_correction {a d : ℝ} (ha : 0 ≤ a) (hd : a < d)
    (hk : IsCompact K) (hs : K ⊆ shell a d)
    (hF : ∀ r, tsupport (F r).fn ⊆ K) (hV : ∀ r i, tsupport (V r i).fn ⊆ K)
    (hf : Jet B 1 (fun r => (F r).fn)) (hv : ∀ i, Jet B 1 (fun r => (V r i).fn))
    {b : T → ℝ} (hm : MomentSize b F V) :
    ∃ H J : T → Field, Correction (shell a d) B 2 H ∧ Correction (shell a d) B 1 J ∧
      (∀ n, Jet b n (fun r x => F r x - linearScalar (H r) x)) ∧
      ∀ i n, Jet b n (fun r x => V r i x - linearMomentum (J r) i x) := by
  obtain ⟨g,_,hg,hr⟩ := compact_reduction (open_shell a d) (connected_shell ha hd) B
  obtain ⟨H,hH,he⟩ := (hr K hk hs).scalar hF hf
  obtain ⟨J,hJ,hj⟩ := (hr K hk hs).vector hg hk hV hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm
  refine ⟨H,J,hH,hJ,?_,?_⟩
  · intro n
    apply (Source.residual_jet g h₁ h₂ n).congr
    intro r x
    rw [he,sub_sub_cancel]
  · intro i n
    apply (vector_residual_jet g h₃ h₄ i n).congr
    intro r x
    rw [hj,sub_sub_cancel]

theorem zero_size {u : T → E → ℝ} (h : Estimate (fun _ => 0) u)
    (r : T) (x : E) : u r x = 0 := by
  obtain ⟨C,_,hc⟩ := h
  simpa using hc r x

theorem exact_annular_correction {a d : ℝ} (ha : 0 ≤ a) (hd : a < d)
    (hk : IsCompact K) (hs : K ⊆ shell a d)
    (hF : ∀ r, tsupport (F r).fn ⊆ K) (hV : ∀ r i, tsupport (V r i).fn ⊆ K)
    (hf : Jet B 1 (fun r => (F r).fn)) (hv : ∀ i, Jet B 1 (fun r => (V r i).fn))
    (hm : ∀ r, (F r).total = 0) (hn : ∀ r i, (F r).moment i = 0)
    (ht : ∀ r i, (V r i).total = 0)
    (hr : ∀ r i j, (V r i).moment j = (V r j).moment i) :
    ∃ H J : T → Field, Correction (shell a d) B 2 H ∧ Correction (shell a d) B 1 J ∧
      (∀ r, linearScalar (H r) = (F r).fn) ∧
      ∀ r i, linearMomentum (J r) i = (V r i).fn := by
  have hz : ∀ u : T → ℝ, (∀ r, u r = 0) → Size (fun _ => 0) u :=
    fun _ h => Estimate.zero.congr fun r _ => (h r).symm
  have hh : MomentSize (fun _ => 0) F V :=
    ⟨hz _ hm,fun i => hz _ (fun r => hn r i),fun i => hz _ (fun r => ht r i),
      fun i j => hz _ (fun r => by simp [rotation,hr r i j])⟩
  obtain ⟨H,J,hH,hJ,he,hj⟩ := annular_linear_correction ha hd hk hs hF hV hf hv hh
  exact ⟨H,J,hH,hJ,fun r => funext fun x =>
    (sub_eq_zero.mp (zero_size (he 0).bound r x)).symm,
    fun r i => funext fun x => (sub_eq_zero.mp (zero_size (hj i 0).bound r x)).symm⟩

end JSPPenrose.RestCorrection
