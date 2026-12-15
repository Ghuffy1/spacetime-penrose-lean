import JSPPenrose.AMOuterWallPatch
import JSPPenrose.AMOuterHopfSupport

/-! One-sided minimizing approximations with zero trace on the physical boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

structure Trials (D : SmoothInitialData M) (E S : Set M) (G : ℕ → M → ℝ) (κ : ℕ → ℝ) : Prop where
  meas : MeasurableSet E
  unit : ∀ n, SmoothUnit (G n)
  zero : ∀ n, ∀ p ∈ (𝓡∂ 3).boundary M, G n =ᶠ[𝓝 p] fun _ => 0
  limit : LocalL1 D E G
  small : Tendsto κ atTop (𝓝 0)
  fills : ∀ n, FillsIn D S (fun y => 1-G n y) (κ n)

theorem smooth_compl (hf : SmoothUnit f) : SmoothUnit (fun y => 1-f y) := by
  refine ⟨contMDiff_const.sub hf.1,?_⟩
  exact fun y => ⟨sub_nonneg.mpr (hf.2 y).2,sub_le_self _ (hf.2 y).1⟩

theorem smooth_prod (hf : SmoothUnit f) (hg : SmoothUnit g) : SmoothUnit (fun y => f y * g y) :=
  ⟨hf.1.mul hg.1,fun y => ⟨mul_nonneg (hf.2 y).1 (hg.2 y).1,
    (mul_le_of_le_one_right (hf.2 y).1 (hg.2 y).2).trans (hf.2 y).2⟩⟩

theorem exterior_trials (e : AsymptoticEnd M) (h : Minimizer D E) :
    ∃ G κ, Trials D Eᶜ univ G κ := by
  obtain ⟨F,hf⟩ := h
  have ht := hf.cost.sub_const D.minimumSmoothEnclosingArea
  rw [sub_self] at ht
  refine ⟨fun n y => 1-F n y,_,hf.meas.compl,fun n => smooth_compl (hf.adm n).unit,?_,
    local_compl hf.converge,ht,?_⟩
  · intro n p hp
    filter_upwards [(hf.adm n).face p hp] with y hy
    rw [hy,sub_self]
  intro n
  simpa only [sub_sub_cancel] using obstacle_fill e D (hf.adm n)

theorem Trials.edge [SigmaCompactSpace M] (h : Trials D E S G κ) (ho : IsOpen S) :
    EdgeBarrier D (phase D E) S :=
  (gain_nonpositive h.meas (local_cancel h.limit) h.small h.fills).edge h.meas ho

theorem speed_product (D : SmoothInitialData M) (hf : SmoothUnit f) (hg : SmoothUnit g) (x : M) :
    speed D (fun y => f y * g y) x ≤ f x * speed D g x + g x * speed D f x := by
  rw [speed,D.gradient_mul _ _ _ (hf.1.mdifferentiable (by simp) x) (hg.1.mdifferentiable (by simp) x)]
  apply (Robinson.Cuts.triangle D _ _ _).trans
  rw [D.tangentNorm_smul,D.tangentNorm_smul,abs_of_nonneg (hf.2 x).1,abs_of_nonneg (hg.2 x).1]
  exact le_rfl

theorem Trials.bound (h : Trials D E S G κ) (hf : SmoothUnit f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ S) (n : ℕ) :
    (∫ x, speed D (fun y => f y * G n y) x ∂D.volume) ≤
      2 * (∫ x, speed D f x * G n x ∂D.volume) + κ n := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have ht := (h.fills n).fill f hf hc hs
  simp only [one_minus_speed D (h.unit n).1,sub_sub_cancel] at ht
  have ha : Integrable (fun x => f x * speed D (G n) x) D.volume :=
    (hf.1.continuous.mul (speed_cont D (h.unit n).1)).integrable_of_hasCompactSupport hc.mul_right
  have hb : Integrable (fun x => G n x * speed D f x) D.volume :=
    mul_speed D hf.1 hc (h.unit n).1.continuous
  have hm := integral_mono (int_speed D (smooth_prod hf (h.unit n)).1 hc.mul_right) (ha.add hb)
    (speed_product D hf (h.unit n))
  rw [integral_add' ha hb] at hm
  rw [show (fun x => speed D f x * G n x) = fun x => G n x * speed D f x from funext fun x => mul_comm _ _]
  linarith only [hm,ht]

theorem tendsto_weight (D : SmoothInitialData M) (hE : MeasurableSet E)
    (hg : ∀ n, SmoothUnit (G n)) (hl : LocalL1 D E G) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, f x * G n x ∂D.volume) atTop (𝓝 (∫ x in E, f x ∂D.volume)) := by
  have ht := weighted_L1 D (f:=flag E) (H:=G) (fun _ hK => integrable_flag D hK hE)
    (fun n _ hK => D.continuous_integrableOn_compact (hg n).1.continuous hK) hl hf hc
  rwa [show (∫ x, f x * flag E x ∂D.volume) = ∫ x in E, f x ∂D.volume by
    rw [← integral_indicator hE]
    exact integral_congr_ae (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [flag,hx])] at ht

theorem unit_square (hf : SmoothUnit f) : SmoothUnit (fun x => f x ^ 2) := by
  simpa only [sq] using smooth_prod hf hf

theorem Trials.square (h : Trials D E S G κ) : LocalL1 D E (fun n x => G n x ^ 2) := by
  intro K hK
  have ht := (h.limit K hK).const_mul 2
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg fun _ => abs_nonneg _) ?_
  intro n
  have hi := D.continuous_integrableOn_compact (h.unit n).1.continuous hK
  have hj := D.continuous_integrableOn_compact (unit_square (h.unit n)).1.continuous hK
  have he := integrable_flag D hK h.meas
  dsimp only
  rw [← integral_const_mul]
  apply integral_mono ((hj.sub he).abs) (((hi.sub he).abs).const_mul 2)
  intro x
  change |G n x ^ 2 - mark E x| ≤ 2 * |G n x - mark E x|
  have hs := (h.unit n).2 x
  rcases mark_binary E x with hx|hx
  · rw [hx,sub_zero,sub_zero,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hs.1]
    nlinarith [hs.1,hs.2]
  rw [hx,abs_of_nonpos (sub_nonpos.mpr (show G n x ^ 2 ≤ 1 from (unit_square (h.unit n)).2 x |>.2)),
    abs_of_nonpos (sub_nonpos.mpr hs.2)]
  nlinarith [sq_nonneg (1-G n x)]

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
