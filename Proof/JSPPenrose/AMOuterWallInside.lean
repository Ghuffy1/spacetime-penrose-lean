import JSPPenrose.AMOuterWallCost
import JSPPenrose.AMOuterWallTruncate

/-! Near an exposed component the phase on the filled side admits trials vanishing at the obstacle. -/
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

theorem Window.small (h : Window z R u K) (e : AsymptoticEnd M) (ha : Bounds D z R A)
    (hf : Approaches D E G) (hv : Vanishing z R E)
    (n : ℕ) (he : 0 < ε) :
    ∃ t ∈ Ioo (0:ℝ) ε, ∃ i ≥ n, ∀ η : M → ℝ, SmoothUnit η → HasCompactSupport η →
      tsupport η ⊆ interior K →
      (∫ x, η x * (G i x * speed D (fade u t) x) ∂D.volume) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := h.height.bound D h.compact
  have hA := ha.pos
  let α := ε / (C * (1 + 2*A))
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨δ,hδ,hv⟩ := hv α hα
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min he (half_pos hδ))
  have htδ : 2*t < δ := by linarith [(lt_min_iff.mp ht').2]
  have hb := (h.volume e ha hf.meas (2*t)).trans (mul_le_mul_of_nonneg_left
    (hv _ (by positivity) htδ) hA.le)
  obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop n).and
    ((hf.converge _ h.compact).eventually_lt_const (mul_pos hα ht))).exists
  refine ⟨t,⟨ht,(lt_min_iff.mp ht').1⟩,i,hi,?_⟩
  intro η hη _ hs
  apply (h.cost hf.meas (hf.adm i).unit ht hC (fun _ hx => hc _ hx _ ht) hη hs).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hi'.le hb) (div_pos hC ht).le).trans
  apply le_of_eq
  unfold α
  field_simp

theorem Window.trials (h : Window z R u K) (e : AsymptoticEnd M)
    (ha : Bounds D z R A) (hf : Approaches D E G) (hv : Vanishing z R E) :
    ∃ F κ, Trials D E (interior K) F κ := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hh : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose t ht i hi hw using fun n => h.small e ha hf hv n (hp n)
  have hi' : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have ht' : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun n => (ht n).1.le) (fun n => (ht n).2.le)
  have hl := ((hf.cost.comp hi').sub_const D.minimumSmoothEnclosingArea).add (hh.const_mul 2)
  rw [sub_self,mul_zero,add_zero] at hl
  refine ⟨fun n x => fade u (t n) x * G (i n) x,_,hf.meas,
    fun n => smooth_prod (h.height.unit _) (hf.adm _).unit,?_,
    h.height.truncated e hf (fun n => (ht n).1) ht' hi',hl,?_⟩
  · intro n p hp
    filter_upwards [h.height.face (ht n).1 p hp] with x hx
    rw [hx,zero_mul]
  intro n
  exact damp_fills e D (hf.adm (i n)) (h.height.unit _) (h.height.face (ht n).1) (hw n)

theorem inside_trials (e : AsymptoticEnd M) (hm : Minimizer D E)
    (hz : ZeroTrace D E) {σ : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    (hb : MarginalBoundary D σ) (z : BoundaryPoint M)
    (hp : z.val ∈ phase D Eᶜ) :
    ∃ S ∈ 𝓝 z.val, IsOpen S ∧ ∃ G κ, Trials D E S G κ := by
  obtain ⟨R,hR,hsub⟩ := patch_near z (exposed_near e hm hz hb hp z.property)
  obtain ⟨A,ha⟩ := hR.bounds D
  obtain ⟨u,K,hk⟩ := window_exists e D hR
  have hv := zero_trace ha e hm (fun p h => hsub h)
  exact ⟨interior K,isOpen_interior.mem_nhds hk.center,isOpen_interior,
    hk.trials e ha hm.choose_spec hv⟩

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
