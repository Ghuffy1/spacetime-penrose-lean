import JSPPenrose.AMOuterWallCutoff

/-! The relative estimate gives an isoperimetric growth inequality in boundary coordinates. -/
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

def mass (U : Set V) (x : V) (r : ℝ) := (dV).real (U ∩ closedBall x r)

theorem view_inter (z : BoundaryPoint M) (R : ℝ) (E : Set M) :
    (ext z).symm '' view z R E = E ∩ (ext z).symm '' disk z R := by
  ext y
  exact ⟨by rintro ⟨x,⟨hx,he⟩,rfl⟩; exact ⟨he,x,hx,rfl⟩,
    by rintro ⟨hy,x,hx,rfl⟩; exact ⟨x,⟨hx,hy⟩,rfl⟩⟩

theorem Patch.integral_view (h : Patch z R) (e : AsymptoticEnd M) (D : SmoothInitialData M)
    (hE : MeasurableSet E) (hf : Inner z R (tsupport f)) :
    (∫ y in (ext z).symm '' view z R E, f y ∂D.volume) = ∫ y in E, f y ∂D.volume := by
  rw [view_inter,← Measure.restrict_restrict hE,← integral_indicator hE,← integral_indicator hE]
  apply h.integral_all e D
  intro y hy hh
  by_cases he : y ∈ E
  · rw [indicator_of_mem he] at hh
    exact hf y (subset_closure hh) hy
  exact (hh (indicator_of_notMem he _)).elim

theorem Test.lower (h : Bounds D z R A) (hE : MeasurableSet E) (ht : Test z R x r s B f) :
    mass (view z R E) x r ≤ A * ∫ y in E, f y ^ 2 ∂D.volume := by
  let U := view z R E ∩ closedBall x r
  have hu : MeasurableSet U := (view_meas h.patch hE).inter measurableSet_closedBall
  have hs : U ⊆ disk z R := inter_subset_left.trans inter_subset_left
  have hm : (ext z).symm '' U ⊆ E := image_subset_iff.mpr (inter_subset_left.trans inter_subset_right)
  apply (h.volume_comparison hu hs).2.trans
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  have he : D.volume.real ((ext z).symm '' U) =
      ∫ y in (ext z).symm '' U, f y ^ 2 ∂D.volume := by
    rw [← setIntegral_one_eq_measureReal]
    apply setIntegral_congr_fun (h.patch.image_meas hu hs)
    rintro _ ⟨y,hy,rfl⟩
    dsimp only
    rw [ht.one y ⟨hy.1.1,hy.2⟩,one_pow]
  have hi : Integrable (fun x => f x ^ 2) D.volume := by
    let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
    exact (unit_square ht.unit).1.continuous.integrable_of_hasCompactSupport
      (ht.compact.comp_left (g:=fun v : ℝ => v ^ 2) (by simp))
  rw [he]
  exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hm)

theorem Test.upper (h : Bounds D z R A) (e : AsymptoticEnd M)
    (hE : MeasurableSet E) (ht : Test z R x r s B f) :
    (∫ y in E, speed D f y ∂D.volume) ≤ A ^ 2 * (mass (view z R E) x s * (B / (s-r))) := by
  have hm := view_meas h.patch hE
  have hs : view z R E ⊆ disk z R := inter_subset_left
  have hi : Inner z R (tsupport (speed D f)) := by
    suffices tsupport (speed D f) ⊆ tsupport f from fun y hy => ht.inner y (this hy)
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    exact by_contra fun hn => hy (speed_zero D (notMem_tsupport_iff_eventuallyEq.mp hn))
  rw [← h.patch.integral_view e D hE hi]
  apply (h.grad_comparison ht.unit.1 hm hs).2.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he : (∫ y in view z R E, grad z f y) = ∫ y in view z R E ∩ closedBall x s, grad z f y := by
    rw [inter_comm,← Measure.restrict_restrict measurableSet_closedBall]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem hm] with y hy hn using ht.off y hy.1 hn
  rw [he]
  have hfin : dV (view z R E ∩ closedBall x s) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top
  letI : Fact (dV (view z R E ∩ closedBall x s) < ⊤) := ⟨hfin⟩
  have hu := setIntegral_mono_on ((h.int_grad ht.unit.1).mono_set (inter_subset_left.trans hs))
    (integrableOn_const hfin.ne) (hm.inter measurableSet_closedBall)
    (fun y hy => ht.bound y hy.1.1)
  rwa [setIntegral_const,smul_eq_mul] at hu

theorem Bounds.growth (h : Bounds D z R A) (e : AsymptoticEnd M)
    (ht : Trials D E S G κ) (hs : region z R ⊆ S) :
    ∃ C > (0:ℝ), ∀ (x : V) (r s : ℝ), 0 ≤ r → r < s → closedBall x s ⊆ ball (base z) R →
      mass (view z R E) x r ^ 2 * (s-r)^3 ≤ C * mass (view z R E) x s ^ 3 := by
  obtain ⟨B,hB,hb⟩ := h.patch.cutoff
  obtain ⟨C,hC,hc⟩ := h.relative ht
  have hA := h.pos
  refine ⟨A^2*C*(A^2*B)^3,by positivity,?_⟩
  intro x r s hr hs' hi
  obtain ⟨f,hf⟩ := hb x r s hr hs' hi
  have hl := pow_le_pow_left₀ (show 0 ≤ mass (view z R E) x r from measureReal_nonneg)
    (hf.lower h ht.meas) 2
  have hu := pow_le_pow_left₀ (integral_nonneg fun _ => speed_nonneg D f _)
    (hf.upper h e ht.meas) 3
  rw [mul_pow] at hl
  have hj := hc f hf.unit hf.compact (hf.inside.trans hs) hf.inner
  have hp := hl.trans (mul_le_mul_of_nonneg_left
    (hj.trans (mul_le_mul_of_nonneg_left hu hC.le)) (sq_nonneg A))
  have hd : 0 < s-r := sub_pos.mpr hs'
  apply (mul_le_mul_of_nonneg_right hp (pow_nonneg hd.le 3)).trans
  apply le_of_eq
  field_simp

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
