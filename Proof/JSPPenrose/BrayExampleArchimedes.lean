import JSPPenrose.LocalImmersionArea
import JSPPenrose.LocalMeasureComparison
import JSPPenrose.ADMFlux

/-! The area of an injective equal-area parametrization and the
Archimedean cylinder chart on the Euclidean unit sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

namespace Archimedes

theorem chart_area {f : W → V} {S : Set W} (ho : IsOpen S)
    (hs : ∀ x ∈ S, ContDiffAt ℝ 1 f x) (hi : InjOn f S)
    (hj : ∀ x ∈ S, (fderiv ℝ f x).toLinearMap.normDet = 1) :
    GeometricMeasure.ofDimension 2 V (f '' S) = volume S := by
  let : PolishSpace S := ho.polishSpace
  let e : S → V := fun x => f x
  have hc : Continuous e :=
    continuousOn_iff_continuous_domRestrict.mp (fun x hx => (hs x hx).continuousAt.continuousWithinAt)
  have he : MeasurableEmbedding e := hc.measurableEmbedding hi.injective
  let μ := Measure.map (Subtype.val : S → W) ((GeometricMeasure.ofDimension 2 V).comap e)
  have hμ (T : Set W) (hm : MeasurableSet T) (ht : T ⊆ S) :
      μ T = GeometricMeasure.ofDimension 2 V (f '' T) := by
    unfold μ
    rw [Measure.map_apply measurable_subtype_coe hm, he.comap_apply]
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,ht hx⟩,hx,rfl⟩
  rw [← hμ S ho.measurableSet Subset.rfl]
  apply GeometricMeasure.measure_eq_of_locally_arbitrarily_close μ volume ho.measurableSet
    (HereditarilyLindelofSpace.isLindelof _) 2
  intro a ha x hx
  have hv : Function.Injective (fderiv ℝ f x) := by
    apply ((fderiv ℝ f x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
    rw [hj x hx]
    exact one_ne_zero
  obtain ⟨U,hu,hb⟩ := GeometricMeasure.exists_area_comparison_of_contDiffAt (hs x hx) hv ha
  refine ⟨U ∩ S,inter_mem hu (ho.mem_nhds hx),?_⟩
  intro T hm ht
  rw [hμ T hm (ht.trans inter_subset_right)]
  simpa only [finrank_euclideanSpace_fin,hj x hx,ENNReal.ofReal_one,one_mul] using
    hb T (ht.trans inter_subset_left)

def strip : Set W := {y | y 0 ∈ Ioo (-Real.pi) Real.pi ∧ y 1 ∈ Ioo (-1:ℝ) 1}

theorem strip_open : IsOpen strip :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 1).continuous)

theorem strip_volume : volume strip = ENNReal.ofReal (4 * Real.pi) := by
  let a : Fin 2 → ℝ := ![-Real.pi,-1]
  let b : Fin 2 → ℝ := ![Real.pi,1]
  let T := Set.pi univ (fun i => Ioo (a i) (b i))
  have he : strip = (WithLp.ofLp : W → Fin 2 → ℝ) ⁻¹' T := by
    ext p
    simp [mem_preimage,T,Fin.forall_fin_two,strip,a,b]
  have ho : IsOpen T := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  rw [he,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage ho.measurableSet.nullMeasurableSet]
  unfold T
  rw [Real.volume_pi_Ioo,Fin.prod_univ_two]
  change ENNReal.ofReal (Real.pi - -Real.pi) * ENNReal.ofReal (1 - -1) = _
  rw [← ENNReal.ofReal_mul (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)]
  congr 1
  ring

def width (x : W) := Real.sqrt (1 - x 1 ^ 2)

def chart (x : W) : V :=
  WithLp.toLp 2 ![width x * Real.cos (x 0), width x * Real.sin (x 0), x 1]

theorem width_aux {x : W} (hx : x ∈ strip) : 0 < 1 - x 1 ^ 2 := by
  nlinarith only [mul_pos (sub_pos.mpr hx.2.2) (sub_pos.mpr hx.2.1)]

theorem width_pos {x : W} (hx : x ∈ strip) : 0 < width x :=
  Real.sqrt_pos.mpr (width_aux hx)

theorem width_sq {x : W} (hx : x ∈ strip) : width x ^ 2 = 1 - x 1 ^ 2 :=
  Real.sq_sqrt (width_aux hx).le

theorem chart_norm {x : W} (hx : x ∈ strip) : ‖chart x‖ = 1 := by
  have he : ‖chart x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs]
    change (width x * Real.cos (x 0))^2 + (width x * Real.sin (x 0))^2 + (x 1)^2 = 1
    rw [mul_pow,mul_pow,← mul_add,add_comm (Real.cos _ ^ 2),Real.sin_sq_add_cos_sq,width_sq hx]
    ring
  nlinarith only [he,norm_nonneg (chart x)]

theorem chart_smooth {x : W} (hx : x ∈ strip) : ContDiffAt ℝ 1 chart x := by
  have h (i : Fin 2) : ContDiffAt ℝ 1 (fun y : W => y i) x :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.contDiffAt
  have hw : ContDiffAt ℝ 1 width x :=
    (contDiffAt_const.sub ((h 1).pow 2)).sqrt (width_aux hx).ne'
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact hw.mul (h 0).cos
  · exact hw.mul (h 0).sin
  · exact h 1

theorem chart_injective : InjOn chart strip := by
  intro x hx y hy hxy
  have he (i : Fin 3) := congrArg (fun z : V => z i) hxy
  have hz : x 1 = y 1 := he 2
  have hw : width x = width y := by simp only [width,hz]
  have hc : Real.cos (x 0) = Real.cos (y 0) := by
    have h : width x * Real.cos (x 0) = width y * Real.cos (y 0) := he 0
    rw [hw] at h
    exact mul_left_cancel₀ (width_pos hy).ne' h
  have hs : Real.sin (x 0) = Real.sin (y 0) := by
    have h : width x * Real.sin (x 0) = width y * Real.sin (y 0) := he 1
    rw [hw] at h
    exact mul_left_cancel₀ (width_pos hy).ne' h
  have hcos : Real.cos (x 0 - y 0) = 1 := by
    rw [Real.cos_sub,hc,hs,← sq,← sq,add_comm,Real.sin_sq_add_cos_sq]
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp hcos
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with hl|he'|hr
    · have h₁ : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2 * Real.pi by positivity)
      linarith only [h₂,hn,hx.1.1,hy.1.2]
    · exact he'
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [h₂,hn,hx.1.2,hy.1.1]
  rw [hn0,Int.cast_zero,zero_mul] at hn
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hn.symm
  exact hz

end Archimedes

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
