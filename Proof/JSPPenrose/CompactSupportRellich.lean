/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in third_party/elliptic-pde/LICENSE.

The translation lemmas below adapt Spectrum/RellichW12.lean and
Analysis/EuclideanFunctionalNorm.lean from EllipticPDE commit
c47acceaf985f59e1cf3257ffea077a73ea99dae. The compact-operator consequence
uses the existing Frechet-Kolmogorov theorem with actual weak derivatives.
-/

module

public import EllipticPdes.Embedding.GagliardoNirenberg
public import EllipticPdes.Analysis.FrechetKolmogorov
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactSupportRellich

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal ENNReal Convolution Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Analysis

variable {d : ℕ}

theorem norm_sq_clm_eq_sum_apply_single (operator : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖operator‖ ^ 2 = ∑ i, (operator (EuclideanSpace.single i 1)) ^ 2 := by
  let value := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm operator
  have hnorm : ‖operator‖ = ‖value‖ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.norm_map operator).symm
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) value = operator :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply operator
  have happly (i : Fin d) : operator (EuclideanSpace.single i 1) = value i := by
    rw [← hdual, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial, one_mul]
  rw [hnorm, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [happly]

theorem norm_toLp_sq_eq_integral_sq {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : MemLp F 2 volume) : ‖hF.toLp F‖ ^ 2 = ∫ x, F x ^ 2 := by
  rw [norm_sq_eq_integral_sq]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

/-- A bound `‖f‖₂ ≤ K X` with `X ≤ ofReal n` gives the real bound `‖f‖₂ ≤ K n`. -/
theorem toReal_eLpNorm_le_of_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} {K : ℝ≥0} {n : ℝ} {X : ℝ≥0∞} (hn : 0 ≤ n) (h : eLpNorm f 2 μ ≤ (K : ℝ≥0∞) * X)
    (hX : X ≤ ENNReal.ofReal n) : (eLpNorm f 2 μ).toReal ≤ K * n := by
  have := h.trans (by gcongr : (K : ℝ≥0∞) * X ≤ K * ENNReal.ofReal n)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

/-- A smooth compactly supported function has square-integrable partial derivatives. -/
theorem memLp_partialD_of_contDiff {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvcs : HasCompactSupport v) (k : Fin d) :
    MemLp (partialD k v) 2 volume := by
  have hc : Continuous (partialD k v) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport (partialD k v) :=
    hvcs.fderiv (𝕜 := ℝ) |>.comp_left (g := fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
      T (EuclideanSpace.single k 1)) (by simp)
  exact hc.memLp_of_hasCompactSupport hcs

/-- **Gradient energy of a mollification.** If the partial derivatives of a smooth compactly
supported `v` are the convolutions of `L²` functions `G k` with a nonnegative mollifier of
integral one, then `∫ ‖∇v‖² ≤ (∑ ‖G k‖_{L²})²`. -/
theorem integral_norm_fderiv_sq_le_of_partialD_eq_convolution
    {v ρ : EuclideanSpace ℝ (Fin d) → ℝ} {G : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvcs : HasCompactSupport v) (hρ0 : 0 ≤ ρ)
    (hρm : AEStronglyMeasurable ρ volume) (hρ1 : ∫ y, ρ y ∂volume = 1)
    (hG : ∀ k, MemLp (G k) 2 volume)
    (hpartial : ∀ k, partialD k v = (G k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ)) :
    ∫ x, ‖fderiv ℝ v x‖ ^ 2 ≤ (∑ k, (eLpNorm (G k) 2 volume).toReal) ^ 2 := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hpt : (fun x => ‖fderiv ℝ v x‖ ^ 2) = fun x => ∑ k, (partialD k v x) ^ 2 := by
    funext x
    rw [norm_sq_clm_eq_sum_apply_single (fderiv ℝ v x)]
    rfl
  rw [hpt, integral_finsetSum Finset.univ
    (fun k _ => (memLp_partialD_of_contDiff hv hvcs k).integrable_sq)]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_)
    (Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => ENNReal.toReal_nonneg)
  have hmemk := memLp_partialD_of_contDiff hv hvcs k
  rw [← norm_toLp_sq_eq_integral_sq hmemk]
  have hle : eLpNorm (partialD k v) 2 volume ≤ eLpNorm (G k) 2 volume := by
    rw [hpartial k]
    have := eLpNorm_convolution_le one_le_two hρ0 hρm hρ1 (h := G k) (by rw [h2]; exact hG k)
    rwa [h2] at this
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Lp.norm_def]
  refine ENNReal.toReal_mono (hG k).eLpNorm_lt_top.ne ?_
  exact (eLpNorm_congr_ae hmemk.coeFn_toLp).trans_le hle

/-- **Translation modulus of a smooth compactly supported class.** If the gradient energy of a
smooth compactly supported `v` is at most `S²`, its class in `L²` moves under translation by `h`
by at most `S ‖h‖`. -/
theorem norm_transL2_sub_le_of_contDiff {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvcs : HasCompactSupport v) (hvmem : MemLp v 2 volume) {S : ℝ}
    (hS : 0 ≤ S) (hgrad : ∫ x, ‖fderiv ℝ v x‖ ^ 2 ≤ S ^ 2) (h : EuclideanSpace ℝ (Fin d)) :
    ‖transL2 h (hvmem.toLp v) - hvmem.toLp v‖ ≤ S * ‖h‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hS (norm_nonneg _))
  rw [norm_sq_transL2_sub]
  have hcomp : ∀ᵐ x ∂volume,
      (hvmem.toLp v : EuclideanSpace ℝ (Fin d) → ℝ) (x + h) = v (x + h) :=
    ((measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae).eventually
      hvmem.coeFn_toLp
  have hae : (fun x => (((hvmem.toLp v : EuclideanSpace ℝ (Fin d) → ℝ) (x + h)
      - (hvmem.toLp v : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2))
      =ᵐ[volume] fun x => (v (x + h) - v x) ^ 2 := by
    filter_upwards [hcomp, hvmem.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [integral_congr_ae hae]
  calc ∫ x, (v (x + h) - v x) ^ 2
      ≤ ‖h‖ ^ 2 * ∫ x, ‖fderiv ℝ v x‖ ^ 2 :=
        EllipticPdes.Analysis.integral_sq_sub_translation_le (hv.of_le (by exact_mod_cast le_top)) hvcs h
    _ ≤ ‖h‖ ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
    _ = (S * ‖h‖) ^ 2 := by ring

/-- **Translation modulus of a whole-space class with a weak gradient.** A compactly supported
class on `ℝᵈ` with an `L²` weak gradient moves under translation by at most the length of the
translation times the sum of the `L²` norms of its gradient components. The class is
mollified, the smooth estimate `integral_sq_sub_translation_le` applies to each mollification,
whose gradient is the mollified weak gradient and is bounded in `L²` by the weak gradient
itself, and the estimate passes to the `L²` limit. -/
theorem transL2_toLp_sub_le_of_hasWeakGradOn_univ {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (hFcs : HasCompactSupport F)
    (hFint : Integrable F volume) (hF : MemLp F 2 volume) (hG : ∀ k, MemLp (G k) 2 volume)
    (hwg : HasWeakGradOn Set.univ F G) (h : EuclideanSpace ℝ (Fin d)) :
    ‖transL2 h (hF.toLp F) - hF.toLp F‖
      ≤ (∑ k, (eLpNorm (G k) 2 volume).toReal) * ‖h‖ := by
  classical
  set L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) with hL
  let φb : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n =>
    { rIn := 1 / (n + 1 : ℝ) / 2
      rOut := 1 / (n + 1 : ℝ)
      rIn_pos := half_pos (by positivity)
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφrOut : Tendsto (fun n => (φb n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφratio : ∀ᶠ n in atTop, (φb n).rOut ≤ 2 * (φb n).rIn :=
    Eventually.of_forall fun n => le_of_eq (by simp [φb]; ring)
  set v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n => F ⋆[L, volume] (φb n).normed volume with hvdef
  have hFli : LocallyIntegrable F volume := hFint.locallyIntegrable
  have hvsmooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) := fun n =>
    (φb n).hasCompactSupport_normed.contDiff_convolution_right (L := L) hFli
      (φb n).contDiff_normed
  have hvcs : ∀ n, HasCompactSupport (v n) := fun n =>
    HasCompactSupport.convolution (L := L) hFcs (φb n).hasCompactSupport_normed
  have hpartial : ∀ (n : ℕ) (k : Fin d),
      partialD k (v n) = (G k ⋆[L, volume] (φb n).normed volume) := fun n k => by
    funext x
    simpa only [indicator_univ] using partialD_convolution_eq_of_hasWeakGradOn
      MeasurableSet.univ hFint.integrableOn hwg (φb n) k (x := x) (subset_univ _)
  have hvmem : ∀ n, MemLp (v n) 2 volume := fun n =>
    (hvsmooth n).continuous.memLp_of_hasCompactSupport (hvcs n)
  -- the mollifications are in `L²` and converge to the class
  have hconv := tendsto_eLpNorm_convolution_sub one_le_two (h := F)
    (by rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]; exact hF) hφrOut hφratio
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hconv
  have htend : Tendsto (fun n => (hvmem n).toLp (v n)) atTop (𝓝 (hF.toLp F)) := by
    rw [tendsto_iff_edist_tendsto_0]
    exact hconv.congr fun n => by rw [Lp.edist_toLp_toLp]
  exact EllipticPdes.Analysis.transL2_sub_le_of_tendsto htend (fun n h => norm_transL2_sub_le_of_contDiff (hvsmooth n)
    (hvcs n) (hvmem n) (Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg)
    (integral_norm_fderiv_sq_le_of_partialD_eq_convolution (hvsmooth n) (hvcs n)
      (fun x => (φb n).nonneg_normed x)
      ((φb n).contDiff_normed : ContDiff ℝ (⊤ : ℕ∞) _).continuous.aestronglyMeasurable
      (φb n).integral_normed hG (hpartial n)) h) h

theorem totallyBounded_of_bounded_weak_H1
    {index : Type*} (family : index → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradient : index → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hvalue : ∀ i, MemLp (family i) 2 volume)
    (hgradient : ∀ i k, MemLp (gradient i k) 2 volume)
    (hweak : ∀ i, HasWeakGradOn univ (family i) (gradient i))
    (hcompact : ∀ i, HasCompactSupport (family i))
    (radius valueBound gradientBound : ℝ)
    (hsupport : ∀ i, tsupport (family i) ⊆ closedBall 0 radius)
    (hvalueBound : ∀ i, ‖(hvalue i).toLp (family i)‖ ≤ valueBound)
    (hgradientBound : ∀ i, ∑ k, ‖(hgradient i k).toLp (gradient i k)‖ ≤ gradientBound) :
    TotallyBounded (range (fun i => (hvalue i).toLp (family i))) := by
  apply EllipticPdes.Analysis.totallyBounded_of_lipschitz_translation
    (R := radius) (M := valueBound) (Λ := gradientBound)
  · rintro _ ⟨i, rfl⟩
    exact hvalueBound i
  · rintro _ ⟨i, rfl⟩
    filter_upwards [(hvalue i).coeFn_toLp] with point hpoint houtside
    rw [hpoint]
    exact image_eq_zero_of_notMem_tsupport fun hmem => houtside (hsupport i hmem)
  · rintro _ ⟨i, rfl⟩ displacement
    have hintegrable : Integrable (family i) volume := by
      have hlocal := (hvalue i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hcompactIntegral := hlocal.integrableOn_isCompact (hcompact i)
      have hindicator : (tsupport (family i)).indicator (family i) = family i := by
        funext point
        by_cases hmem : point ∈ tsupport (family i)
        · exact indicator_of_mem hmem _
        · rw [indicator_of_notMem hmem, image_eq_zero_of_notMem_tsupport hmem]
      simpa only [hindicator] using hcompactIntegral.integrable_indicator (isClosed_tsupport _).measurableSet
    have hmod := transL2_toLp_sub_le_of_hasWeakGradOn_univ
      (hcompact i) hintegrable (hvalue i) (hgradient i) (hweak i) displacement
    apply hmod.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg displacement)
    simpa only [Lp.norm_toLp] using hgradientBound i

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem isCompactOperator_of_fixed_support_weak_H1
    (value : H →L[ℝ] EucL2 d) (gradient : Fin d → H →L[ℝ] EucL2 d)
    (radius : ℝ)
    (hsupport : ∀ vector, ∀ᵐ point ∂volume,
      point ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) radius → value vector point = 0)
    (hweak : ∀ vector, HasWeakGradOn univ (value vector) (fun k => gradient k vector)) :
    IsCompactOperator value := by
  let compactRepresentative (vector : H) : EuclideanSpace ℝ (Fin d) → ℝ :=
    (closedBall 0 radius).indicator (value vector)
  have hrepresentative (vector : H) : compactRepresentative vector =ᵐ[volume] value vector := by
    filter_upwards [hsupport vector] with point hpoint
    by_cases hmem : point ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) radius
    · exact indicator_of_mem hmem _
    · change (closedBall (0 : EuclideanSpace ℝ (Fin d)) radius).indicator (value vector) point =
        value vector point
      rw [indicator_of_notMem hmem, hpoint hmem]
  have hmem (vector : H) : MemLp (compactRepresentative vector) 2 volume :=
    (Lp.memLp (value vector)).ae_eq (hrepresentative vector).symm
  have hcompact (vector : H) : HasCompactSupport (compactRepresentative vector) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) radius)
      Set.support_indicator_subset
  have hweakRepresentative (vector : H) :
      HasWeakGradOn univ (compactRepresentative vector) (fun k => gradient k vector) := by
    exact (hweak vector).congr_ae
      (by simpa only [Measure.restrict_univ] using (hrepresentative vector).symm)
      (fun _ => Filter.EventuallyEq.rfl)
  have hclass (vector : H) : (hmem vector).toLp (compactRepresentative vector) = value vector :=
    Lp.ext ((hmem vector).coeFn_toLp.trans (hrepresentative vector))
  let indices := {vector : H // vector ∈ closedBall (0 : H) 1}
  have hbounded : TotallyBounded (range (fun vector : indices => value vector.val)) := by
    have htb := totallyBounded_of_bounded_weak_H1
      (fun vector : indices => compactRepresentative vector.val)
      (fun vector k => (gradient k vector.val : EuclideanSpace ℝ (Fin d) → ℝ))
      (fun vector => hmem vector.val)
      (fun vector k => Lp.memLp (gradient k vector.val))
      (fun vector => hweakRepresentative vector.val)
      (fun vector => hcompact vector.val) radius ‖value‖ (∑ k, ‖gradient k‖)
      (fun vector => closure_minimal Set.support_indicator_subset isClosed_closedBall)
      (fun vector => by
        rw [hclass]
        exact (value.le_opNorm vector.val).trans
          (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp vector.property)))
      (fun vector => by
        apply Finset.sum_le_sum
        intro k _
        rw [Lp.toLp_coeFn]
        exact (gradient k).le_opNorm vector.val |>.trans
          (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp vector.property)))
    simpa only [hclass] using htb
  have hrange : range (fun vector : indices => value vector.val) = value '' closedBall (0 : H) 1 := by
    ext element
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨vector, rfl⟩
      exact ⟨vector.val, vector.property, rfl⟩
    · rintro ⟨vector, hvector, rfl⟩
      exact ⟨⟨vector, hvector⟩, rfl⟩
  rw [hrange] at hbounded
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall value.toLinearMap one_pos).mpr
    (hbounded.closure.isCompact_of_isClosed isClosed_closure)

end

end JSPPenrose.CompactSupportRellich

