import JSPPenrose.CutBVCompact
import JSPPenrose.CutBVTranslation

/-! A bounded total variation budget provides subsequences converging almost everywhere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts.Euclidean
open EllipticPdes.Analysis EllipticPdes.Analysis.FrechetKolmogorov
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L" => EucL2 3
variable {f : V → ℝ} {A R M : ℝ} {S : Set L}


theorem sequence {F : ℕ → V → ℝ} (ha : 0 ≤ A)
    (hf : ∀ n, ContDiff ℝ 1 (F n)) (hu : ∀ n x, F n x ∈ Icc (0:ℝ) 1)
    (hs : ∀ n, tsupport (F n) ⊆ closedBall 0 R)
    (hb : ∀ n, (∫ x, ‖fderiv ℝ (F n) x‖) ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume, ∃ t : ℝ, Tendsto (fun n => F (φ n) x) atTop (𝓝 t) := by
  let B := closedBall (0:V) R
  have hk : IsCompact B := isCompact_closedBall _ _
  have hc (n : ℕ) : HasCompactSupport (F n) := hk.of_isClosed_subset
    (isClosed_tsupport _) (hs n)
  have hm (n : ℕ) : MemLp (F n) 2 volume :=
    (hf n).continuous.memLp_of_hasCompactSupport (hc n)
  let G : ℕ → L := fun n => (hm n).toLp (F n)
  have he (n : ℕ) : G n =ᵐ[volume] F n := (hm n).coeFn_toLp
  have htb : TotallyBounded (Set.range G) := by
    refine compact (R:=R) (M:=Real.sqrt (volume.real B)) ha ?_ ?_ ?_
    · rintro _ ⟨n,rfl⟩
      apply Real.le_sqrt_of_sq_le
      rw [MeasureTheory.norm_sq_eq_integral_sq]
      have he' : (∫ x, (G n x)^2) = ∫ x in B, (F n x)^2 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport (mt (fun h => hs n h) hx)])]
        exact integral_congr_ae ((he n).fun_comp fun x => x^2)
      rw [he']
      have hi : IntegrableOn (fun x => (F n x)^2) B :=
        ((hf n).continuous.pow 2).continuousOn.integrableOn_compact hk
      refine (setIntegral_mono_on hi
        (show IntegrableOn (fun _ => (1:ℝ)) B from integrableOn_const hk.measure_lt_top.ne)
        hk.measurableSet (fun x _ => ?_)).trans_eq (by simp)
      exact pow_le_one₀ (hu n x).1 (hu n x).2
    · rintro _ ⟨n,rfl⟩
      filter_upwards [he n] with x hx
      exact fun h => hx.trans (image_eq_zero_of_notMem_tsupport (mt (fun h => hs n h) h))
    rintro _ ⟨n,rfl⟩ h
    rw [norm_sq_transL2_sub]
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      ((shift (hf n) (hc n) (hu n) h).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg h)))
    filter_upwards [he n,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp (he n)] with x hx hy
    change G n (x + h) = F n (x + h) at hy
    rw [hx,hy]
  obtain ⟨g,_,ψ,hψ,hg⟩ := (htb.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    (fun n => subset_closure (mem_range_self (f:=G) n))
  obtain ⟨φ,hφ,hφg⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  refine ⟨ψ ∘ φ,hψ.comp hφ,?_⟩
  filter_upwards [hφg,ae_all_iff.mpr he] with x hx hy
  exact ⟨g x,hx.congr' (Eventually.of_forall fun n => hy (ψ (φ n)))⟩

end Robinson.Cuts.Euclidean
end JSPPenrose.FixedProfileJet.ExhaustionData
