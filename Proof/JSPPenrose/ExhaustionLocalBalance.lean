import JSPPenrose.ExhaustionActionRegular

/-! A test supported in one chart satisfies the balance with the intrinsic measure, including the correct sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem

local instance ExhaustionLocalBalanceMeas : MeasurableSpace M := borel M
local instance ExhaustionLocalBalanceBorel : BorelSpace M := ⟨rfl⟩
variable {P}

theorem LocalLimit.local_balance (G : P.LocalLimit)
    (c : SmoothCoordinateChart M) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ c.chart.source) :
    (∫ p, G.action φ p ∂data.volume) = ∫ p, -(P.bulk G.F G.Z p) * φ p ∂data.volume := by
  obtain ⟨ψ,hψ,hk,ht,eq⟩ := chart_test c hφ hc hs
  have hcc : IsCompact (c.chart '' tsupport φ) :=
    hc.image_of_continuousOn (c.chart.continuousOn.mono hs)
  obtain ⟨K,hK,sub,target⟩ := exists_compact_between (hcc.union hk) c.chart.open_target
    (union_subset (image_subset_iff.mpr (fun _ h => c.chart.map_source (hs h))) ht)
  have mid := (interior_subset.trans target : interior K ⊆ c.chart.target)
  have hit : tsupport φ ⊆ c.chart.symm '' interior K := fun p hp =>
    ⟨c.chart p,sub (Or.inl (mem_image_of_mem _ hp)),c.chart.left_inv (hs hp)⟩
  have hin (p : M) (_ : p ∈ c.chart.source) := P.geom.interior p
  have changeVar (f : M → ℝ) (h : Continuous f) (hz : ∀ p ∉ tsupport φ, f p = 0) :
      (∫ p, f p ∂data.volume) =
        ∫ x in interior K, c.volumeDensity data x * f (c.chart.symm x) := by
    rw [← response_chart_integral c data hin _ isOpen_interior mid f
      (h.comp_continuousOn (c.chart.continuousOn_symm.mono mid))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
      hz p (mt (@hit p) hp))).symm
  have hi (k : SpatialIndex) (_ : k ∈ Finset.univ) :
      IntegrableOn (fun x => P.chartFlux c G.F G.Z k x * partialDerivative k ψ x) (interior K) := by
    have h : Continuous (partialDerivative k ψ) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (((G.chartFlux_continuous c k).mono target).mul
      h.continuousOn).integrableOn_compact hK |>.mono_set interior_subset
  have heq := G.second_equation c hin (interior K) isOpen_interior mid
    (fun _ _ => ⟨by simp,P.geom.interior _⟩) ψ hψ hk (fun _ h => sub (Or.inr h))
  change (∑ k, ∫ x in interior K, P.chartFlux c G.F G.Z k x * partialDerivative k ψ x) =
    ∫ x in interior K, -(P.chartBulk c G.F G.Z x) * ψ x at heq
  rw [← integral_finsetSum _ hi] at heq
  rw [changeVar _ (G.action_continuous hφ) (fun p hp =>
        image_eq_zero_of_notMem_tsupport (fun h => hp (G.action_support φ h))),
      changeVar (fun p => -P.bulk G.F G.Z p * φ p) (G.continuous_bulk.neg.mul hφ.continuous) (fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport hp,mul_zero])]
  refine Eq.trans ?_ (heq.trans ?_)
  · apply setIntegral_congr_fun isOpen_interior.measurableSet
    intro x hx
    have he := eq.eventuallyEq_of_mem (c.chart.open_target.mem_nhds (mid hx))
    simp only [G.action_chart c (mid hx) ((hφ _).mdifferentiableAt (by simp)),
      partialDerivative,he.fderiv_eq]
  · apply setIntegral_congr_fun isOpen_interior.measurableSet
    intro x hx
    have t := (P.chartBulk_eq c mid G.F G.Z (fun _ _ => G.first_equation.1 _)
      (fun _ _ => G.regular.2 _)).2 x hx
    simp only [t,eq (mid hx),Function.comp_apply]
    ring

end JSPPenrose.FixedProfileJet.ExhaustionData
