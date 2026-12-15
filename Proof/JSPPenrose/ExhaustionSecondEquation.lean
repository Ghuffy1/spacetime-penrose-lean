import JSPPenrose.ExhaustionBulkTest
import JSPPenrose.ExhaustionFluxTest

/-! The weak second equation on the entire prepared double, for every admissible chart and smooth compactly supported test. -/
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

variable {P}

theorem LocalLimit.second_equation (G : P.LocalLimit) :
    InteriorScalarBalance univ data G.F G.Z P.n 0 P.δ P.τ P.ε P.size P.positive
      P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty := by
  intro c hc U hu ht _ φ hφ hs supp
  obtain ⟨K,hk,sub,ku⟩ := exists_compact_between hs hu supp
  have target := ku.trans ht
  have inside := G.inside (hk.image_of_continuousOn (c.chart.continuousOn_symm.mono target))
  have eq : ∀ᶠ n in atTop, (∑ k, ∫ x in interior K,
      P.chartFlux c (G.u n).F (G.u n).Z k x * partialDerivative k φ x) =
      ∫ x in interior K, -P.chartBulk c (G.u n).F (G.u n).Z x * φ x := by
    filter_upwards [inside] with n hn
    exact (G.u n).equations.interior_equation c hc (interior K) isOpen_interior
      (interior_subset.trans target) (fun x hx => ⟨hn (mem_image_of_mem _ (interior_subset hx)),
        P.geom.interior _⟩) φ hφ hs sub
  have lim := tendsto_nhds_unique ((G.flux_test c hk target φ hφ).congr' eq)
    (G.bulk_test c hk target φ hφ.continuous)
  have restrict (f : SpatialPoint → ℝ) (hf : ∀ x ∉ tsupport φ, f x = 0) :
      (∫ x in U, f x) = ∫ x in interior K, f x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U)
      (fun x hx => hf x (mt (@supp x) hx)),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s:=interior K)
      (fun x hx => hf x (mt (@sub x) hx))]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => restrict _ ?_)) (lim.trans (restrict _ ?_).symm)
  · intro x hx
    simp [partialDerivative,fderiv_of_notMem_tsupport ℝ hx]
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

end JSPPenrose.FixedProfileJet.ExhaustionData
