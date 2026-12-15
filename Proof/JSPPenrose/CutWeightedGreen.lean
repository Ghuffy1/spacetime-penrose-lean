import JSPPenrose.CutGreen

/-! Green's formula with an arbitrary bounded nonnegative smooth multiplier on each enclosing region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical



def flux (D : SmoothInitialData X) (R : EndEnclosure C ((𝓡∂ 3).boundary X) e)
    (g : X → ℝ) (x : X) :=
  ∂₃ g x (D.surfaceNormalExtension C (R.outwardNormal D) x)

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma integrable_left {μ : Measure X} (h : SmoothUnit η) (hf : Integrable f μ) :
    Integrable (fun x => η x * f x) μ := by
  refine hf.bdd_mul h.1.continuous.aestronglyMeasurable (c:=1) ?_
  exact Eventually.of_forall fun x => (Real.norm_of_nonneg (h.2 x).1).trans_le (h.2 x).2

lemma weighted_green (D : SmoothInitialData X) (R : EndEnclosure C ((𝓡∂ 3).boundary X) e)
    (hg : C∞ g) (hη : SmoothUnit η) :
    (∫ x in R.region, D.scalarGreenIntegrand g η x ∂D.volume) =
      (∫ x in C.carrier, η x * flux D R g x ∂D.surfaceAreaMeasure) +
      (∫ x in (𝓡∂ 3).boundary X, η x * D.originalBoundaryOutwardFluxDensity g x
        ∂D.surfaceAreaMeasure) := by
  obtain ⟨N,hn,hr,I,B,P,hs,hc,hsum,_,_⟩ := R.exists_finite_green_partition_near_region D
  let T : I → X → ℝ := fun i x => P i x * η x
  have ht (i : I) : C∞ (T i) := (P i).contMDiff.mul hη.1
  let L := fun x => η x * flux D R g x
  let H := fun x => η x * D.originalBoundaryOutwardFluxDensity g x
  have hl : IntegrableOn L C.carrier D.surfaceAreaMeasure :=
    integrable_left hη (D.closedSurface_normalDerivative_integrable C (R.outwardNormal D) g hg)
  have hh : IntegrableOn H ((𝓡∂ 3).boundary X) D.surfaceAreaMeasure :=
    integrable_left hη (D.originalBoundaryOutwardFluxDensity_integrable g hg)
  have h₁ (i : I) :
      (∫ x in R.region, D.scalarGreenIntegrand g (T i) x ∂D.volume) =
        (∫ x in C.carrier, P i x * L x ∂D.surfaceAreaMeasure) +
        (∫ x in (𝓡∂ 3).boundary X, P i x * H x ∂D.surfaceAreaMeasure) := by
    have hp : tsupport (T i) ⊆ tsupport (P i) := tsupport_mul_subset_left
    have h := EnclosureGreenChart.integral_scalarGreenIntegrand R D (B i).chart
      g (T i) hg (ht i) (hc i).mul_right (hp.trans ((hs i).trans (B i).domain_subset_source))
    simpa only [T,L,H,flux,mul_assoc] using h
  have h₂ (i : I) : IntegrableOn (D.scalarGreenIntegrand g (T i)) R.region D.volume :=
    D.continuous_integrableOn_compact (D.scalarGreenIntegrand_continuous hg (ht i)) R.isCompact
  have h₃ : (∑ i, ∫ x in R.region, D.scalarGreenIntegrand g (T i) x ∂D.volume) =
      ∫ x in R.region, D.scalarGreenIntegrand g η x ∂D.volume := by
    rw [← integral_finsetSum Finset.univ (fun i _ => h₂ i)]
    apply setIntegral_congr_fun R.isCompact.isClosed.measurableSet
    intro x hx
    have he : (fun y => ∑ i, T i y) =ᶠ[𝓝 x] η := by
      filter_upwards [hn.mem_nhds (hr hx)] with y hy
      simp only [T,← Finset.sum_mul,hsum y hy,one_mul]
    dsimp only
    rw [← D.scalarGreenIntegrand_sum g T ht x]
    simp only [SmoothInitialData.scalarGreenIntegrand,mvfderiv_eq_of_eventuallyEq he,he.eq_of_nhds]
  rw [← h₃]
  simp_rw [h₁]
  rw [Finset.sum_add_distrib,
    sum_partition_integral P C.isClosed.measurableSet
      ((R.surface_subset.trans hr).trans subset_closure) hl,
    sum_partition_integral P D.compact_boundary.isClosed.measurableSet
      ((R.boundary_subset.trans hr).trans subset_closure) hh]

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
