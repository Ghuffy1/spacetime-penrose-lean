import JSPPenrose.SpatialRegularPatch

/-! Improve one patch while retaining a previous compact regularity condition and all fixed values. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable [SigmaCompactSpace M] {c : SmoothCoordinateChart M} {g : M → ℝ}


theorem regular_extend (data : SmoothInitialData M) (hc : IsCompact K) (ho : IsOpen U)
    (hi : K ⊆ U ∩ c.chart.source) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hA : IsCompact A) (hr : RegularOn f A) :
    ∃ g : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g ∧ EqOn g f Uᶜ ∧ RegularOn g (A ∪ K) := by
  obtain ⟨d,hd⟩ := local_frame hc ho hi
  have hreg : ∀ᶠ v : Affine in 𝓝 0, RegularOn (finiteScalarPerturbation f d (coeff v)) A := by
    have ht : Tendsto coeff (𝓝 0) (𝓝 0) := coeff_zero ▸ coeff_continuous.tendsto 0
    exact ht.eventually (data.eventually_regular_finiteScalarPerturbation hf hd.1 hA hr)
  have hf' : ContDiffOn ℝ 2 (f ∘ c.chart.symm) c.chart.target :=
    fun x hx => (c.scalar_contDiffAt_of_contMDiffAt_two f hx
      ((hf _).of_le (by simp))).contDiffWithinAt
  have hgood := dense_good c.chart.open_target hf'
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp (hgood (0:Affine)) _ hreg
  refine ⟨finiteScalarPerturbation f d (coeff v),
    finiteScalarPerturbation_smooth hf hd.1 _,?_,?_⟩
  · intro p hp
    simp only [finiteScalarPerturbation,hd.2.1 p hp,mul_zero,Finset.sum_const_zero,add_zero]
  intro p hp
  rcases hp with hp|hp
  · exact hv p hp
  exact regular_patch hd (hi.trans inter_subset_right) hf hv' p hp

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
