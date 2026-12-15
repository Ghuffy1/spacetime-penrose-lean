import JSPPenrose.AMOuterGradCompact
import JSPPenrose.LocalNormalizedScalarEquation
import JSPPenrose.CompactScalarLocalization

/-! Interior gradient bound at the capillarity scale, uniform for all nonnegative viscosities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable [T2Space M] [SigmaCompactSpace M]

theorem interior_gradient (D : SmoothInitialData M) {s Ω : Set M}
    (hs : IsCompact s) (ho : IsOpen Ω) (hin : s ⊆ Ω)
    (hi : ∀ x ∈ Ω, (𝓡∂ 3).IsInteriorPoint x) (N : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : M → ℝ) (ν m : ℝ),
    0 ≤ ν → 0 < m → m ≤ 1 →
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u Ω →
    (∀ x ∈ Ω, |m * u x| ≤ N) →
    (∀ x ∈ Ω, D.regularizedJang D.secondFundamentalForm m u x +
      ν * D.laplacian u x = 0) →
    ∀ p ∈ s, m * D.jangWeight u p ≤ K := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨t,ht,hst,hto⟩ := exists_compact_between hs ho hin
  obtain ⟨χ,hone,hzero,hx⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hs.isClosed hst (n := (⊤ : ℕ∞))
  have hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (χ : M → ℝ) := χ.property
  obtain ⟨C,hN,hC,hb⟩ := compact_bounds D ht hχ N
  have hc : 0 < C := one_pos.trans_le hC
  refine ⟨2000 * C ^ 2, by positivity, ?_⟩
  intro u ν m hν hm hm1 hu hval heq p hp
  obtain ⟨v,hv,_,U,hU,htU,hUo,hvu⟩ :=
    exists_compact_smooth_scalar_localization t Ω ht ho hto u hu
  have hloc (x : M) (hx : x ∈ t) : v =ᶠ[𝓝 x] u := by
    filter_upwards [hU.mem_nhds (htU hx)] with z hz
    exact hvu hz
  have he (x : M) (hx : x ∈ t) : D.regularizedJang D.secondFundamentalForm m v x +
      ν * D.laplacian v x = 0 := by
    have hh : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 u x :=
      ((hu x (hto hx)).contMDiffAt (ho.mem_nhds (hto hx))).of_le (by simp)
    have h := hloc x hx
    simpa only [regularizedJang, jangTensorTrace, jangMeanCurvature, jangWeight,
      D.gradient_eq_of_eventuallyEq h, D.hessianTensor_eq_of_eventuallyEq h hh,
      D.laplacian_eq_of_eventuallyEq h hh, h.self_of_nhds] using heq x (hto hx)
  have hval' (x : M) (hx : x ∈ t) : |m * v x| ≤ C := by
    rw [hvu (htU hx)]
    exact (hval x (hto hx)).trans hN
  have hpt : p ∈ t := interior_subset (hst hp)
  have h := compact_gradient ht hv hχ hb (fun x hx => hi x (hto hx))
    (fun x _ => hx x) hzero hν hm hm1 hval' he hpt (hone.self_of_nhdsSet _ hp)
  simpa only [jangWeight, D.gradient_eq_of_eventuallyEq (hloc p hpt)] using h

end JSPPenrose.AMOuter.Gradient
