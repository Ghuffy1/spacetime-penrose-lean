import JSPPenrose.BrayHalfFactor

/-! Flux identity against a smooth test constant near infinity. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfFactorBalanceMeas : MeasurableSpace M := borel M
local instance BrayHalfFactorBalanceBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


omit [T2Space M] in
theorem SuperharmonicFactor.lap_cont (h : SuperharmonicFactor D Ω U) :
    Continuous (D.laplacian U) := continuous_iff_continuousAt.mpr
  fun x => (D.laplacian_smoothAt (h.smooth.contMDiffAt (x:=x))).continuousAt

theorem SuperharmonicFactor.lap_int (h : SuperharmonicFactor D Ω U) (hw : Continuous w) :
    Integrable (fun x => D.laplacian U x * w x) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  exact (h.lap_cont.mul hw).integrable_of_hasCompactSupport h.compact.mul_right

theorem SuperharmonicFactor.balance [SigmaCompactSpace M] (h : SuperharmonicFactor D Ω U)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (ho : IsOpen Ω) (hw : Datum Ω w) :
    (∫ x, pairing D U w x ∂D.volume) = charge D U - ∫ x, D.laplacian U x * w x ∂D.volume := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  obtain ⟨L,hL,hs,he⟩ := h.inside
  obtain ⟨η,hη,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    hL (hs.trans ho.interior_eq.ge) (n:=(⊤ : ℕ∞))
  let v (x : M) := η x * (1 - w x)
  have hv : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ v :=
    η.property.mul (contMDiff_const.sub hw.smooth)
  have hvk : HasCompactSupport v := by
    obtain ⟨K,hK,h₁⟩ := hw.tail
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    apply hx
    by_cases hm : x ∈ Ω
    · simp [v,h₁ _ (subset_closure hm) hn]
    simp [v,hz x hm]
  have heq (x) (hx : x ∈ L) : v =ᶠ[𝓝 x] fun y => 1 - w y := by
    filter_upwards [hη.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [v,hy]
  have hp : pairing D v U = fun x => -pairing D U w x := by
    ext x
    rw [pairing_symm D v]
    by_cases hx : x ∈ L
    · rw [pairing,pairing,mvfderiv_eq_of_eventuallyEq (heq x hx),
        mvfderiv_fun_sub mdifferentiableAt_const (hw.smooth.mdifferentiable (by simp) x),
        mvfderiv_const,zero_sub,neg_apply]
    obtain ⟨a,ha⟩ := he x hx
    have hv' : D.gradient U x = 0 := (D.tangentNorm_eq_zero_iff _ _).mp (speed_zero D ha)
    simp [pairing,hv']
  have hl : (fun x => D.laplacian U x * v x) = fun x =>
      D.laplacian U x - D.laplacian U x * w x := by
    ext x
    by_cases hx : x ∈ L
    · rw [(heq _ hx).eq_of_nhds]
      ring
    obtain ⟨a,ha⟩ := he x hx
    simp [laplacian_flat D ha]
  have ha := green_compact D hi hv h.smooth hvk
  rw [hp,hl,integral_neg,integral_sub (h.lap_cont.integrable_of_hasCompactSupport h.compact)
    (h.lap_int hw.smooth.continuous)] at ha
  exact neg_injective ha

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

