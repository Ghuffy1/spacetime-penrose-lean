import JSPPenrose.BrayHalfEquilibrium

/-! Pairing with a datum equal to one far out recovers the total charge. -/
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

local instance BrayHalfChargePairMeas : MeasurableSpace M := borel M
local instance BrayHalfChargePairBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {u : ℕ → M → ℝ} {A V₀ : Set M}


theorem charge_pair [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (ho : IsOpen W) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) (hs : tsupport g ⊆ W)
    (hw : Datum W w) (hl : ∀ x ∈ tsupport w, D.laplacian g x = 0) :
    charge D g = ∫ x, pairing D g w x ∂D.volume := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨η,hη,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    (isClosed_tsupport g) (hs.trans ho.interior_eq.ge) (n:=(⊤ : ℕ∞))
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
    by_cases hm : x ∈ W
    · simp [v,h₁ _ (subset_closure hm) hn]
    simp [v,hz x hm]
  have heq (x) (hx : x ∈ tsupport g) : v =ᶠ[𝓝 x] fun y => 1 - w y := by
    filter_upwards [hη.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [v,hy]
  have hp : pairing D v g = fun x => -pairing D g w x := by
    ext x
    rw [pairing_symm D v]
    by_cases hx : x ∈ tsupport g
    · rw [pairing,pairing,mvfderiv_eq_of_eventuallyEq (heq x hx),
        mvfderiv_fun_sub mdifferentiableAt_const (hw.smooth.mdifferentiable (by simp) x),
        mvfderiv_const,zero_sub,neg_apply]
    have hz' := speed_zero D (a:=0) (notMem_tsupport_iff_eventuallyEq.mp hx)
    have hv' : D.gradient g x = 0 := (D.tangentNorm_eq_zero_iff _ _).mp hz'
    simp [pairing,hv']
  have hl' : (fun x => D.laplacian g x * v x) = D.laplacian g := by
    ext x
    by_cases hx : x ∈ tsupport g
    · rw [(heq _ hx).eq_of_nhds]
      by_cases hw' : x ∈ tsupport w
      · simp [hl x hw']
      simp [image_eq_zero_of_notMem_tsupport hw']
    simp [image_eq_zero_of_notMem_tsupport (fun ht => hx (laplacian_support D g ht))]
  have he := green_compact D hi hv hg hvk
  rw [hp,hl',integral_neg] at he
  exact (neg_injective he).symm

theorem integral_lap_flat [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w) (hk : FlatOutside w) :
    (∫ x, D.laplacian w x ∂D.volume) = 0 := by
  have he := green_flat D hi (contMDiff_const (c:=(1:ℝ))) hw hk
  have hz : pairing D (fun _ => 1) w = fun _ => 0 := by
    ext x
    rw [pairing_symm,pairing,mvfderiv_const]
    rfl
  simpa [hz] using he.symm

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

