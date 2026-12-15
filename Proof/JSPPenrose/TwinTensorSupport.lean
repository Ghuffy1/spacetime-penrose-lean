import JSPPenrose.TwinCompactness

/-! Compact support of the second fundamental form on the quotient double. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace MirrorCollar
variable (D : MirrorCollar data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

open AsymptoticEnd OuterAtlas
variable {e : AsymptoticEnd M} {r b m : ℝ} {y : SpatialPoint}

theorem tensor_zero (hz : z ∈ D.half s)
    (ht : data.secondFundamentalForm (D.folded z) = 0) : D.doubled.secondFundamentalForm z = 0 := by
  have hb := subset_closure hz
  have he : data.secondFundamentalForm (D.port s z) = 0 := by rw [D.half_port hb,ht]
  have hh : (signData data s).secondFundamentalForm (D.port s z) = 0 := by
    cases s
    · exact he
    change -data.secondFundamentalForm (D.port true z) = _
    rw [he]
    ext v w
    exact neg_zero (G:=ℝ)
  ext v w
  rw [D.tensor_value (D.half_source hb),hh]
  rfl

variable [T2Space M] {base : SmoothInitialData M}

theorem twin_support (hK : IsCompact K) (ht : Kᶜ ⊆ U)
    (hm : ∀ p ∈ Kᶜ, SameNear data base p)
    (hs : ∃ T : Set M, IsCompact T ∧ ∀ p ∉ T, base.secondFundamentalForm p = 0) :
    ∃ T : Set D.Double, IsCompact T ∧ ∀ z ∉ T, D.doubled.secondFundamentalForm z = 0 := by
  obtain ⟨T,hT,hb⟩ := hs
  refine ⟨_,D.folded_compact (hK.union hT),?_⟩
  intro z hz
  have he : D.folded z ∈ Kᶜ := fun h => hz (Or.inl h)
  have hh : data.secondFundamentalForm (D.folded z) = 0 :=
    (hm _ he).tensor.self_of_nhds.trans (hb _ fun h => hz (Or.inr h))
  exact (D.split_fold (ht he)).elim (fun h => D.tensor_zero h hh) (fun h => D.tensor_zero h hh)

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
