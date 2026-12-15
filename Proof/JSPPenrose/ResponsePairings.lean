import JSPPenrose.PairingModulus
import JSPPenrose.ResponseCoercivity
import JSPPenrose.ResponseLoadBounds
import JSPPenrose.ScalarPathContinuity

/-! Uniform continuity along converging data of the principal and drift pairings in the variational equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponsePairingsMeas : MeasurableSpace M := borel M
local instance ResponsePairingsBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open IntrinsicFixedProfileSecondMap
variable [ConnectedSpace M]

theorem pairings_close {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input}
    (hs : Tendsto s atTop (𝓝 i)) (B : ℝ) (hb : 0 ≤ B)
    (hp : i.1 ∈ Icc (0:ℝ) 4) (hbi : ‖i.2‖ ≤ B)
    (time : ∀ n, (s n).1 ∈ Icc (0:ℝ) 4) (bd : ∀ n, ‖(s n).2‖ ≤ B)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ e : A.ResponseEstimates (s n).1 (s n).2, ∀ f : A.ResponseEstimates i.1 i.2,
      ∀ x ∈ interior A.cut,
        (∀ v w : SpatialTangent x,
          |4 * e.coefficient.weight x * e.coefficient.tensor x v w -
           4 * f.coefficient.weight x * f.coefficient.tensor x v w| ≤
             ε * data.tangentNorm x v * data.tangentNorm x w) ∧
        data.tangentNorm x (A.responseDrift (s n).1 (s n).2 x - A.responseDrift i.1 i.2 x) ≤ ε := by
  obtain ⟨L,hL,grad⟩ := A.scalar_uniform_C1 B hb
  obtain ⟨T,ht,tensor⟩ := data.exists_compact_tensor_pair_bound A.cut A.compact
  obtain ⟨δ,hd,modulus⟩ := pairing_modulus (M := M) A.n A.positive B L T hb hL.le ht.le ε he
  have htend := (A.continuous_scalar.tendsto i).comp hs
  filter_upwards [Metric.tendsto_nhds.mp hs δ hd, Metric.tendsto_nhds.mp htend δ hd]
    with n h1 h2
  intro e f x hx
  have hq := interior_subset hx
  let F := A.scalar (s n).1 (s n).2
  let G := A.scalar i.1 i.2
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,dist_eq_norm] at h1
  change dist F G < δ at h2
  rw [dist_eq_norm] at h2
  have hg (t : ℝ) (Z : A.Input) (hZ : ‖Z‖ ≤ B) :
      data.tangentNorm x (data.gradient (A.scalar t Z).val x) ≤ L := by
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut _ hx]
    exact (((A.scalar t Z).norm_le_iff hL.le).mp (grad t Z hZ) x hq).2
  have dh : data.tangentNorm x (data.gradient F.val x - data.gradient G.val x) ≤ δ := by
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut _ hx,
      ← data.gradientWithin_eq_gradient_of_mem_interior A.cut G.val hx]
    change data.tangentNorm x (F.grad x - G.grad x) ≤ δ
    rw [← Field.grad_sub _ _ hq]
    exact (((F-G).norm_le_iff hd.le).mp h2.le x hq).2
  have dz : |(s n).2.val.val x - i.2.val.val x| ≤ δ :=
    ((((s n).2.val-i.2.val).norm_le_iff hd.le).mp h1.2.le x hq).1
  apply unit_pairing_extension data x
  intro v w hv hw
  have h := modulus data x (tensor x hq) (s n).1 (time n) i.1 hp
    ((s n).2.val.val x) (i.2.val.val x) (data.gradient F.val x) (data.gradient G.val x) v w
    ((((s n).2.val.norm_le_iff hb).mp (bd n) x hq).1)
    (((i.2.val.norm_le_iff hb).mp hbi x hq).1)
    (hg _ _ (bd n)) (hg _ _ hbi) hv hw h1.1.le dz dh
  rw [original_pairings,original_pairings] at h
  rw [e.weight_eq,e.tensor_eq,f.weight_eq,f.tensor_eq]
  exact h

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
