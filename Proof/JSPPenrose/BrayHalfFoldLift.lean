import JSPPenrose.BrayHalfFoldAction
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfFoldLiftMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldLiftBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldLiftDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldLiftDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)


variable {A}

theorem Compatible.action_derivative (h : A.Compatible B) (hz : z ∈ (A.port s).source)
    (hb : A.folded z ∈ B.O) (v : SpatialTangent z) :
    (mfderiv I₃ I₃ (A.port s) (A.action B z) (mfderiv I₃ I₃ (A.action B) z v) :
      SpatialPoint) = mfderiv I₃ I₃ B.R (A.port s z) (mfderiv I₃ I₃ (A.port s) z v) := by
  have he : (A.port s) ∘ A.action B =ᶠ[𝓝 z] B.R ∘ (A.port s) := by
    filter_upwards [(A.port s).open_source.eventually_mem hz,
      (B.open_room.preimage A.folded.continuous).eventually_mem hb] with w hw hw'
    exact h.action_read hw hw'
  have hd := he.mfderiv_eq (I:=I₃) (I':=I₃)
  rw [mfderiv_comp z ((A.port_at (h.action_source hz hb)).mdifferentiableAt (by simp))
    ((h.action_smooth hb).mdifferentiableAt (by simp)),
    mfderiv_comp z ((B.smooth _ ((h.room.port hz).mpr hb)).mdifferentiableAt (by simp))
    ((A.port_at hz).mdifferentiableAt (by simp))] at hd
  exact DFunLike.congr_fun hd v

theorem Compatible.agreement (h : A.Compatible B) (hb : A.folded z ∈ B.O) :
    FlipAgreement A.doubled (A.action B) z := by
  obtain ⟨s,hz⟩ := A.port_cover z
  obtain ⟨hh,hg⟩ := B.agreement _ ((h.room.port hz).mpr hb)
  constructor
  · have he : (signData data s).secondFundamentalForm (A.port s z) = 0 := by
      cases s
      · exact hh
      change -data.secondFundamentalForm (A.port true z) = _
      rw [hh]
      ext v w
      exact neg_zero (G:=ℝ)
    ext v w
    rw [A.tensor_value hz,he]
    rfl
  intro v w
  rw [A.metric_value (h.action_source hz hb),A.metric_value hz]
  let G : M → SpatialPoint → SpatialPoint → ℝ := fun p v w => data.metric.inner p v w
  exact (congr (congr (congrArg G (h.action_read hz hb)) (h.action_derivative hz hb v))
    (h.action_derivative hz hb w)).trans (hg _ _)

theorem Compatible.involutive (h : A.Compatible B) (hb : A.folded z ∈ B.O) :
    A.action B (A.action B z) = z := by
  obtain ⟨s,hz⟩ := A.port_cover z
  have hb' : A.folded (A.action B z) ∈ B.O := by
    rw [h.action_folded hb]
    exact B.stable hb
  have hz' := h.action_source hz hb
  apply (A.port s).injOn (h.action_source hz' hb') hz
  rw [h.action_read hz' hb',h.action_read hz hb,B.twice _ ((h.room.port hz).mpr hb)]

theorem Compatible.fixed (h : A.Compatible B) (hf : z ∈ frontier (A.folded ⁻¹' V)) :
    A.action B z = z := by
  obtain ⟨s,hz⟩ := A.port_cover z
  have ht := (h.side.front_port B.open_side hz).mp hf
  have hb := (h.room.port hz).mp (B.front ht)
  apply (A.port s).injOn (h.action_source hz hb) hz
  rw [h.action_read hz hb,B.fixed _ ht]

theorem lifted_seed (A : BrayFold data U) (hs : (U ∩ V).Nonempty) :
    (A.folded ⁻¹' V).Nonempty := by
  obtain ⟨x,hx,hv⟩ := hs
  refine ⟨(A.port false).symm x,?_⟩
  rw [mem_preimage,A.section_fold false (subset_closure hx)]
  exact hv

def Compatible.lift (h : A.Compatible B) (hs : (U ∩ V).Nonempty) :
    BrayFold A.doubled (A.folded ⁻¹' V) where
  O := A.folded ⁻¹' B.O
  R := A.action B
  open_side := B.open_side.preimage A.folded.continuous
  seed := A.lifted_seed hs
  side_interior := fun z _ => A.all_inside z
  open_room := B.open_room.preimage A.folded.continuous
  interior := fun z _ => A.all_inside z
  front := (A.folded.continuous.frontier_preimage_subset V).trans (preimage_mono B.front)
  stable := by
    intro z hz
    rw [mem_preimage,h.action_folded hz]
    exact B.stable hz
  twice := fun _ hb => h.involutive hb
  fixed := fun _ hf => h.fixed hf
  positive := by
    intro z hb
    obtain ⟨s,hz⟩ := A.port_cover z
    rw [mem_preimage,← h.side.port (h.action_source hz hb),h.action_read hz hb,
      B.positive _ ((h.room.port hz).mpr hb),h.side.close_port hz]
  smooth := fun _ hb => h.action_smooth hb
  agreement := fun _ hb => h.agreement hb

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
