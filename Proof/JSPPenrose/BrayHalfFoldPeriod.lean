import JSPPenrose.BrayHalfFoldPotential
import JSPPenrose.BrayHalfSearchObstruction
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

local instance BrayHalfFoldPeriodMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldPeriodBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldPeriodDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldPeriodDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)


namespace Potential
variable {A} {F : Potential M} {τ σ : Bool} {γ : Rectangle.Plane → M}

theorem Respects.cross (h : F.Respects A τ) (h' : F.Respects B σ)
    (hc : A.Compatible B) (hs : (U ∩ V).Nonempty) :
    h.lift.Respects (hc.lift hs) σ := by
  intro z hz
  change A.folded z ∈ B.O at hz
  obtain ⟨s,hz'⟩ := A.port_cover z
  obtain ⟨b,hb⟩ := h.by_port hz'
  obtain ⟨a,ha⟩ := h.by_port (hc.action_source hz' hz)
  obtain ⟨c,hd⟩ := h' _ ((hc.room.port hz').mpr hz)
  refine ⟨a + parity τ s * c - parity σ true * b,?_⟩
  filter_upwards [hb,(hc.action_smooth hz).continuousAt.eventually ha,
    (A.port s).open_source.eventually_mem hz',
    (B.open_room.preimage A.folded.continuous).eventually_mem hz,
    ((A.port s).continuousAt hz').eventually hd] with y hy hy' hy₁ hy₂ hy₃
  change F.liftedVal A τ (A.action B z) (A.action B y) =
    _ + _ * F.liftedVal A τ z y
  rw [hy,hy']
  unfold chartVal
  rw [hc.action_read hz' hz,hc.action_read hy₁ hy₂,hy₃]
  ring

theorem extension [T2Space M] [SigmaCompactSpace M] (F : Potential M) (p : M) :
    ∃ f : M → ℝ, ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f ∧ f =ᶠ[𝓝 p] F.v p := by
  obtain ⟨V,hv,ho,hp⟩ := mem_nhds_iff.mp (F.changeChart p)
  have hh : ContMDiffOn I₃ 𝓘(ℝ,ℝ) ∞ (F.v p) V := by
    intro x hx
    obtain ⟨a,ha⟩ := hv hx
    exact ((contMDiffAt_const.add (F.smooth x)).congr_of_eventuallyEq ha).contMDiffWithinAt
  obtain ⟨f,hf,he⟩ := extend_near isClosed_singleton ho (singleton_subset_iff.mpr hp) hh
  exact ⟨f,hf,he p rfl⟩

structure Winding (F : Potential M) (γ : Rectangle.Plane → M) : Prop where
  continuous : Continuous γ
  period : ∀ p, ∃ a, ∀ᶠ y in 𝓝 p, F.v (γ p) (γ y) = a + y.1

theorem Winding.angular [T2Space M] [SigmaCompactSpace M] (h : F.Winding γ) :
    ∃ θ, Surf.Angular θ γ := by
  choose θ hθ he using F.extension
  refine ⟨θ,hθ,?_,h.continuous,?_⟩
  · intro p
    filter_upwards [F.changeChart p,(he p).eventuallyEq_nhds] with x hx hx'
    obtain ⟨a,ha⟩ := hx
    refine ⟨a,hx'.trans (ha.trans ?_)⟩
    filter_upwards [he x] with y hy
    rw [hy]
  intro p
  obtain ⟨a,ha⟩ := h.period p
  refine ⟨a,?_⟩
  filter_upwards [ha,(h.continuous.tendsto p).eventually (he _)] with y hy hy'
  rw [hy',hy]

theorem Winding.section (h : F.Winding γ) (hA : F.Respects A τ)
    (hs : ∀ p, γ p ∈ A.collar) : hA.lift.Winding ((A.port false).symm ∘ γ) := by
  have hc : Continuous ((A.port false).symm ∘ γ) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((A.port false).continuousAt_symm (hs x)).comp h.continuous.continuousAt
  refine ⟨hc,fun x => ?_⟩
  obtain ⟨a,ha⟩ := h.period x
  obtain ⟨b,hb⟩ := hA.by_port (s:=false) ((A.port false).map_target (hs x))
  refine ⟨b+a,?_⟩
  filter_upwards [ha,(hc.tendsto x).eventually hb] with y hy hy'
  change F.liftedVal A τ ((A.port false).symm (γ x)) _ = _
  rw [hy']
  unfold chartVal
  rw [comp_apply,(A.port false).right_inv (hs x),(A.port false).right_inv (hs y),hy]
  simp [parity,add_assoc]

end Potential

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
