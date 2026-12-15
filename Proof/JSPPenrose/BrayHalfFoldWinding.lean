import JSPPenrose.BrayHalfFoldBand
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

local instance BrayHalfFoldWindingMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldWindingBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldWindingDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldWindingDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open JSPPenrose.BrayHalf.Rectangle
variable {F : Potential M} {δ γ : Plane → M} {x y : Plane} {n m : ℤ}


variable {A}

theorem Band.winding (h : A.Band δ) (hd : Stream F δ) (ha : F.Respects A true) :
    ha.lift.Winding (A.run δ) := by
  refine ⟨h.run_continuous,fun x => ?_⟩
  obtain ⟨s,n,hx⟩ := Tile.cover x
  obtain ⟨a,he⟩ := hd _ hx
  obtain ⟨b,hb⟩ := ha.by_port (h.run_source hx)
  refine ⟨b + Potential.parity true s * (a + Tile.coord s n 0),?_⟩
  filter_upwards [(Tile.continuous s n).continuousAt.eventually he,
    (h.run_continuous.tendsto x).eventually hb,(Tile.open_band s n).eventually_mem hx]
    with y hy hy' hy''
  change F.liftedVal A true _ _ = _
  rw [hy']
  unfold Potential.chartVal
  rw [h.run_port hx,h.run_port hy'',hy]
  cases s <;> norm_num [Potential.parity,Tile.span,Tile.coord] <;> ring

theorem Band.lift (h : B.Band δ) (hc : A.Compatible B) (hs : (U ∩ V).Nonempty)
    (hd : ∀ x, |x.1| < 3/2 → δ x ∈ U) :
    (hc.lift hs).Band ((A.port false).symm ∘ δ) := by
  have ht (x : Plane) (hx : |x.1| < 3/2) : δ x ∈ (A.port false).target :=
    Or.inl (hd x hx)
  constructor
  · exact fun x hx => ((A.port false).continuousAt_symm (ht x hx)).comp (h.continuous x hx)
  · intro x hx
    change A.folded ((A.port false).symm (δ x)) ∈ B.collar
    rw [A.section_fold false (subset_closure (hd x hx))]
    exact h.side _ hx
  intro x y hx hy he ha
  obtain ⟨ho,hq⟩ := h.reflect x y hx hy he ha
  have hb : A.folded ((A.port false).symm (δ x)) ∈ B.O := by
    rw [A.section_fold false (subset_closure (hd x hx))]
    exact ho
  refine ⟨hb,?_⟩
  change (A.port false).symm (δ y) = A.action B ((A.port false).symm (δ x))
  rw [hc.action_chart ((A.port false).map_target (ht x hx)) hb,
    (A.port false).right_inv (ht x hx),hq]

theorem Stream.lift (h : Stream F δ) (hb : B.Band δ) (ha : F.Respects A false)
    (hd : ∀ x, |x.1| < 3/2 → δ x ∈ U) :
    Stream ha.lift ((A.port false).symm ∘ δ) := by
  have ht (x : Plane) (hx : |x.1| < 3/2) : δ x ∈ (A.port false).target :=
    Or.inl (hd x hx)
  intro x hx
  obtain ⟨a,he⟩ := h x hx
  obtain ⟨b,hh⟩ := ha.by_port ((A.port false).map_target (ht x hx))
  have hw : ∀ᶠ y in 𝓝 x, |y.1| < 3/2 :=
    (isOpen_lt continuous_fst.abs continuous_const).eventually_mem hx
  have hv : ContinuousAt ((A.port false).symm ∘ δ) x :=
    ((A.port false).continuousAt_symm (ht x hx)).comp (hb.continuous x hx)
  refine ⟨b+a,?_⟩
  filter_upwards [he,hv.eventually hh,hw] with y hy hy' hy''
  change F.liftedVal A false ((A.port false).symm (δ x)) _ = _
  rw [hy']
  unfold Potential.chartVal
  rw [comp_apply,(A.port false).right_inv (ht x hx),(A.port false).right_inv (ht y hy''),hy]
  simp [Potential.parity,add_assoc]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
