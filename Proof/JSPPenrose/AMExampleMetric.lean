import JSPPenrose.AMExampleUnion

/-! The Euclidean metric on each summand. Local lift derivatives agree on all overlaps because changes of lift are translations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

namespace Joined

def project (z : Torus.Space) : X → V := Torus.lift z ∘ extra

def domain (z : Torus.Space) : Set X := Sum.inr '' (Torus.lift z).source

lemma mem_domain (z : Torus.Space) : Sum.inr z ∈ domain z :=
  ⟨z,Torus.center z,rfl⟩

lemma project_smooth (z : Torus.Space) : ContMDiffOn I₃ Iₑ ∞ (project z) (domain z) := by
  apply (Torus.lift_smooth z).comp extra_smooth.contMDiffOn
  rintro _ ⟨p,hp,rfl⟩
  exact hp

def localLift (z : Torus.Space) : OpenPartialHomeomorph X V where
  toFun := project z
  invFun := Sum.inr ∘ (Torus.lift z).symm
  source := domain z
  target := (Torus.lift z).target
  map_source' := by
    rintro _ ⟨p,hp,rfl⟩
    exact (Torus.lift z).map_source hp
  map_target' p hp := ⟨_,(Torus.lift z).map_target hp,rfl⟩
  left_inv' := by
    rintro _ ⟨p,hp,rfl⟩
    exact congrArg Sum.inr ((Torus.lift z).left_inv hp)
  right_inv' _ hp := (Torus.lift z).right_inv hp
  open_source := isOpenMap_inr _ (Torus.lift z).open_source
  open_target := (Torus.lift z).open_target
  continuousOn_toFun := (project_smooth z).continuousOn
  continuousOn_invFun := continuous_inr.comp_continuousOn (Torus.lift z).continuousOn_invFun

def chart (z : Torus.Space) : SmoothCoordinateChart X where
  chart := localLift z
  chart_smooth := project_smooth z
  inverse_smooth := ContMDiff.inr.comp_contMDiffOn (Torus.reverse_smooth z)

theorem project_at {z : Torus.Space} {p : X} (hp : p ∈ domain z) :
    ContMDiffAt I₃ Iₑ ∞ (project z) p :=
  (project_smooth z).contMDiffAt ((localLift z).open_source.mem_nhds hp)

lemma project_eq {z y : Torus.Space} (hy : y ∈ (Torus.lift z).source) :
    δ (project y) (Sum.inr y) = δ (project z) (Sum.inr y) := by
  have hc : Torus.proj (Torus.lift y y) ∈ (Torus.lift z).source := by
    rwa [Torus.forward (Torus.center y)]
  obtain ⟨a,ha⟩ := Torus.translate hc
  have h := project_at (mem_domain y)
  have he : project z =ᶠ[𝓝 (Sum.inr y)] (project y + fun _ => a) := by
    have hh : ∀ᶠ p in 𝓝 (Sum.inr y),
        Torus.lift z (Torus.proj (project y p)) = project y p + a :=
      h.continuousAt.eventually ha
    filter_upwards [hh,(localLift y).open_source.eventually_mem (mem_domain y)] with p hp hm
    obtain ⟨x,hx,rfl⟩ := hm
    change Torus.lift z (Torus.proj (Torus.lift y x)) = _ at hp
    rw [Torus.forward hx] at hp
    exact hp
  have hd : δ (project z) (Sum.inr y) = δ (project y + fun _ => a) (Sum.inr y) :=
    he.mfderiv_eq
  rw [hd,mvfderiv_add (h.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const,add_zero]

def coords : X → X → V := Sum.elim (fun _ => pos) project

lemma coords_at (p : X) : ContMDiffAt I₃ Iₑ ∞ (coords p) p := by
  cases p with
  | inl p => exact pos_smooth _
  | inr p => exact project_at (mem_domain p)

lemma coords_injective (p : X) : Function.Injective (δ (coords p) p) := by
  cases p with
  | inl p => exact immersion p
  | inr p => exact chart_injective (chart p) (mem_domain p)

lemma coords_eq (p : X) : ∀ᶠ q in 𝓝 p, δ (coords q) q = δ (coords p) q := by
  cases p with
  | inl p =>
    filter_upwards [isOpen_range_inl.eventually_mem (exterior_mem p)] with q hq
    obtain ⟨q,rfl⟩ := hq
    rfl
  | inr p =>
    filter_upwards [(localLift p).open_source.eventually_mem (mem_domain p)] with q hq
    obtain ⟨q,hq,rfl⟩ := hq
    exact project_eq hq

def flat : SmoothInitialData X where
  metric := euclideanMetric coords coords_at coords_injective coords_eq
  secondFundamentalForm := 0
  tensor_symmetric _ _ _ := rfl
  tensor_smooth := Bundle.contMDiff_zeroSection ℝ
    (fun p : X => SpatialTangent p →L[ℝ] SpatialTangent p →L[ℝ] ℝ)
  compact_boundary := compact_bd

lemma inner (p : X) (hp : p ∈ C) (v w : SpatialTangent p) :
    flat.metric.inner p v w = ⟪δ pos p v, δ pos p w⟫ := by
  obtain ⟨x,rfl⟩ := hp
  rfl

lemma localFlat (p : X) (hp : p ∉ C) :
    ∃ c : SmoothCoordinateChart X, p ∈ c.chart.source ∧
      ∀ z ∈ c.chart.target, c.metricInCoordinates flat z = 1 := by
  have he : p ∈ range (Sum.inr : Torus.Space → X) := by
    rw [← compl_range_inl]
    exact hp
  obtain ⟨x,rfl⟩ := he
  refine ⟨chart x,mem_domain x,chart_coordinates _ _ ?_⟩
  rintro _ ⟨y,hy,rfl⟩ v w
  change ⟪δ (project y) (Sum.inr y) v, δ (project y) (Sum.inr y) w⟫ =
    ⟪δ (project x) (Sum.inr y) v, δ (project x) (Sum.inr y) w⟫
  rw [project_eq hy]

end Joined

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
