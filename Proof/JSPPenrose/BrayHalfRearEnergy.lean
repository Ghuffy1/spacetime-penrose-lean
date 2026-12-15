import JSPPenrose.BrayHalfRear
import JSPPenrose.BrayHalfCrop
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

local instance BrayHalfRearEnergyMeas : MeasurableSpace M := borel M
local instance BrayHalfRearEnergyBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfRearEnergyDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfRearEnergyDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}


variable {A}

theorem Rear.on_slice (h : A.Rear θ) (s : Bool) (ho : IsOpen W) :
    Match (h.patch s) (A.slice s W) (U ∩ W) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := A.slice_match s ho
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem Rear.energy [T2Space M] [SigmaCompactSpace M] (h : A.Rear θ)
    (hi : ∀ x : M, (I₃).IsInteriorPoint x) (ho : IsOpen W)
    (hu : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ u) (hf : A.Restriction s u f) :
    (IntegrableOn (Capacity.density h.metric u) (A.slice s W) h.metric.volume ↔
      IntegrableOn (Capacity.density (h.target s) f) (U ∩ W) (h.target s).volume) ∧
    (∫ z in A.slice s W, Capacity.density h.metric u z ∂h.metric.volume) =
      ∫ x in U ∩ W, Capacity.density (h.target s) f x ∂(h.target s).volume :=
  (h.on_slice s ho).energy A.all_inside hi hu hf.1 (fun x hx => hf.2 x (subset_closure hx.1))

variable (A)

theorem slice_front (h : Tail U c r) (ht : r < T) (hs : r < S) :
    A.slice false (cube c T) ⊆ A.crop c T S :=
  fun _ hx => (A.crop_mem h ht hs hx.1).mpr hx.2

theorem slice_back (h : Tail U c r) (ht : r < T) (hs : r < S) :
    A.slice true (ballSide c S) ⊆ A.crop c T S :=
  fun _ hx => (A.crop_mem h ht hs hx.1).mpr hx.2

theorem slices_apart (W V : Set M) : Disjoint (A.slice false W) (A.slice true V) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    (A.half_other false).symm.subset hy.1 (subset_closure hx.1)

variable {A} [T2Space M] [SigmaCompactSpace M]

theorem Rear.ae (h : A.Rear θ) (hi : ∀ x : M, (I₃).IsInteriorPoint x)
    (hn : data.volume (frontier U) = 0) (he : Tail U c r) (ht : r < T) (hs : r < S) :
    A.crop c T S =ᵐ[h.metric.volume] A.slice false (cube c T) ∪ A.slice true (ballSide c S) := by
  have hh : ∀ᵐ z ∂h.metric.volume, z ∉ frontier (A.half false) := by
    rw [ae_iff]
    unfold metric
    rw [conformal_volume _ _ _ A.all_inside]
    apply withDensity_absolutelyContinuous _ _
    simpa only [not_not,ofPred_mem_eq] using A.seam_null hi hn false
  filter_upwards [hh] with x hx
  constructor
  · intro hm
    by_cases hb : x ∈ A.half false
    · exact Or.inl ⟨hb,(A.crop_mem he ht hs hb).mp hm⟩
    have ht' : x ∈ A.half true :=
      (A.half_other false).subset (fun hc => hx ⟨hc,fun hi' => hb (interior_subset hi')⟩)
    exact Or.inr ⟨ht',(A.crop_mem he ht hs ht').mp hm⟩
  exact fun hm => hm.elim (fun hq => A.slice_front he ht hs hq) (fun hq => A.slice_back he ht hs hq)

theorem Rear.split (h : A.Rear θ) (hi : ∀ x : M, (I₃).IsInteriorPoint x)
    (hn : data.volume (frontier U) = 0) (he : Tail U c r) (ht : r < T) (hs : r < S)
    (hu : IntegrableOn u (A.crop c T S) h.metric.volume) :
    (∫ z in A.crop c T S, u z ∂h.metric.volume) =
      (∫ z in A.slice false (cube c T), u z ∂h.metric.volume) +
      ∫ z in A.slice true (ballSide c S), u z ∂h.metric.volume := by
  rw [Measure.restrict_congr_set (h.ae hi hn he ht hs)]
  exact setIntegral_union (A.slices_apart _ _) (A.slice_open true (he.ball_open hs)).measurableSet
    (hu.mono_set (A.slice_front he ht hs)) (hu.mono_set (A.slice_back he ht hs))

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
