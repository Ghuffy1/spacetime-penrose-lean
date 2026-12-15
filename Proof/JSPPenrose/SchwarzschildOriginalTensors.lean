module
public import JSPPenrose.SchwarzschildGraphKilling

@[expose] public section
noncomputable section
namespace JSPPenrose.SchwarzschildGraph
open Set Filter Topology
open scoped Topology InnerProductSpace Gradient ContDiff

private theorem lapse_identity {m : ℝ} (hm : 0 < m) {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hx : x ∈ exterior m) (hc : 0 < cone m H x) :
    lapse m H x ^2 = lapseSq m x + shiftCovector m H x (shift m H x) := by
  obtain ⟨hB,hN,_,_⟩ := exterior_parameters hm hx
  have hp : 0 < lapseSq m x * cone m H x / spatialFactor m x := div_pos (mul_pos hN hc) hB
  have he : fderiv ℝ H x (gradient H x) = ‖gradient H x‖^2 := by
    rw [←inner_gradient_left,real_inner_self_eq_norm_sq]
  unfold lapse normalScale shiftCovector shift
  rw [mul_pow,inv_pow,Real.sq_sqrt hp.le,map_smul,smul_eq_mul,he]
  field_simp
  unfold cone
  ring

/-- Given the static quotient metric and primitive, the original lapse/shift
splitting and first stationary Killing equation recover both prescribed tensors.
The static quotient, its primitive and stationarity are inputs on the open
exterior. The second fundamental form of the proposed embedding is a conclusion. -/
theorem recover_original_tensors {m : ℝ} (hm : 0 < m)
    (g K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ) (u H : SpatialPoint → ℝ)
    (X : SpatialPoint → SpatialPoint)
    (hu : ∀ y ∈ exterior m, 0 < u y)
    (hpos : ∀ y ∈ exterior m, ∀ v : SpatialPoint, v ≠ 0 → 0 < g y v v)
    (hstatic : ∀ y ∈ exterior m, ∀ v w, spatialFactor m y * ⟪v,w⟫_ℝ =
      g y v w + (g y (X y) v)*(g y (X y) w)/lapseSq m y)
    (hprimitive : ∀ y ∈ exterior m, ∀ v, g y (X y) v = -lapseSq m y*fderiv ℝ H y v)
    (hnorm : ∀ y ∈ exterior m, lapseSq m y = u y ^2-g y (X y) (X y))
    (hstationary : ∀ y ∈ exterior m, ∀ v w,
      shiftLie g (fun z => g z (X z)) y (X y) v w + 2*u y*K y v w = 0)
    (hs : ∀ y ∈ exterior m, ContDiffAt ℝ 2 H y) :
    IsEmbedding (fun y : exterior m => graph H y.val) ∧ ∀ x ∈ exterior m,
      0 < cone m H x ∧ ∀ v w, g x v w = metric m x (fderiv ℝ (graph H) x v) (fderiv ℝ (graph H) x w) ∧
        K x v w = -metric m x (unitNormal m H x) (graphAcceleration m H x v w) := by
  have hg (y : SpatialPoint) (hy : y ∈ exterior m) (v w : SpatialPoint) :
      g y v w = originalMetric m H y v w := by
    obtain ⟨_,hN,_,_⟩ := exterior_parameters hm hy
    have ha := hstatic y hy v w
    rw [hprimitive y hy,hprimitive y hy] at ha
    field_simp at ha
    change _ = spatialFactor m y*⟪v,w⟫_ℝ - lapseSq m y*fderiv ℝ H y v*fderiv ℝ H y w
    linarith only [ha]
  constructor
  · exact graph_embeds_on_exterior (fun y hy => (hs y hy).continuousAt.continuousWithinAt)
  intro x hx
  have hc := (spacelike_iff_cone hm hx H).mp (fun v hv => show 0 < originalMetric m H x v v by
    rw [←hg x hx]; exact hpos x hx v hv)
  obtain ⟨hu',_,hdual⟩ := time_splitting hm hx (H := H) hc
  have hX : X x = shift m H x := by
    by_contra hne
    let V := X x - shift m H x
    have hV : V ≠ 0 := sub_ne_zero.mpr hne
    have ht := hpos x hx V hV
    rw [hg x hx] at ht
    have hsub : originalMetric m H x V V = originalMetric m H x (X x) V - originalMetric m H x (shift m H x) V := by
      change spatialFactor m x*⟪X x -shift m H x,V⟫_ℝ - lapseSq m x*fderiv ℝ H x (X x-shift m H x)*fderiv ℝ H x V = _
      simp only [originalMetric,metric,tangent,inner_sub_left,map_sub]; ring
    rw [hsub,←hg x hx,hprimitive x hx,hdual] at ht
    simp [shiftCovector] at ht
  have huEq : u x = lapse m H x := by
    have ha := hnorm x hx
    rw [hprimitive x hx,hX] at ha
    have hb := lapse_identity hm hx (H := H) hc
    unfold shiftCovector at hb
    nlinarith only [ha,hb,hu x hx,hu']
  have hopen : IsOpen (exterior m) := isOpen_lt continuous_const continuous_norm
  have hjet v w : fderiv ℝ (fun z => g z v w) x = fderiv ℝ (fun z => originalMetric m H z v w) x :=
    (show (fun z => g z v w) =ᶠ[𝓝 x] (fun z => originalMetric m H z v w) from
      Filter.mem_of_superset (hopen.mem_nhds hx) (fun y hy => hg y hy v w)).fderiv_eq
  have hβjet w : fderiv ℝ (fun z => g z (X z) w) x = fderiv ℝ (fun z => shiftCovector m H z w) x :=
    (show (fun z => g z (X z) w) =ᶠ[𝓝 x] (fun z => shiftCovector m H z w) from
      Filter.mem_of_superset (hopen.mem_nhds hx) (fun y hy => hprimitive y hy w)).fderiv_eq
  refine ⟨hc,fun v w => ⟨?_,?_⟩⟩
  · rw [graph_derivative ((hs x hx).differentiableAt (by norm_num)),graph_derivative ((hs x hx).differentiableAt (by norm_num))]
    exact hg x hx v w
  · apply stationary_recovers_graph_K hm hx hc (hs x hx) (K x) _ v w
    intro a b
    have h := hstationary x hx a b
    unfold shiftLie at h ⊢
    simpa only [hX,huEq,hjet,hβjet] using h

end JSPPenrose.SchwarzschildGraph

