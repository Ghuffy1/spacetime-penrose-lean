import JSPPenrose.RegularChange
import JSPPenrose.NormalFrame

/-!
Relate the normalized lapse-square coordinates used by the formal proof
to the smooth functions of the null product in the single metric statement.
-/
noncomputable section
namespace OneMetric
open Manifold Set Filter
open JSPPenrose JSPPenrose.FixedProfileJet.ExhaustionData
open JSPPenrose.SchwarzschildGraph Robinson.Kruskal
open scoped ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E" => (V × ℝ)
variable {m : ℝ} {z : E}


universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X]

lemma capacity_range {s : ℝ} (hs : s < 1) : -1 < capacity s := by
  have hp := sub_pos.mpr hs
  have h : 0 < 1/(1-s) := by positivity
  have he : capacity s = PenroseSpec.Kruskal.law (1/(1-s)) := by
    rw [capacity_eq hs,PenroseSpec.Kruskal.law]
    field_simp
    ring
  rw [he]
  have hd : StrictMonoOn PenroseSpec.Kruskal.law (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) PenroseSpec.Kruskal.law_smooth.continuous.continuousOn ?_
    intro y hy
    rw [interior_Ici] at hy
    rw [(PenroseSpec.Kruskal.law_deriv y).deriv]
    exact mul_pos hy (Real.exp_pos _)
  have h₀ := hd (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
  simpa [PenroseSpec.Kruskal.law] using h₀

lemma relation {s : ℝ} (hs : s < 1) :
    PenroseSpec.Kruskal.radius (capacity s) = 1/(1-s) := by
  have hp := sub_pos.mpr hs
  apply PenroseSpec.Kruskal.radius_unique (capacity_range hs) (by positivity)
  rw [capacity_eq hs,PenroseSpec.Kruskal.law]
  field_simp
  ring

lemma cross_eq (m : ℝ) {s : ℝ} (hs : s < 1) :
    PenroseSpec.Kruskal.cross m (capacity s) = alpha m s := by
  rw [PenroseSpec.Kruskal.cross,relation hs,alpha,factor_square hs]
  rw [mul_comm (1/(1-s)) _,← mul_div_assoc,mul_one]

lemma angular_eq (m : ℝ) {s : ℝ} (hs : s < 1) :
    PenroseSpec.Kruskal.angular m (capacity s) = beta m s := by
  rw [PenroseSpec.Kruskal.angular,relation hs,beta,radiusOfNorm,← mul_div_assoc,mul_one]

lemma metric_eq (m : ℝ) {p : Space} {s : ℝ} (hs : s < 1) (he : PenroseSpec.Kruskal.value p = capacity s) :
    PenroseSpec.Kruskal.metric m p = bil m s := by
  rw [PenroseSpec.Kruskal.metric,he,cross_eq m hs,angular_eq m hs]
  rfl

lemma deriv_eq {s : ℝ} (hs : s < 1) (f g : ℝ → ℝ)
    (he : ∀ x < 1, f (capacity x) = g x)
    (hf : ContDiffAt ℝ ∞ f (capacity s)) :
    deriv g s = deriv f (capacity s)*slope s := by
  have hr := (hf.differentiableAt (by simp)).hasDerivAt.comp s (capacity_deriv hs)
  exact (hr.congr_of_eventuallyEq
    ((gt_mem_nhds hs).mono fun x hx => (he x hx).symm)).deriv

lemma variation_eq (m : ℝ) {p : Space} {s : ℝ} (hs : s < 1) (he : PenroseSpec.Kruskal.value p = capacity s)
    (u v w : Space) :
    PenroseSpec.Kruskal.variation m p u v w = changeNorm s p u * dot m s v w := by
  obtain ⟨hc,ha⟩ := PenroseSpec.Kruskal.smooth m (capacity_range hs)
  have h₁ := deriv_eq hs _ (alpha m) (fun _ hx => cross_eq m hx) hc
  have h₂ := deriv_eq hs _ (beta m) (fun _ hx => angular_eq m hx) ha
  rw [PenroseSpec.Kruskal.variation,he,PenroseSpec.Kruskal.tangentValue,PenroseSpec.pairing,dot,pair,changeNorm,h₁,h₂]
  have hn := slope_pos hs
  field_simp

lemma bending_eq (m : ℝ) (G : V → Space) {s : ℝ} {z : V} (hs : s < 1)
    (he : PenroseSpec.Kruskal.value (G z) = capacity s) (n : Space) (v : V) :
    PenroseSpec.Kruskal.bending m G z n v = Robinson.Patch.bending m G s z v n := by
  dsimp only [PenroseSpec.Kruskal.bending]
  rw [metric_eq m hs he,variation_eq m hs he,variation_eq m hs he]
  unfold Robinson.Patch.bending acceleration second vel
  ring


local notation "I₃" => 𝓡∂ 3
local notation "Tg" => TangentSpace I₃
variable {d : PenroseSpec.Data X} {A : X → Space} {p : X}

lemma at_point {G : V → Space} {c : X → V} {s : ℝ} {n : Space}
    (hc : PenroseSpec.chartAtPoint c p) (hg : ContDiffAt ℝ ∞ G (c p))
    (he : A =ᶠ[𝓝 p] G ∘ c) (hs : s < 1) (hcap : PenroseSpec.Kruskal.value (G (c p)) = capacity s)
    (hn : 0 < n.1.1 ∧ 0 < n.1.2) (hu : bil m s n n = -1)
    (ha : inner ℝ (G (c p)).2 n.2 = 0)
    (ho : ∀ v, bil m s n (fderiv ℝ G (c p) v) = 0)
    (ht : ∀ v, inner ℝ (G (c p)).2 (fderiv ℝ G (c p) v).2 = 0)
    (hforms : ∀ v w : Tg p,
      let a := mfderiv I₃ 𝓘(ℝ,V) c p v
      let b := mfderiv I₃ 𝓘(ℝ,V) c p w
      let d2 := fun u => Robinson.Patch.bending m G s (c p) u n
      d.g.inner p v w = bil m s (fderiv ℝ G (c p) a) (fderiv ℝ G (c p) b) ∧
      d.k p v w = (d2 a + d2 b - d2 (a+b))/4) : PenroseSpec.Kruskal.atPoint d m A p n := by
  have hev : A p = G (c p) := he.self_of_nhds
  have der (v : Tg p) : mfderiv I₃ 𝓘(ℝ,Space) A p v =
      fderiv ℝ G (c p) (mfderiv I₃ 𝓘(ℝ,V) c p v) := by
    rw [he.mfderiv_eq,mfderiv_comp _ (hg.contMDiffAt.mdifferentiableAt (by simp))
      (hc.1.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    rfl
  dsimp only [PenroseSpec.Kruskal.atPoint]
  have hcap' : PenroseSpec.Kruskal.value (A p) = capacity s := by rw [hev,hcap]
  rw [metric_eq m hs hcap']
  refine ⟨hn,hu,by rw [hev]; exact ha,?_,?_,c,G,hc,hg,he,?_⟩
  · intro v
    rw [der]
    rw [hev]
    exact ⟨ho _,ht _⟩
  · intro v w
    rw [der,der]
    exact (hforms v w).1
  · intro v w
    simp only [bending_eq m G hs hcap]
    exact (hforms v w).2

theorem at_horizon (h : PenroseSpec.horizonAt d m A p) :
    ∃ n, PenroseSpec.Kruskal.atPoint d m A p n := by
  obtain ⟨_,_,hu,_,c,G,n,hc,hg,he,_,h₁,h₂,ht,ha,hn,hw,hT⟩ := h
  have hp : PenroseSpec.Kruskal.value (G (c p)) = capacity 0 := by
    rw [← (show A p = G (c p) from he.self_of_nhds),PenroseSpec.Kruskal.value,hu,capacity,mul_zero,neg_zero]
  exact ⟨n,at_point hc hg he zero_lt_one hp ⟨h₁,h₂⟩ ht ha hn hw hT⟩


lemma coordinates_agree (hm : 0 < m) {H : V → ℝ} {x : V} (hx : m/2 < ‖x‖) :
    PenroseSpec.nullCoordinates m H x = immersion m H x := by
  have hz : m/2 < ρ (graph H x) := hx
  obtain ⟨_,hl,hs⟩ := bounds hm hz
  exact event_eq hm hl hs (H x) (direction (graph H x))

theorem at_exterior (hm : 0 < m) (h : PenroseSpec.exteriorAt d m A p) :
    ∃ n, PenroseSpec.Kruskal.atPoint d m A p n := by
  obtain ⟨c,H,n,hc,hx,hH,hA,ht,hu,ho,hT⟩ := h
  let z := graph H (c p)
  have hz : m/2 < ρ z := hx
  have hG : ContDiffAt ℝ ∞ (immersion m H) (c p) :=
    (regular hm hz).2.2.2.comp (c p) (graph_smooth hH)
  have he : A =ᶠ[𝓝 p] immersion m H ∘ c := by
    filter_upwards [hA,hc.1.continuousAt.norm.eventually (lt_mem_nhds hx)] with q hq hy
    exact hq.trans (coordinates_agree hm hy)
  have hcap : PenroseSpec.Kruskal.value (immersion m H (c p)) = capacity (ℓ m z ^ 2) :=
    (neg_mul _ _).symm.trans (radius_eq m (ℓ m z) z.2 (direction z))
  obtain ⟨hn,hf⟩ := future_normal hm hz n ht hu
  let u := fderiv ℝ (nullMap m) z n
  refine ⟨u,at_point hc hG he (bounds hm hz).2.2 hcap hf hn (angular hm hz n) ?_ ?_ ?_⟩
  · intro v
    unfold u z
    rw [push hm hx (hH.differentiableAt (by simp)),isometry hm hz]
    exact ho v
  · intro v
    rw [push hm hx (hH.differentiableAt (by simp))]
    exact angular hm hz _
  intro v w
  dsimp only
  constructor
  · rw [push hm hx (hH.differentiableAt (by simp)),push hm hx (hH.differentiableAt (by simp)),
      isometry hm hz,← graph_derivative (hH.differentiableAt (by simp)),
      ← graph_derivative (hH.differentiableAt (by simp))]
    exact (hT v w).1
  · let D := mfderiv I₃ 𝓘(ℝ,V) c p
    have hdiag (e : Tg p) :
        Robinson.Patch.bending m (immersion m H) (ℓ m z ^ 2) (c p) (D e) u = -2*d.k p e e := by
      change Robinson.Patch.bending m (immersion m H) (ℓ m (graph H (c p)) ^ 2) (c p)
        (D e) (fderiv ℝ (nullMap m) (graph H (c p)) n) = _
      rw [graph_change hm hx hH]
      have hj : d.k p e e = -metric m (c p) n (graphAcceleration m H (c p) (D e) (D e)) :=
        (hT e e).2
      rw [hj]
      ring
    rw [← map_add,hdiag,hdiag,hdiag]
    simp only [map_add,add_apply]
    rw [d.symm p w v]
    ring

theorem upgrade (d : PenroseSpec.Data X) (m : ℝ) (hr : PenroseSpec.positiveSlice d m) :
    PenroseSpec.Kruskal.realization d m := by
  obtain ⟨hm,A,hp,hc,hd,hi,ht,he,hb,_⟩ := hr
  have ha : ∀ p, ∃ n, PenroseSpec.Kruskal.atPoint d m A p n := by
    intro p
    by_cases hx : p ∈ (I₃).interior X
    · exact at_exterior hm (he p hx)
    · exact at_horizon (hb p (((I₃).isBoundaryPoint_iff_not_isInteriorPoint p).mpr hx))
  choose n hn using ha
  have hreg : ∀ p, -1 < PenroseSpec.Kruskal.value (A p) ∧ ‖(A p).2‖ = 1 := by
    intro p
    by_cases hx : p ∈ (I₃).interior X
    · obtain ⟨hl,hu,ho⟩ := ht p hx
      refine ⟨?_,ho⟩
      rw [PenroseSpec.Kruskal.value]
      linarith only [mul_neg_of_neg_of_pos hl hu]
    · obtain ⟨_,_,hh,ho,_⟩ := hb p (((I₃).isBoundaryPoint_iff_not_isInteriorPoint p).mpr hx)
      exact ⟨by rw [PenroseSpec.Kruskal.value,hh];norm_num,ho⟩
  refine ⟨hm,A,n,hp,hc,hd,hi,hreg,fun p h => ⟨(ht p h).1,(ht p h).2.1⟩,?_,
    PenroseSpec.Kruskal.normal_smooth hd hreg hn,hn⟩
  intro p h
  obtain ⟨hl,hu,hh,_⟩ := hb p h
  exact ⟨hl,hu,by rw [PenroseSpec.Kruskal.value,hh,neg_zero]⟩

end OneMetric
