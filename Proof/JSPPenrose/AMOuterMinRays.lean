import JSPPenrose.AMOuterMinContact
import JSPPenrose.AMOuterMinCommon

/-! Subsequences of regular conormals select a single tangent trace of the limiting phase. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Curvature Curvature.Pinning
variable {x : SpatialPoint} {r A : ℝ} {Λ : ℕ → Set M} {q : ℕ → SpatialPoint}
    {F₀ : ℕ → M → ℝ}

theorem rays (hq : Tendsto q atTop (𝓝 x)) (ht : ∀ n, q n ∈ c.chart.target)
    (hf : ∀ n, RegularInterface D (Λ n) (c.chart.symm (q n)) (F₀ n)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ t δ u d,
      Rays D c (Λ ∘ i) (q ∘ i) x t δ u d ∧
      ∀ n, pullTrace D c (q (i n)) (u n) =
        D.levelTensorTrace (F₀ (i n)) (c.chart.symm (q (i n))) := by
  let A := fun n => fderiv ℝ (F₀ n ∘ c.chart.symm) (q n)
  let u := unitCo ∘ A
  have hn (n) : A n ≠ 0 := (hf n).coord_nonzero (ht n)
  have hu (n) : u n ∈ sphere (0:Co) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact unitCo_norm (hn _)
  obtain ⟨d,hd,i,hi,hl⟩ := (isCompact_sphere (0:Co) 1).tendsto_subseq hu
  have hd' : d ≠ 0 := by
    rw [mem_sphere,dist_zero_right] at hd
    exact norm_pos_iff.mp (hd.symm ▸ one_pos)
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have ha (n) : 0 < δ n := by unfold δ; positivity
  have hv : Lim δ 0 := tendsto_one_div_add_atTop_nhds_zero_nat
  choose t hp hb hh using fun n => (hf (i n)).hit (ht (i n)) (ha n)
  have hs := squeeze_zero (fun n => (hp n).le) hb hv
  refine ⟨i,hi,t,δ,u ∘ i,d,
    ⟨hh,fun n => (hf _).mem,hp,hs,ha,hv,hq.comp hi.tendsto_atTop,hl,hd'⟩,?_⟩
  intro n
  have h₀ := inv_ne_zero (norm_ne_zero_iff.mpr (hn (i n)))
  exact (pullTrace_scale D c _ h₀ _).trans (pullTrace_value D (ht _) (hf _).smooth)

theorem rays_limit [SigmaCompactSpace M] (B : Domain D K c x r)
    (H : Samples D K c x r A m) (hm : 0 < m)
    (hl : BinaryLimit D E Λ) (hΛ : ∀ n, Optimal D (Λ n))
    (hq : Tendsto q atTop (𝓝 x)) (ht : ∀ n, q n ∈ c.chart.target)
    (hf : ∀ n, RegularInterface D (Λ n) (c.chart.symm (q n)) (F₀ n)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ f, RegularInterface D E (c.chart.symm x) f ∧
      Lim (fun n => D.levelTensorTrace (F₀ (i n)) (c.chart.symm (q (i n))))
        (D.levelTensorTrace f (c.chart.symm x)) := by
  obtain ⟨i,hi,t,δ,u,d,R,he⟩ := rays hq ht hf
  have hi' := hi.tendsto_atTop
  obtain ⟨j,hj,ρ,G,a,e,σ,b,s,hb,h⟩ := B.facing H hm (fun n => hΛ (i n))
    (τ:=fun n => δ n * t n) (fun n => mul_pos (R.positive n) (R.pos n))
    R.tends (Eventually.of_forall R.mem)
  have hj' := hj.tendsto_atTop
  obtain ⟨f,hf',hf''⟩ := h.trace_limit (R.subseq hj') hb B ((hl.subseq hi').subseq hj')
  refine ⟨i,hi,f,hf',?_⟩
  rw [← hf'']
  exact (pullTrace_limit D B.center R.nonzero R.tends R.normal).congr' (Eventually.of_forall he)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
