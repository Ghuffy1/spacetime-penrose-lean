module

public import EllipticPdes.Embedding.Morrey
public import EllipticPdes.Embedding.GagliardoNirenberg
public import EllipticPdes.Sobolev.WeakDerivClassical
public import EllipticPdes.Extension.Basic
public import EllipticPdes.Regularity.Local.WeakSolution

/-!
Continuous representatives of an L6 weak gradient give a genuine C1
representative of the original scalar. Morrey supplies its continuous
value representative and the continuous weak derivative theorem
identifies the actual Frechet derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_C1_representative_of_continuous_weak_gradient
    (center : EuclideanSpace ℝ (Fin 3)) {radius : ℝ} (hradius : 0 < radius)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (first : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hfirst : ∀ direction, ContinuousOn (first direction) (ball center radius))
    (hfirstAE : ∀ direction, first direction =ᵐ[volume.restrict (ball center radius)] graph direction.succ)
    (hfirstSix : ∀ direction : Fin 3, MemLp (graph direction.succ) 6 (volume.restrict (ball center radius))) :
    ∃ representative : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiffOn ℝ 1 representative (ball center radius) ∧
      (representative =ᵐ[volume.restrict (ball center radius)] graph 0) ∧
      ∀ point ∈ ball center radius, HasFDerivAt representative (gradCLM first point) point := by
  have hweak := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph
  obtain ⟨morreyConstant, hmorrey⟩ := morrey_ball (d := 3) (p := 6) (by norm_num)
    (by norm_num) center hradius
  obtain ⟨representative, hequal, hholder⟩ := hmorrey (graph 0)
    (fun direction => graph direction.succ) ((Lp.memLp (graph 0)).integrable (by norm_num))
    (fun direction => by simpa only [ENNReal.ofReal_ofNat] using hfirstSix direction) hweak
  have hexponent : 0 < morreyExponent 3 6 := by
    have hhalf : morreyExponent 3 6 = (1 / 2 : ℝ≥0) := by
      simpa only [Nat.cast_ofNat, show (2 : ℝ) * 3 = 6 by norm_num] using
        (morreyExponent_two_mul (d := 3) (by norm_num))
    rw [hhalf]
    norm_num
  have hcontinuous : ContinuousOn representative (ball center radius) := hholder.continuousOn hexponent
  have hfirstIntegrable (direction : Fin 3) : IntegrableOn (first direction) (ball center radius) volume :=
    ((Lp.memLp (graph direction.succ)).integrable (by norm_num)).congr (hfirstAE direction).symm
  have hfunctionIntegrable : IntegrableOn representative (ball center radius) volume :=
    ((Lp.memLp (graph 0)).integrable (by norm_num)).congr hequal.symm
  have hweakRepresentative := hweak.congr_ae hequal.symm (fun direction => (hfirstAE direction).symm)
  have hweakFrechet := (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
    hfunctionIntegrable.locallyIntegrableOn (fun direction => (hfirstIntegrable direction).locallyIntegrableOn)).mp
      hweakRepresentative
  have hderivative (point : EuclideanSpace ℝ (Fin 3)) (hpoint : point ∈ ball center radius) :
      HasFDerivAt representative (gradCLM first point) point :=
    hweakFrechet.hasFDerivAt hcontinuous (continuousOn_gradCLM hfirst) hpoint
  refine ⟨representative, ?_, hequal, hderivative⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun point hpoint => (hderivative point hpoint).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  apply (continuousOn_gradCLM hfirst).congr
  intro point hpoint
  exact (hderivative point hpoint).fderiv

end

end JSPPenrose
