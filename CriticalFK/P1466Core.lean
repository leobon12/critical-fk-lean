import CriticalFK.P1466Ball
import CriticalFK.P1466Marginal
import CriticalFK.P565Proposals
import CriticalFK.P705Fields
import Mathlib.Probability.Kernel.CondDistrib

/-! P1466: from the local kernel of the protected ball `hull` and the exhaustion by whole walls to the local law of the
buffer reader under the fixed disintegration `ordinaryGivenFields`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1466
open I01 P566

/-- The image of a disintegration is the conditional law. -/
theorem map_given {A F Y : Type} [MeasurableSpace A] [MeasurableSpace F] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {μ : Measure A} [IsFiniteMeasure μ] {f : A → F} (hf : Measurable f)
    {K : Kernel F A} [IsMarkovKernel K] (hK : μ.map (fun ω => (f ω,ω)) = (μ.map f).compProd K)
    {g : A → Y} (hg : Measurable g) : ∀ᵐ v ∂μ.map f, condDistrib g f μ v = (K v).map g := by
  have : IsMarkovKernel (K.map g) := Kernel.IsMarkovKernel.map _ hg
  have h : μ.map (fun ω => (f ω,g ω)) = (μ.map f).compProd (K.map g) := by
    have hm : Measurable fun ω => (f ω,ω) := hf.prodMk measurable_id
    rw [Measure.compProd_map hg, ← hK, Measure.map_map (measurable_id.prodMap hg) hm]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hf.aemeasurable hg.aemeasurable h] with v hv
  rw [hv, Kernel.map_apply _ hg]

/-- From the vector of the ball to the vector of the buffer. -/
def pick (v : ℕ → ℝ≥0∞ × ℝ≥0∞) : ℕ → ℝ≥0∞ × ℝ≥0∞ := fun q => v (supportCoordinate (Subtype.val '' buffer) q)

theorem pick_measurable : Measurable pick := Measurable.of_eval fun _ => measurable_pi_apply _

/-- The law of the reader: the local fields themselves, and the buffer part of a local law. -/
def readKernel {R : ℝ} (Q : Kernel (S15.LocalPair (ball R)) (ℕ → ℝ≥0∞ × ℝ≥0∞)) :
    Kernel (S15.LocalPair (ball R)) (LocalInput R) := (Kernel.id ×ₖ Q).map (Prod.map id pick)

theorem readKernel_markov {R : ℝ} (Q : Kernel (S15.LocalPair (ball R)) (ℕ → ℝ≥0∞ × ℝ≥0∞)) [IsMarkovKernel Q] :
    IsMarkovKernel (readKernel Q) := Kernel.IsMarkovKernel.map _ (measurable_id.prodMap pick_measurable)

theorem readKernel_apply {R : ℝ} (Q : Kernel (S15.LocalPair (ball R)) (ℕ → ℝ≥0∞ × ℝ≥0∞)) [IsMarkovKernel Q]
    (l : S15.LocalPair (ball R)) : readKernel Q l = (Q l).map fun v => (l,pick v) := by
  have hm : Measurable (Prod.map (id : S15.LocalPair (ball R) → _) pick) := measurable_id.prodMap pick_measurable
  rw [readKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  rfl

theorem protectedRead_eq {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : OrdinaryFieldSample Ω) :
    protectedRead x ξ i ω = pick ((supportedOrdinaryExperiment x ξ i).output hullCode ω) := by
  funext q
  have h := coordinate_hull q
  change _ = ((x.observations ξ i ω.1).lowerProfile (supportCoordinate (protectedBall hullCode) _),
    (x.observations ξ i ω.1).upperProfile (supportCoordinate (protectedBall hullCode) _))
  rw [protected_hull, h]
  rfl

theorem core (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hh : S10.U6_1h) (hgiven : OrdinaryGivenFields)
    (hext : OrdinaryFieldExtension_repaired) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (x : OrdinaryExtractions Ω) (ξ η : ℝ) (hη : 0 < η)
    (hexh : ∀ ε : ℝ, 0 < ε → ∃ R > (0 : ℝ), ENNReal.ofReal (1 - ε) ≤ (ordinaryFieldLaw x.val).map (ordinaryFields x.val)
      {F | ∃ wall side, S16.WholeWallAround F (protectedBall hullCode) (win (Metric.ball (0 : ℂ) R)) wall side})
    (hker : ∀ (i : ℤ) (U : Window), ∃ Q : Kernel (S15.LocalPair U) (ℕ → ℝ≥0∞ × ℝ≥0∞), IsMarkovKernel Q ∧
      ∀ᵐ F ∂(ordinaryFieldLaw x.val).map (ordinaryFields x.val), ∀ wall side,
        S16.WholeWallAround F (protectedBall hullCode) U wall side →
          (supportedOrdinaryExperiment x.val ξ i).kernel hullCode F = Q (S16.localFields U F)) :
    ∃ R : ℝ, Subtype.val '' closure buffer ⊆ points (ball R) ∧
      NullMeasurableSet (determined R) ((ordinaryFieldLaw x.val).map (ordinaryFields x.val)) ∧
      ENNReal.ofReal (1 - η) < (ordinaryFieldLaw x.val).map (ordinaryFields x.val) (determined R) ∧
      ∀ i : ℤ, ∃ J : Kernel (S15.LocalPair (ball R)) (LocalInput R),
        IsMarkovKernel J ∧ ∀ᵐ F ∂(ordinaryFieldLaw x.val).map (ordinaryFields x.val),
          F ∈ determined R →
            (ordinaryGivenFields x.val F).map (localRead x.val ξ i R) = J (S16.localFields (ball R) F) := by
  have hx := x.property.1
  have : IsProbabilityMeasure (ordinaryFieldLaw x.val) := (hext Ω x.val hx).2.2.1.2.1
  have hF := P545.ordinaryFields_measurable hx
  obtain ⟨R, -, hR⟩ := hexh (min (η / 2) (1 / 2)) (by positivity)
  have hdet : determined R = {F | ∃ wall side,
      S16.WholeWallAround F (protectedBall hullCode) (win (Metric.ball (0 : ℂ) R)) wall side} := by
    have hw : win (Metric.ball (0 : ℂ) R) = ball R := TopologicalSpace.Opens.ext Metric.isOpen_ball.interior_eq
    rw [determined_eq, hw, protected_hull]
    rfl
  rw [← hdet] at hR
  have hη2 := min_le_left (η / 2) (1 / 2 : ℝ)
  have hη3 := min_le_right (η / 2) (1 / 2 : ℝ)
  have hlt : ENNReal.ofReal (1 - η) < (ordinaryFieldLaw x.val).map (ordinaryFields x.val) (determined R) :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).trans_le hR
  refine ⟨R, ?_, ?_, hlt, fun i => ?_⟩
  · obtain ⟨F, hFR⟩ := nonempty_of_measure_ne_zero (zero_le.trans_lt hlt).ne'
    rw [determined_eq] at hFR
    exact closure_buffer_subset_hull.trans (P705.enclosed_subset hFR)
  · obtain ⟨E, hE, hJ⟩ := P705.enclosed_borel hh hull_compact (ball R)
    refine (hE.preimage measurable_snd).nullMeasurableSet.congr ?_
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable ((auxiliary_ac hC hU hx).ae_le hJ)] with F hF
    rw [determined_eq]
    exact propext (hF F.1).symm
  · obtain ⟨Q, hQ, hl⟩ := hker i (ball R)
    have hG := hgiven Ω x.val hx
    have := hG.1
    have ho : Measurable ((supportedOrdinaryExperiment x.val ξ i).output hullCode) := by
      have hm : Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x.val ξ i ω.1 :=
        (P545.ordinaryProfiles_measurable hx ξ i).comp measurable_fst
      exact Measurable.of_eval fun q => ((measurable_pi_apply _).comp hm.fst).prodMk
        ((measurable_pi_apply _).comp hm.snd)
    have hfin : IsFiniteMeasure (supportedOrdinaryExperiment x.val ξ i).law :=
      inferInstanceAs (IsFiniteMeasure (ordinaryFieldLaw x.val))
    have hk : (supportedOrdinaryExperiment x.val ξ i).kernel hullCode =
        condDistrib ((supportedOrdinaryExperiment x.val ξ i).output hullCode) (ordinaryFields x.val)
          (ordinaryFieldLaw x.val) := by
      unfold S16.FieldKernelExperiment.kernel
      exact dite_eq_left hfin
    refine ⟨readKernel Q, readKernel_markov Q, ?_⟩
    filter_upwards [hl, map_given hF hG.2 ho,
      P565.givenFields_support x.val hx.2.2.2.1 hx.2.2.2.2.1 hG] with F h1 h2 h3 hd
    rw [determined_eq] at hd
    obtain ⟨wall, side, hw⟩ := hd
    have h4 := h1 wall side (by rw [protected_hull]; exact hw)
    rw [hk, h2] at h4
    have hp : Measurable fun v : ℕ → ℝ≥0∞ × ℝ≥0∞ => (S16.localFields (ball R) F,pick v) :=
      measurable_const.prodMk pick_measurable
    rw [readKernel_apply, ← h4, Measure.map_map hp ho]
    refine Measure.map_congr ?_
    filter_upwards [h3] with ω hω
    simp only [localRead, hω, Function.comp_apply, protectedRead_eq]

end CriticalFK.P1466
