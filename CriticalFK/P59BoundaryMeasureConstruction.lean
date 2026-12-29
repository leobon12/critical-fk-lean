import CriticalFK.P59Probability
import QLE.XbTools

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open IGBlueprint.Lib.N76_1VagueLocal IGBlueprint.Lib.N76_1VagueCertificate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

def positiveTest (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun x => max (f x) 0, f.continuous.max continuous_const⟩

lemma positiveTest_support (f : C(ℝ, ℝ)) : tsupport (positiveTest f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  by_contra hn
  have he : f x = 0 := by simpa only [Function.mem_support, not_not] using hn
  exact hx (by simp [positiveTest, he])

lemma signed_limits_of_nonneg {O : Set ℝ} {m : ℝ → Ω → Measure ℝ}
    (hfin : ∀ K, IsCompact K → K ⊆ O → ∀ᶠ T in atTop, ∀ᵐ ω ∂P, m T ω K < ⊤)
    (hlim : ∀ f : C(ℝ, ℝ), HasCompactSupport f → tsupport f ⊆ O →
      (∀ x, 0 ≤ f x) → ∃ L : Ω → ℝ, Measurable L ∧
        TendstoInMeasure P (fun T ω => ∫ x, f x ∂m T ω) atTop L)
    (f : C(ℝ, ℝ)) (hc : HasCompactSupport f) (hO : tsupport f ⊆ O) :
    ∃ L : Ω → ℝ, Measurable L ∧ TendstoInMeasure P (fun T ω => ∫ x, f x ∂m T ω) atTop L := by
  have hp := positiveTest_support f
  have hn : tsupport (positiveTest (-f)) ⊆ tsupport f := by
    simpa only [ContinuousMap.coe_neg, tsupport_neg] using positiveTest_support (-f)
  obtain ⟨Lp, hpm, hpl⟩ := hlim (positiveTest f)
    (hc.of_isClosed_subset (isClosed_tsupport _) hp) (hp.trans hO) (fun x => le_max_right _ _)
  obtain ⟨Ln, hnm, hnl⟩ := hlim (positiveTest (-f))
    (hc.of_isClosed_subset (isClosed_tsupport _) hn) (hn.trans hO) (fun x => le_max_right _ _)
  refine ⟨fun ω => Lp ω - Ln ω, hpm.sub hnm, ?_⟩
  apply TendstoInMeasure.congr' ?_ (ae_of_all _ fun _ => rfl) (inMeasure_sub hpl hnl)
  filter_upwards [hfin _ hc hO] with T hT
  filter_upwards [hT] with ω hω
  have hip := integrable_of_testFun (positiveTest f).continuous
    (hc.of_isClosed_subset (isClosed_tsupport _) hp) ((measure_mono hp).trans_lt hω)
  have hin := integrable_of_testFun (positiveTest (-f)).continuous
    (hc.of_isClosed_subset (isClosed_tsupport _) hn) ((measure_mono hn).trans_lt hω)
  rw [← integral_sub hip hin]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change max (f x) 0 - max (-f x) 0 = f x
    by_cases hx : 0 ≤ f x
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith)]; ring

lemma ae_eventually_of_eventually_ae {Q : ℕ → Ω → Prop}
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Q n ω) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Q n ω := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have ha : ∀ᵐ ω ∂P, ∀ n, N ≤ n → Q n ω := ae_all_iff.2 fun n => by
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun ω hω _ => hω
    · exact ae_of_all _ fun ω hh => (hn hh).elim
  exact ha.mono fun ω hω => eventually_atTop.2 ⟨N, hω⟩

/-- A countable determining family produces one measurable positive measure.
The remaining tests are identified by uniqueness in probability. -/
lemma exists_measure_of_nonneg_limits {O : Set ℝ} (hO : IsOpen O)
    {m : ℝ → Ω → Measure ℝ} (hm : ∀ T, Measurable (m T))
    (hI : ∀ f : C(ℝ, ℝ), ∀ T, Measurable (fun ω => ∫ x, f x ∂m T ω))
    (hfin : ∀ K, IsCompact K → K ⊆ O → ∀ᶠ T in atTop, ∀ᵐ ω ∂P, m T ω K < ⊤)
    (hlim : ∀ f : C(ℝ, ℝ), HasCompactSupport f → tsupport f ⊆ O →
      (∀ x, 0 ≤ f x) → ∃ L : Ω → ℝ, Measurable L ∧
        TendstoInMeasure P (fun T ω => ∫ x, f x ∂m T ω) atTop L) :
    ∃ M : Ω → Measure ℝ, Measurable M ∧
      (∀ᵐ ω ∂P, M ω Oᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ O → M ω K < ⊤) ∧
      ∀ f : C(ℝ, ℝ), HasCompactSupport f → tsupport f ⊆ O →
        AEMeasurable (fun ω => ∫ x, f x ∂M ω) P ∧
        TendstoInMeasure P (fun T ω => ∫ x, f x ∂m T ω) atTop (fun ω => ∫ x, f x ∂M ω) := by
  obtain ⟨t, ht, htests⟩ := QLE.Xb.exists_tests hO
  let F : ℕ → C(ℝ, ℝ) := fun n => ⟨t n, (ht n).1⟩
  have hFlim (n : ℕ) := signed_limits_of_nonneg hfin hlim (F n) (ht n).2.1 (ht n).2.2
  choose L hLm hLl using hFlim
  obtain ⟨s, hs, ha⟩ := QLE.Xb.exists_seq hLl
  have hafin : ∀ᵐ ω ∂P, MoT.S03A2.LocFin O (fun n => m (s n) ω) := by
    obtain ⟨K, hK, hKO, hKm, hKi, hUnion, hCover⟩ := exists_compact_cover hO
    have hall : ∀ᵐ ω ∂P, ∀ j, ∀ᶠ n in atTop, m (s n) ω (K j) < ⊤ :=
      ae_all_iff.2 fun j => ae_eventually_of_eventually_ae (hs.eventually (hfin _ (hK j) (hKO j)))
    filter_upwards [hall] with ω hω
    intro B hB hBO
    obtain ⟨j, hj⟩ := hCover B hBO hB
    exact (hω j).mono fun n hn => (measure_mono hj).trans_lt hn
  let M : Ω → Measure ℝ := fun ω =>
    if h : ∃ μ, LocalVague O (fun n => m (s n) ω) μ then h.choose else 0
  have hMm : Measurable M := IGBlueprint.Lib.N76_1VagueReader.measurable_measure_choice hO
    (fun n => hm (s n)) (fun f hf _ _ n => hI ⟨f, hf⟩ (s n))
  have hMv : ∀ᵐ ω ∂P, LocalVague O (fun n => m (s n) ω) (M ω) := by
    filter_upwards [ha, hafin] with ω hω hfi
    have he : ∃ μ, LocalVague O (fun n => m (s n) ω) μ :=
      htests _ hfi (fun n => ⟨L n ω, hω n⟩)
    exact (show LocalVague O (fun n => m (s n) ω) (if h : ∃ μ,
        LocalVague O (fun n => m (s n) ω) μ then h.choose else 0) by
      rw [dif_pos he]; exact he.choose_spec)
  refine ⟨M, hMm, hMv.mono (fun ω hω => ⟨hω.1, fun K hK hKO => hω.2.1 K hKO hK⟩), ?_⟩
  intro f hc hfO
  obtain ⟨Lf, hLfm, hLf⟩ := signed_limits_of_nonneg hfin hlim f hc hfO
  have hseq : TendstoInMeasure P (fun n ω => ∫ x, f x ∂m (s n) ω) atTop
      (fun ω => ∫ x, f x ∂M ω) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hI f (s n)).aestronglyMeasurable)
      (hMv.mono fun ω hω => hω.2.2.2 f f.continuous hc hfO)
  have he : Lf =ᵐ[P] (fun ω => ∫ x, f x ∂M ω) := tendstoInMeasure_ae_unique (hLf.comp hs) hseq
  exact ⟨hLfm.aemeasurable.congr he,
    TendstoInMeasure.congr' (Eventually.of_forall fun T => ae_of_all _ fun _ => rfl) he hLf⟩

end CriticalFK.P59.Boundary
