import CriticalFK.P576Points
import CriticalFK.P575PlanDefs
import CriticalFK.P580Aperture
import CriticalFK.P576Deep
import CriticalFK.P576Dil

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

/-- One trace: a label which is inside between `r` and `(j+1) r` is crossed after `j r`. -/
lemma far_crossing (T : SegmentTrace) (H : ℤ) (f : Bool) {t j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 1 ≤ r)
    (hleft : ((j:ℝ)+1)*r < t) (hright : t + ((j:ℝ)+1)*r < T.steps.length)
    (hin : ∀ u m : ℕ, (u:ℤ) = t + S20.directionSign f * m → r ≤ m → (m:ℝ) ≤ ((j:ℝ)+1)*r →
      T.Inside H u) :
    (T.aperture H (!f) (startAt (!f) t r)).kind ≠ .none ∧
      (j:ℝ)*r ≤ |(t:ℝ) - (T.aperture H (!f) (startAt (!f) t r)).step| := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hc1 := Nat.le_ceil r
  have hc2 : (⌈r⌉₊:ℝ) ≤ ((j:ℝ)+1)*r := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hr)
    nlinarith
  have hjr : (j:ℝ)*r + 1 ≤ ((j:ℝ)+1)*r := by linarith
  cases f with
  | true =>
    have hI := hin (t+⌈r⌉₊) ⌈r⌉₊ (by simp [S20.directionSign]) hc1 hc2
    have hu : t + ⌈r⌉₊ ≤ T.steps.length := by
      have : ((t+⌈r⌉₊ : ℕ):ℝ) ≤ T.steps.length := by push_cast; linarith
      exact_mod_cast this
    simp only [Bool.not_true, startAt, Bool.false_eq_true, ite_false]
    have hk : (T.aperture H false (t+⌈r⌉₊)).kind ≠ .none := by
      have h0 : ¬ (¬ T.Inside H ((t+⌈r⌉₊ : ℕ)) ∨ T.steps.length < t+⌈r⌉₊) := by
        rintro (h | h)
        · exact h hI
        · omega
      simp only [SegmentTrace.aperture, h0, ite_false, Bool.false_eq_true]
      split <;> simp
    refine ⟨hk,?_⟩
    rcases P580.aperture_future_cases T (H := H) (t+⌈r⌉₊) with h | ⟨-,h,-⟩ | ⟨-,h1,-,h2,-⟩
    · exact absurd h hk
    · rw [h, abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · set v := (T.aperture H false (t+⌈r⌉₊)).step
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      by_contra hlt
      have hv : t ≤ v := by omega
      refine h2 (by
        have := hin (v+1) (v+1-t) (by simp only [S20.directionSign, ite_true]; omega) ?_ ?_
        · exact_mod_cast this
        · have : ⌈r⌉₊ ≤ v+1-t := by omega
          exact hc1.trans (by exact_mod_cast this)
        · rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  | false =>
    have htr : ⌈r⌉₊ ≤ t := by
      have : (⌈r⌉₊:ℝ) ≤ t := hc2.trans hleft.le
      exact_mod_cast this
    have hI := hin (t-⌈r⌉₊) ⌈r⌉₊ (by simp only [S20.directionSign, Bool.false_eq_true, ite_false]; omega)
      hc1 hc2
    have hu : t - ⌈r⌉₊ ≤ T.steps.length := by
      have h1 : (t:ℝ) ≤ T.steps.length := by nlinarith
      have : t ≤ T.steps.length := by exact_mod_cast h1
      omega
    simp only [Bool.not_false, startAt, ite_true]
    have hk : (T.aperture H true (t-⌈r⌉₊)).kind ≠ .none := by
      have h0 : ¬ (¬ T.Inside H ((t-⌈r⌉₊ : ℕ)) ∨ T.steps.length < t-⌈r⌉₊) := by
        rintro (h | h)
        · exact h hI
        · omega
      simp only [SegmentTrace.aperture, h0, ite_false, ite_true]
      split <;> simp
    refine ⟨hk,?_⟩
    refine le_trans ?_ (le_abs_self _)
    rcases P580.aperture_past_cases T (H := H) (t-⌈r⌉₊) with h | ⟨-,h,-⟩ | ⟨-,h1,-,h2,-⟩
    · exact absurd h hk
    · rw [h]; push_cast; linarith
    · set v := (T.aperture H true (t-⌈r⌉₊)).step
      by_contra hlt
      refine h2 (hin v (t-v) (by simp only [S20.directionSign, Bool.false_eq_true, ite_false]; omega)
        ?_ ?_)
      · have : ⌈r⌉₊ ≤ t-v := by omega
        exact hc1.trans (by exact_mod_cast this)
      · rw [Nat.cast_sub (by omega)]; linarith

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval φ : ℕ → ℕ} {ν : Measure (PassageArray c.moment)}

lemma reading_main (z : (HelperSample × (Fin c.moment → ℤ)) × ℤ) (n : ℕ) (a : Fin c.moment) :
    passageReading c (s n) z 0 a =
      { main := S20.observeTangent (labelPath z.1.1.main) (z.1.2 a) (levelTime c (s n) z.2)
          (levelPerimeter c (s n) z.2)
        aperture := apertureReading z.1.1 z.1.2 (levelTime c (s n) z.2)
          (levelPerimeter c (s n) z.2) a } := by
  simp only [passageReading, add_zero]; rfl

lemma near_main {d : ℕ} {x : BaseReading d} {Q : S20.IntegerPath → ℤ → ℝ → ℝ → Prop}
    (h : P580.Near x.main Q) : ∃ r₀ : ℝ, ∀ᶠ y in 𝓝 x, ∀ X t r P, r₀ ≤ r → 0 < P →
      S20.observeTangent X t r P = y.main → Q X t r P := by
  obtain ⟨r₀,-,h⟩ := h
  exact ⟨r₀, P574.continuous_main.continuousAt.eventually h⟩

theorem aperture_far (hbuf : buffers.Admissible) (hs : S20.AdmissibleSequence c s)
    (hl : LiftFacts c buffers s interval) (hf : PersistentFailure c buffers s interval)
    (hν : IsPassageExtraction c buffers s interval φ ν) (a : Fin c.moment) :
    ∀ᵐ w ∂ν, S20.ExactlyOnePositive (w 0 a).main →
      (P575.selected (w 0 a)).crossing = ∞ ∧ (P575.selected (w 0 a)).kind ≠ .none := by
  filter_upwards [exists_sample_filter (fun n => measurable_of_countable _) hν.2.2 hν.2.1
    (hν.1.tendsto_atTop.eventually (typical_prob hs hl))
    (hν.1.tendsto_atTop.eventually (deep_null hs hf))] with w ⟨L,h1,h2,h3,h4⟩ he
  obtain ⟨hpos,-⟩ := half_spec he
  set b := positiveHalf (w 0 a).main with hb
  have hread : Tendsto (fun q : ℕ × ((HelperSample × (Fin c.moment → ℤ)) × ℤ) =>
      passageReading c (s (φ q.1)) q.2 0 a) L (𝓝 (w 0 a)) := by
    have hc : Continuous fun w : PassageArray c.moment => w 0 a := by fun_prop
    exact (hc.tendsto w).comp h3
  have hap : Continuous fun x : BaseReading c.moment => x.aperture b.coordinate (!b.forward) :=
    (continuous_apply _).comp ((continuous_apply _).comp
      (continuous_snd.comp (baseHomeo c.moment).continuous))
  have hred := (hap.tendsto _).comp hread
  obtain ⟨D,hD,hDs⟩ := P580.near_shape he.1 (dips := fun _ => False) (fun _ h => h.elim)
  obtain ⟨j₀,hj₀⟩ := hDs D hD le_rfl
  have hkey : ∀ j ≥ max j₀ 1, ∀ᶠ q in L,
      ((passageReading c (s (φ q.1)) q.2 0 a).aperture b.coordinate (!b.forward)).kind ≠ .none ∧
      ((j:ℕ) : ℝ≥0∞) ≤
        ((passageReading c (s (φ q.1)) q.2 0 a).aperture b.coordinate (!b.forward)).crossing := by
    intro j hj
    obtain ⟨M,hM,hMs⟩ := hj₀ j ((le_max_left _ _).trans hj)
    obtain ⟨r₀,hN⟩ := near_main ((hMs M le_rfl).and (P580.near_positive he.1.1 hpos j))
    filter_upwards [hread.eventually hN, h4, (hν.1.tendsto_atTop.comp h2).eventually
      (deep_placed (interval := interval) hbuf hs j (K := 2*M+4) (by linarith) r₀)] with q h5 h6 h7
    obtain ⟨ht,hP,hr⟩ := h7 q.2 h6 a
    simp only [Function.comp] at ht hP hr
    have hP0 : 0 < levelPerimeter c (s (φ q.1)) q.2.2 := zero_lt_one.trans_le hP.unit
    obtain ⟨hS,hpp⟩ := h5 _ _ _ _ hr hP0
      (congrArg BaseReading.main (reading_main q.2 (φ q.1) a)).symm
    rw [← ht] at hS hpp
    have hr0 : 0 < levelTime c (s (φ q.1)) q.2.2 := zero_lt_one.trans_le hP.time
    have hl1 := hP.left
    have hl2 := hP.right
    unfold S20.windowOuter at hl1 hl2
    have hfar := far_crossing q.2.1.1.trace (q.2.1.1.trace.label (q.2.1.2 a).toNat b.coordinate)
      b.forward ((le_max_right _ _).trans hj) hP.time (by exact_mod_cast hl1) (by
        have := P580.main_length q.2.1.1.main
        rw [show q.2.1.1.trace.steps.length = q.2.1.1.main.word.length from this]
        exact_mod_cast hl2)
      (fun u m hu hm1 hm2 => P580.inside_window hS hP b hpp le_rfl hu hm1 hm2)
    rw [reading_main]
    refine ⟨hfar.1,?_⟩
    show ((j:ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal |((q.2.1.2 a).toNat : ℝ) - (q.2.1.1.trace.aperture
      (q.2.1.1.trace.label (q.2.1.2 a).toNat b.coordinate) (!b.forward)
        (startAt (!b.forward) (q.2.1.2 a).toNat (levelTime c (s (φ q.1)) q.2.2))).step| /
      ENNReal.ofReal (levelTime c (s (φ q.1)) q.2.2)
    rw [← ENNReal.ofReal_div_of_pos hr0, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hr0).mpr hfar.2)
  constructor
  · by_contra hne
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hne
    have h5 := ge_of_tendsto (((continuous_fst.comp (continuous_snd.comp
      (apertureHomeo c.moment).continuous)).tendsto _).comp hred)
      ((hkey (max n (max j₀ 1)) (le_max_right _ _)).mono fun q hq => hq.2)
    refine absurd (hn.trans_le ((Nat.cast_le.mpr (le_max_left n (max j₀ 1))).trans h5)) ?_
    exact lt_irrefl _
  · exact (isClosed_discrete ({.none}ᶜ : Set S20.TransferKind)).mem_of_tendsto
      (((continuous_fst.comp (apertureHomeo c.moment).continuous).tendsto _).comp hred)
      ((hkey _ le_rfl).mono fun q hq => hq.1)

end CriticalFK.P576
