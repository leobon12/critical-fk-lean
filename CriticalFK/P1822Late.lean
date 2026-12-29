import CriticalFK.P1822Under
import CriticalFK.P1819Axes
import CriticalFK.P1819Kind
import CriticalFK.P1691
import CriticalFK.P1692

/-! P1822: `LateRead` (A) from one statement about sequences of finite maps: below an entry or not is constant from some size on.
As in P1819: two sequences with one tree and the same marks are put alternately into one sequence. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1822
open I01 P1819

/-- A sequence of finite maps x j at the scales P j with a fine limit tree t, with marks m, which realizes the chart c. -/
structure Chain (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (m : MosaicMarks) : Prop where
  track : Track c P x t m
  fine : P560.Fine t
  weight : ∀ j, palmWeight (P j) (x j) ≠ 0

/-- Along every chain the caller e is below the entry from some size on, or it is not from some size on. -/
def Settles : Prop := ∀ c, P1621.Used c → ∀ P x t m, Chain c P x t m → ∀ (b : Fin c.blocks) (i : ℕ) (a e : S12.Address),
  (∀ᶠ j in atTop, Under c b i a (x j) (P j) m e) ∨ ∀ᶠ j in atTop, ¬ Under c b i a (x j) (P j) m e

theorem Chain.mix {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks}
    (h : Chain c P x t m) (h' : Chain c P' x' t m) : Chain c (mix P P') (mix x x') t m :=
  ⟨h.track.mix h'.track,h.fine,mix_all (S := fun p y => palmWeight p y ≠ 0) h.weight h'.weight⟩

theorem even_atTop : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
theorem odd_atTop : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
theorem mix_even {E : Type*} (u w : ℕ → E) (n : ℕ) : mix u w (2 * n) = u n := by simp [mix]
theorem mix_odd {E : Type*} (u w : ℕ → E) (n : ℕ) : mix u w (2 * n + 1) = w n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [mix, h1, h2]

/-- Two chains with one tree and the same marks agree. -/
theorem agree (hS : Settles) {c : FiniteChartCode} (hc : P1621.Used c) {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {t : S12.PrimaryInput}
    {m : MosaicMarks} (h : Chain c P x t m) (h' : Chain c P' x' t m) (b : Fin c.blocks) (i : ℕ) (a e : S12.Address)
    (h1 : ∀ᶠ j in atTop, Under c b i a (x j) (P j) m e) : ∀ᶠ j in atTop, Under c b i a (x' j) (P' j) m e := by
  rcases hS c hc _ _ _ _ (h.mix h') b i a e with h2 | h2
  · exact (odd_atTop.eventually h2).mono fun n hn => by simpa only [mix_odd] using hn
  · obtain ⟨n,h3,h4⟩ := ((even_atTop.eventually h2).and h1).exists
    simp only [mix_even] at h3
    exact absurd h4 h3

/-- The Borel form of a chain. -/
def Links (c : FiniteChartCode) (B : Set S12.PrimaryInput) (P : ℕ → ℝ) (q : P1819.Data) : Prop :=
  Sound c B P q ∧ ∀ j, palmWeight (P j) (q.1 j) ≠ 0

theorem links_measurable (c : FiniteChartCode) {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (P : ℕ → ℝ) :
    Measurable (Links c B P) := by
  refine (sound_measurable c hB P).and (Measurable.forall fun j => ?_)
  have h : Measurable fun q : P1819.Data => palmWeight (P j) (q.1 j) :=
    (P505.palmWeight_measurable (P j)).comp ((measurable_pi_apply j).comp measurable_fst)
  exact measurableSet_setOfPred.1 (h (measurableSet_singleton 0)).compl

theorem Links.chain {c : FiniteChartCode} {B : Set S12.PrimaryInput} (hg : ∀ t ∈ B, P560.Fine t ∧ P1819.Apart t) {P : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) {q : P1819.Data} (h : Links c B P q) : Chain c P q.1 q.2.1 q.2.2 :=
  ⟨Sound.track (fun t ht => ⟨(hg t ht).1.good,(hg t ht).2⟩) hP h.1,(hg _ h.1.1).1,h.2⟩

/-- **One Borel set for two lists of scales.** -/
theorem late_reader (hS : Settles) {c : FiniteChartCode} (hc : P1621.Used c) {Q : Bool → ℕ → ℝ} (hQ : ∀ b, Tendsto (Q b) atTop atTop)
    {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (hg : ∀ t ∈ B, P560.Fine t ∧ P1819.Apart t) (b : Fin c.blocks) (i : ℕ)
    (a e : S12.Address) : ∃ Φ : S12.PrimaryInput × MosaicMarks → Bool, Measurable Φ ∧ ∀ s (q : P1819.Data), Links c B (Q s) q →
      ((∀ᶠ j in atTop, Under c b i a (q.1 j) (Q s j) q.2.2 e) ↔ Φ q.2 = true) := by
  have hD : MeasurableSet {z : Bool × P1819.Data | Links c B (Q z.1) z.2} :=
    measurableSet_setOfPred.2 (bool_measurable fun s => links_measurable c hB (Q s))
  let F : ℕ → Bool × P1819.Data → Bool := fun j z => decide (Under c b i a (z.2.1 j) (Q z.1 j) z.2.2.2 e)
  have hF : ∀ j, Measurable (F j) := fun j => by
    refine bool_measurable (f := fun s (q : P1819.Data) => decide (Under c b i a (q.1 j) (Q s j) q.2.2 e)) fun s => ?_
    have h1 : Measurable fun q : P1819.Data => (q.1 j,q.2.2) := ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd.snd
    exact (measurable_of_countable fun p : Prop => decide p).comp ((under_measurable c b i a e (Q s j)).comp h1)
  have lim : ∀ (z : Bool × P1819.Data) (w : Bool), Tendsto (fun j => F j z) atTop (𝓝 w) ↔ ∀ᶠ j in atTop, F j z = w := fun z w => by
    rw [nhds_discrete, tendsto_pure]
  obtain ⟨Φ,hΦ,h⟩ := limit_factor hD hF (X := fun z => z.2.2) measurable_snd.snd
    (fun z hz => by
      rcases hS c hc _ _ _ _ (Links.chain hg (hQ _) hz) b i a e with h | h
      · exact ⟨true,(lim _ _).2 (h.mono fun j hj => decide_eq_true hj)⟩
      · exact ⟨false,(lim _ _).2 (h.mono fun j hj => decide_eq_false hj)⟩)
    (fun z hz z' hz' hX v w hv hw => by
      have h1 := Links.chain hg (hQ _) hz
      have h2 := Links.chain hg (hQ _) hz'
      have hX' : z.2.2 = z'.2.2 := hX
      rw [← hX'] at h2
      rw [lim] at hv hw
      have hw' : ∀ᶠ j in atTop, decide (Under c b i a (z'.2.1 j) (Q z'.1 j) z.2.2.2 e) = w := by rw [hX']; exact hw
      cases v <;> cases w
      · rfl
      · obtain ⟨j,h3,h4⟩ := (hv.and (agree hS hc h2 h1 b i a e (hw'.mono fun j hj => of_decide_eq_true hj))).exists
        exact absurd h4 (of_decide_eq_false h3)
      · obtain ⟨j,h3,h4⟩ := (hw'.and (agree hS hc h1 h2 b i a e (hv.mono fun j hj => of_decide_eq_true hj))).exists
        exact absurd h4 (of_decide_eq_false h3)
      · rfl)
  refine ⟨Φ,hΦ,fun s q hq => ?_⟩
  have h1 := (lim _ _).1 (h (s,q) hq)
  constructor
  · intro h2
    obtain ⟨j,h3,h4⟩ := (h1.and h2).exists
    exact h3.symm.trans (decide_eq_true h4)
  · intro h2
    exact h1.mono fun j hj => of_decide_eq_true (hj.trans h2)

end CriticalFK.P1822
