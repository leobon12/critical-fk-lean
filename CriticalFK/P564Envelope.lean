import CriticalFK.S03DefsUnits
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! A bounded function of countably many keys, seen through the scales of the keys: its
upper envelope is measurable, dominates the function at every valid key, and converges
at each point where the function converges along all valid sequences of keys. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P564

variable {A S : Type*} [PseudoMetricSpace S]

/-- Scales of the valid keys at stage j. -/
def validScales (σ : ℕ → A → S) (V : ℕ → A → Prop) (j : ℕ) : Set S := {s | ∃ k, V j k ∧ σ j k = s}

/-- The valid keys come close to s. -/
def Approached (σ : ℕ → A → S) (V : ℕ → A → Prop) (s : S) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, ∃ k, V j k ∧ dist (σ j k) s < ε

def nearKey (σ : ℕ → A → S) (V : ℕ → A → Prop) (j : ℕ) (s : S) (k : A) : Prop :=
  V j k ∧ dist (σ j k) s < Metric.infDist s (validScales σ V j) + 1 / ((j:ℝ) + 1)

def envelope (σ : ℕ → A → S) (V : ℕ → A → Prop) (G : ℕ → A → ℝ) (C : ℝ) (j : ℕ) (s : S) : ℝ :=
  ⨆ k : A, if nearKey σ V j s k then G j k else -C

variable {σ : ℕ → A → S} {V : ℕ → A → Prop} {G : ℕ → A → ℝ} {C : ℝ}

theorem term_le (hG : ∀ j k, |G j k| ≤ C) (j : ℕ) (s : S) (k : A) :
    (if nearKey σ V j s k then G j k else -C) ≤ C := by
  have := abs_le.1 (hG j k)
  split_ifs <;> linarith

theorem bdd (hG : ∀ j k, |G j k| ≤ C) (j : ℕ) (s : S) :
    BddAbove (range fun k : A => if nearKey σ V j s k then G j k else -C) :=
  ⟨C, by rintro _ ⟨k, rfl⟩; exact term_le hG j s k⟩

theorem envelope_abs_le (hC : 0 ≤ C) (hG : ∀ j k, |G j k| ≤ C) (j : ℕ) (s : S) :
    |envelope σ V G C j s| ≤ C := by
  rcases isEmpty_or_nonempty A with h | ⟨⟨k⟩⟩
  · simpa [envelope] using hC
  refine abs_le.2 ⟨?_, ?_⟩
  swap
  · have : Nonempty A := ⟨k⟩
    exact ciSup_le fun k => term_le hG j s k
  refine le_trans ?_ (le_ciSup (bdd hG j s) k)
  have := abs_le.1 (hG j k)
  split_ifs <;> linarith

theorem le_envelope (hG : ∀ j k, |G j k| ≤ C) {j : ℕ} {k : A} (hk : V j k) :
    G j k ≤ envelope σ V G C j (σ j k) := by
  have hn : nearKey σ V j (σ j k) k := by
    refine ⟨hk, ?_⟩
    rw [dist_self]
    have := Metric.infDist_nonneg (x := σ j k) (s := validScales σ V j)
    positivity
  have := le_ciSup (bdd (σ := σ) (V := V) hG j (σ j k)) k
  simpa [envelope, hn] using this

theorem measurable_envelope [Countable A] [MeasurableSpace S] [OpensMeasurableSpace S] (j : ℕ) :
    Measurable (envelope σ V G C j) := by
  refine Measurable.iSup fun k => Measurable.ite ?_ measurable_const measurable_const
  by_cases hk : V j k
  · simp only [nearKey, hk, true_and]
    exact (isOpen_lt (by fun_prop)
      ((Metric.continuous_infDist_pt _).add continuous_const)).measurableSet
  · simp [nearKey, hk]

theorem envelope_tendsto (hG : ∀ j k, |G j k| ≤ C) {s : S} {l : ℝ}
    (happ : Approached σ V s)
    (hl : ∀ a : ℕ → A, (∀ᶠ j in atTop, V j (a j)) →
      Tendsto (fun j => σ j (a j)) atTop (𝓝 s) → Tendsto (fun j => G j (a j)) atTop (𝓝 l))
    {y : ℕ → S} (hy : Tendsto y atTop (𝓝 s)) :
    Tendsto (fun j => envelope σ V G C j (y j)) atTop (𝓝 l) := by
  have hne : ∀ᶠ j in atTop, ∃ k, V j k := (happ 1 one_pos).mono fun j ⟨k, h, _⟩ => ⟨k, h⟩
  -- nearly maximal keys
  have hch : ∀ j, (∃ k, V j k) → ∃ k, nearKey σ V j (y j) k ∧
      envelope σ V G C j (y j) ≤ G j k + 1 / ((j:ℝ) + 1) := by
    rintro j ⟨k₀, hk₀⟩
    have hpos : (0:ℝ) < 1 / ((j:ℝ) + 1) := by positivity
    have hnear : ∃ k, nearKey σ V j (y j) k := by
      obtain ⟨_, ⟨k, hk, rfl⟩, hd⟩ := (Metric.infDist_lt_iff (s := validScales σ V j)
        ⟨_, k₀, hk₀, rfl⟩).1 (lt_add_of_pos_right (Metric.infDist (y j) (validScales σ V j)) hpos)
      exact ⟨k, hk, by rwa [dist_comm]⟩
    have : Nonempty A := ⟨k₀⟩
    obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup
      (show envelope σ V G C j (y j) - 1 / ((j:ℝ) + 1) < envelope σ V G C j (y j) by linarith)
    by_cases hn : nearKey σ V j (y j) k
    · exact ⟨k, hn, by simp only [hn, ite_true] at hk; linarith⟩
    · obtain ⟨k', hk'⟩ := hnear
      refine ⟨k', hk', ?_⟩
      simp only [hn, ite_false] at hk
      have := (abs_le.1 (hG j k')).1
      linarith
  let a : ℕ → A := fun j => if h : ∃ k, V j k then (hch j h).choose else
    (hne.exists.choose_spec).choose
  have ha : ∀ᶠ j in atTop, nearKey σ V j (y j) (a j) ∧
      envelope σ V G C j (y j) ≤ G j (a j) + 1 / ((j:ℝ) + 1) := by
    filter_upwards [hne] with j h
    simp only [a, h, dite_true]
    exact (hch j h).choose_spec
  have hdy : Tendsto (fun j => dist (y j) s) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hy
  have hj : Tendsto (fun j : ℕ => 1 / ((j:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hinf : Tendsto (fun j => Metric.infDist s (validScales σ V j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [happ ε hε] with j ⟨k, hk, hd⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    have hm : σ j k ∈ validScales σ V j := ⟨k, hk, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hm).trans_lt (by rwa [dist_comm])
  have hσ : Tendsto (fun j => σ j (a j)) atTop (𝓝 s) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hsum := ((hinf.add hdy).add hj).add hdy
    simp only [add_zero] at hsum
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hsum
    filter_upwards [ha] with j h
    have h1 := h.1.2
    have h2 := Metric.infDist_le_infDist_add_dist (s := validScales σ V j) (x := y j) (y := s)
    have h3 := dist_triangle (σ j (a j)) (y j) s
    linarith
  have hGa := hl a (ha.mono fun j h => h.1.1) hσ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGa
    (by simpa using hGa.add hj) ?_ (ha.mono fun j h => h.2)
  filter_upwards [ha] with j h
  have := le_ciSup (bdd (σ := σ) (V := V) hG j (y j)) (a j)
  simpa [envelope, h.1] using this

#print axioms envelope_tendsto
end CriticalFK.P564
