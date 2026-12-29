import CriticalFK.P488Tail
import CriticalFK.S08DefsConvergence

/-! P488: the late pieces of ONE valid word are small if the side sum dips early, does not rebound and there is no
thick ring. No probability here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

lemma word_split {b c : SideLengths} {w : List Step} (h : runLengths b w = some c) {i : ℕ} {x : Step}
    (hx : w[i]? = some x) : ∃ d e, runLengths b (w.take i) = some d ∧ lengthStep d x = some e ∧
      runLengths b (w.take (i + 1)) = some e := by
  have h1 : w.take (i + 1) = w.take i ++ [x] := by rw [List.take_add_one, hx]; rfl
  have h2 := h
  rw [← List.take_append_drop (i + 1) w, P163.runLengths_append, Option.bind_eq_some_iff] at h2
  obtain ⟨e, h3, -⟩ := h2
  have h4 := h3
  rw [h1, P163.runLengths_append, Option.bind_eq_some_iff] at h4
  obtain ⟨d, h5, h6⟩ := h4
  simp only [runLengths, Option.bind_eq_some_iff] at h6
  obtain ⟨e', h7, h8⟩ := h6
  obtain rfl := Option.some.inj h8
  exact ⟨d, _, h5, h7, h3⟩

lemma children_eq {w : List Step} : ∀ {b c : SideLengths}, runLengths b w = some c →
    childPerimeters b w = w.map Step.child ++ [c.perimeter] := by
  induction w with
  | nil => intro b c h; obtain rfl := Option.some.inj h; rfl
  | cons a w ih =>
    intro b c h
    simp only [runLengths, Option.bind_eq_some_iff] at h
    obtain ⟨d, h1, h2⟩ := h
    simp [childPerimeters, h1, ih h2]

lemma children_step {b c : SideLengths} {w : List Step} (h : runLengths b w = some c) {i : ℕ} {x : Step}
    (hx : w[i]? = some x) : (childPerimeters b w)[i]? = some x.child := by
  have hi := (List.getElem?_eq_some_iff.1 hx).1
  rw [children_eq h, List.getElem?_append_left (by simpa using hi)]
  simp [hx]

lemma children_cases {b c : SideLengths} {w : List Step} (h : runLengths b w = some c) {i p : ℕ}
    (hp : (childPerimeters b w)[i]? = some p) :
    (∃ x, w[i]? = some x ∧ x.child = p) ∨ (i = w.length ∧ p = c.perimeter) := by
  rw [children_eq h, List.getElem?_append] at hp
  split_ifs at hp with hi
  · left; simpa using hp
  · right
    simp only [List.length_map, not_lt] at hi hp
    have h1 := (List.getElem?_eq_some_iff.1 hp).1
    have h2 : i = w.length := by simp at h1; omega
    subst h2
    simpa [eq_comm] using hp

/-- A step whose piece is large, although the side sum is small before and after it, is a thick ring. -/
lemma child_lt {d e : SideLengths} {x : Step} (h : lengthStep d x = some e) {M : ℝ} {K : ℕ}
    (hd : (d.perimeter : ℝ) < M) (he : (e.perimeter : ℝ) < M) (hK : (K : ℝ) ≤ 2 * M) (hx : ¬ BadRing K x) :
    (x.child : ℝ) < 2 * M := by
  cases x with
  | bridge a j =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    have h2 : j ≤ d.perimeter := by rw [P160.get_perimeter d a]; omega
    have h3 : (j : ℝ) ≤ d.perimeter := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ d.perimeter := by positivity
    simp only [Step.child]; linarith
  | face a r =>
    have h1 := long_step h (m := r.length) rfl
    have h2 : (r.length : ℝ) ≤ e.perimeter := by exact_mod_cast h1
    simp only [Step.child]
    by_contra hc
    rw [not_lt] at hc
    refine hx ⟨by exact_mod_cast hK.trans hc, ?_⟩
    have h3 : (8 * r.length : ℝ) ≤ 7 * (r.sum : ℕ) := by
      have : (0 : ℝ) ≤ (r.sum : ℕ) := by positivity
      linarith
    exact_mod_cast h3

lemma stepTime_mono {P : ℝ} (hP : 1 < P) {i j : ℕ} (h : i ≤ j) : stepTime P i ≤ stepTime P j := by
  have := P163.clock_pos hP
  unfold stepTime
  gcongr

/-- After at most `k ^ 2` steps, but after time `h`, the side sum is at most `δ k`; from time `h` until then it is below
`ε k`. -/
def Dips (k : ℕ) (h δ ε : ℝ) (q : Word) : Prop :=
  ∃ i₀ ≤ k ^ 2, h < stepTime k i₀ ∧ (∃ c, runLengths q.1 (q.2.take i₀) = some c ∧ (c.perimeter : ℝ) ≤ δ * k) ∧
    ∀ i ≤ i₀, h < stepTime k i → ∀ c, runLengths q.1 (q.2.take i) = some c → (c.perimeter : ℝ) < ε * k

theorem late_small {q : Word} (hq : (runLengths q.1 q.2).isSome) {k K : ℕ} (hk : 1 < k) {h δ ε : ℝ}
    (hd : Dips k h δ ε q) (hK : (K : ℝ) ≤ 2 * (ε * k)) (h1 : ¬ Rebound (δ * k) (ε * k) q)
    (h2 : ¬ ∃ i < k ^ 2, ∃ x, q.2[i]? = some x ∧ BadRing K x) (h3 : ¬ LateThick K (δ * k) q) :
    ∀ i p : ℕ, (childPerimeters q.1 q.2)[i]? = some p → h < stepTime k i → (p : ℝ) < 2 * (ε * k) := by
  intro i p hp hi
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨i₀, h4, -, ⟨c₀, h5, h6⟩, h7⟩ := hd
  have hP : (1 : ℝ) < k := by exact_mod_cast hk
  have per : ∀ j, h < stepTime k j → ∀ d, runLengths q.1 (q.2.take j) = some d → (d.perimeter : ℝ) < ε * k := by
    intro j hj d hd
    rcases le_total j i₀ with h8 | h8
    · exact h7 j h8 hj d hd
    · by_contra hc
      exact h1 ⟨i₀, j, c₀, d, h8, h5, hd, h6, not_lt.1 hc⟩
  rcases children_cases hc hp with ⟨x, hx, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨d, e, hd, he, he'⟩ := word_split hc hx
    refine child_lt he (per i hi d hd) (per (i + 1) (hi.trans_le (stepTime_mono hP (by omega))) e he') hK fun hb => ?_
    rcases lt_or_ge i i₀ with h8 | h8
    · exact h2 ⟨i, h8.trans_le h4, x, hx, hb⟩
    · exact h3 ⟨i₀, i, c₀, x, h8, h5, h6, hx, hb⟩
  · have h8 := per _ hi c (by rwa [List.take_length])
    have h9 : (0 : ℝ) ≤ c.perimeter := by positivity
    linarith

end CriticalFK.P488
#print axioms CriticalFK.P488.late_small
