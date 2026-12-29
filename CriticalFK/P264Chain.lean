import CriticalFK.P264Seq
import CriticalFK.P34Switch

/-! Strings of completed switches along a sequence of independent moves: a union bound over
the durations. Every switch starts a fresh sequence. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P264

/-- The word `w` of length `d` is one completed switch of the coordinate `a`. -/
def compSet (a : F14.Side) (d : ℕ) : Set (Fin d → S08.RawMove) :=
  {w | 0 < d ∧ S09.rawCoordinate w a d = -1 ∧ ∀ k < d, 0 ≤ S09.rawCoordinate w a k}

def comp (a : F14.Side) (d : ℕ) (w : ℕ → S08.RawMove) : Prop :=
  (fun i : Fin d => w i) ∈ compSet a d

/-- Consecutive completed switches with the durations `l`, the side changes each time. -/
def chain : F14.Side → List ℕ → (ℕ → S08.RawMove) → Prop
  | _, [], _ => True
  | a, d :: l, w => comp a d w ∧ chain a.other l (shift d w)

lemma measurableSet_words {d : ℕ} (s : Set (Fin d → S08.RawMove)) : MeasurableSet s :=
  (Set.to_countable _).measurableSet

lemma measurableSet_chain (l : List ℕ) : ∀ a, MeasurableSet {w | chain a l w} := by
  induction l with
  | nil => intro a; simp [chain]
  | cons d l ih =>
    intro a
    exact (measurable_word d (measurableSet_words (compSet a d))).inter
      (measurable_shift d (ih a.other))

/-- There is a string of `k` completed switches. -/
def someChain (k : ℕ) (a : F14.Side) : Set (ℕ → S08.RawMove) :=
  {w | ∃ l : List ℕ, l.length = k ∧ chain a l w}

/-- There is a string of `k` completed switches, one of them longer than `x`. -/
def longChain (k : ℕ) (x : ℝ) (a : F14.Side) : Set (ℕ → S08.RawMove) :=
  {w | ∃ l : List ℕ, l.length = k ∧ chain a l w ∧ ∃ d ∈ l, x ≤ (d : ℝ)}

lemma measurableSet_someChain (k : ℕ) (a : F14.Side) : MeasurableSet (someChain k a) := by
  have : someChain k a = ⋃ l : List ℕ, {w | l.length = k ∧ chain a l w} := by
    ext w; simp [someChain]
  rw [this]
  exact .iUnion fun l => (MeasurableSet.const _).inter (measurableSet_chain l a)

lemma measurableSet_longChain (k : ℕ) (x : ℝ) (a : F14.Side) :
    MeasurableSet (longChain k x a) := by
  have : longChain k x a = ⋃ l : List ℕ,
      {w | l.length = k ∧ chain a l w ∧ ∃ d ∈ l, x ≤ (d : ℝ)} := by
    ext w; simp [longChain]
  rw [this]
  exact .iUnion fun l => (MeasurableSet.const _).inter
    ((measurableSet_chain l a).inter (MeasurableSet.const _))

variable (ν : Measure S08.RawMove) [IsProbabilityMeasure ν]

/-- Mass of the switches of duration `d`. -/
def compMass (a : F14.Side) (d : ℕ) : ℝ≥0∞ := (Measure.pi fun _ : Fin d => ν) (compSet a d)

lemma comp_split (a : F14.Side) (d : ℕ) {A : Set (ℕ → S08.RawMove)} (hA : MeasurableSet A) :
    seqLaw ν {w | comp a d w ∧ shift d w ∈ A} = compMass ν a d * seqLaw ν A :=
  split_mass ν d (measurableSet_words _) hA

variable {ν} {ρ : ℝ≥0∞} (hρ : ∀ a, ∑' d, compMass ν a d ≤ ρ)

include hρ in
lemma someChain_mass (k : ℕ) : ∀ a, seqLaw ν (someChain k a) ≤ ρ ^ k := by
  induction k with
  | zero => intro a; simpa using prob_le_one
  | succ k ih =>
    intro a
    have hsub : someChain (k + 1) a ⊆
        ⋃ d, {w | comp a d w ∧ shift d w ∈ someChain k a.other} := by
      rintro w ⟨l, hl, hc⟩
      obtain ⟨d, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      exact mem_iUnion.2 ⟨d, hc.1, l, by simpa using hl, hc.2⟩
    calc _ ≤ ∑' d, seqLaw ν {w | comp a d w ∧ shift d w ∈ someChain k a.other} :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ = ∑' d, compMass ν a d * seqLaw ν (someChain k a.other) :=
          tsum_congr fun d => comp_split ν a d (measurableSet_someChain _ _)
      _ ≤ ρ * ρ ^ k := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul' (hρ a) (ih _)
      _ = _ := (pow_succ' _ _).symm

include hρ in
lemma longChain_mass {x : ℝ} {T : ℝ≥0∞}
    (hT : ∀ a, ∑' d : ℕ, (if x ≤ (d : ℝ) then compMass ν a d else 0) ≤ T) (k : ℕ) :
    ∀ a, seqLaw ν (longChain (k + 1) x a) ≤ (k + 1) * ρ ^ k * T := by
  have step (k : ℕ) (a) : seqLaw ν (longChain (k + 1) x a) ≤
      T * ρ ^ k + ρ * ⨆ b, seqLaw ν (longChain k x b) := by
    have hsub : longChain (k + 1) x a ⊆
        (⋃ d : ℕ, {w | x ≤ (d : ℝ) ∧ comp a d w ∧ shift d w ∈ someChain k a.other}) ∪
        ⋃ d, {w | comp a d w ∧ shift d w ∈ longChain k x a.other} := by
      rintro w ⟨l, hl, hc, e, he, hx⟩
      obtain ⟨d, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      have hl' : l.length = k := by simpa using hl
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl (mem_iUnion.2 ⟨e, hx, hc.1, l, hl', hc.2⟩)
      · exact Or.inr (mem_iUnion.2 ⟨d, hc.1, l, hl', hc.2, e, he, hx⟩)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · refine (measure_iUnion_le _).trans ?_
      calc _ ≤ ∑' d : ℕ, (if x ≤ (d : ℝ) then compMass ν a d else 0) * ρ ^ k := by
            refine ENNReal.tsum_le_tsum fun d => ?_
            split_ifs with hd
            · simp only [hd, true_and]
              rw [comp_split ν a d (measurableSet_someChain _ _)]
              exact mul_le_mul' le_rfl (someChain_mass hρ k _)
            · simp [hd]
        _ ≤ _ := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul' (hT a) le_rfl
    · refine (measure_iUnion_le _).trans ?_
      calc _ = ∑' d, compMass ν a d * seqLaw ν (longChain k x a.other) :=
            tsum_congr fun d => comp_split ν a d (measurableSet_longChain _ _ _)
        _ ≤ _ := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_mul' (hρ a) (le_iSup (fun b => seqLaw ν (longChain k x b)) a.other)
  induction k with
  | zero =>
    intro a
    have h0 : ∀ b, seqLaw ν (longChain 0 x b) = 0 := fun b => by
      have : longChain 0 x b = ∅ := by
        ext w
        simp only [longChain, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨l, hl, -, d, hd, -⟩
        rw [List.length_eq_zero_iff.1 hl] at hd
        simp at hd
      rw [this, measure_empty]
    simpa [h0] using step 0 a
  | succ k ih =>
    intro a
    calc _ ≤ _ := step (k + 1) a
      _ ≤ T * ρ ^ (k + 1) + ρ * ((k + 1) * ρ ^ k * T) := by
          gcongr; exact iSup_le ih
      _ = _ := by push_cast; ring

/-- Reading a string of `S09` along the sequence. -/
lemma chain_of_switchString {n : ℕ} (w : ℕ → S08.RawMove) (k : ℕ) :
    ∀ (a : Fin (k + 1) → F14.Side) (t : Fin (k + 1) → ℕ),
      S09.switchString (fun i : Fin n => w i) a t →
      ∃ l : List ℕ, l.length = k ∧ chain (a 0) l (shift (t 0) w) ∧ t 0 + l.sum = t (Fin.last k) := by
  induction k with
  | zero => intro a t _; exact ⟨[], rfl, trivial, by simp⟩
  | succ k ih =>
    intro a t ⟨hm, h⟩
    obtain ⟨l, hl, hc, hs⟩ := ih (fun i => a i.succ) (fun i => t i.succ)
      ⟨fun i j hij => hm (Fin.succ_lt_succ_iff.2 hij), fun i => h i.succ⟩
    obtain ⟨ha, hlt, hle, he, hk⟩ := h 0
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at ha hlt hle he hk hc hs
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hcoord (j : ℕ) (hj : j ≤ d + 1) :
        S09.rawCoordinate (fun i : Fin (d + 1) => shift (t 0) w i) (a 0) j =
          S09.rawCoordinate (fun i : Fin n => w i) (a 0) (t 0 + j) -
            S09.rawCoordinate (fun i : Fin n => w i) (a 0) (t 0) := by
      rw [P34.coord_seq _ _ hj, P34.coord_seq _ _ (by omega), P34.coord_seq _ _ (by omega),
        Finset.sum_range_add]
      push_cast; simp [shift]
    refine ⟨(d + 1) :: l, by simp [hl], ⟨⟨by omega, ?_, fun j hj => ?_⟩, ?_⟩, ?_⟩
    · rw [hcoord _ le_rfl, show t 0 + (d + 1) = t 1 by omega, he]; ring
    · rw [hcoord _ hj.le]
      have := hk (t 0 + j) (by omega) (by omega)
      linarith
    · rw [← ha]
      convert hc using 1
      funext i; simp only [shift]; congr 1; omega
    · rw [List.sum_cons, ← Fin.succ_last, ← hs]; omega

/-- A long string has a long switch. -/
lemma longChain_of_sum {a : F14.Side} {l : List ℕ} {w : ℕ → S08.RawMove} (hc : chain a l w)
    (hl : 0 < l.length) {L : ℝ} (h : L ≤ (l.sum : ℝ)) :
    w ∈ longChain l.length (L / l.length) a := by
  refine ⟨l, rfl, hc, ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : ((l.map (fun d : ℕ => (d : ℝ))).sum) < (l.map (fun _ : ℕ => L / l.length)).sum := by
    refine List.sum_lt_sum_of_ne_nil (List.length_pos_iff.1 hl) _ _ fun d hd => hcon d hd
  have h2 : (0 : ℝ) < l.length := by exact_mod_cast hl
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_div_cancel₀ _ h2.ne'] at h1
  have h3 : ((l.map (fun d : ℕ => (d : ℝ))).sum) = (l.sum : ℝ) := by
    rw [Nat.cast_list_sum]
  linarith

end CriticalFK.P264
