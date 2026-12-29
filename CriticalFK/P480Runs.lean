import CriticalFK.I01DefsDiskSurgery
import CriticalFK.P73PeelingSums

/-! P480: words of bases which begin with a true letter are the run words of `I01.runWord`. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P480
open F14 S03

def blocks (runs : List ℕ) : List Bool := (runs.map (fun r => true :: List.replicate r false)).flatten

/-- The runs of a word, the first number counting the letters before the first true one. -/
def dec : List Bool → ℕ × List ℕ
  | [] => (0, [])
  | false :: v => ((dec v).1 + 1, (dec v).2)
  | true :: v => (0, (dec v).1 :: (dec v).2)

theorem dec_blocks (r : ℕ) (runs : List ℕ) : dec (List.replicate r false ++ blocks runs) = (r, runs) := by
  induction runs generalizing r with
  | nil => induction r with
    | zero => rfl
    | succ r ih => simp only [List.replicate_succ, List.cons_append, dec, ih]
  | cons a runs iha => induction r with
    | zero =>
      have : blocks (a :: runs) = true :: (List.replicate a false ++ blocks runs) := by simp [blocks]
      simp only [List.replicate_zero, List.nil_append, this, dec, iha]
    | succ r ih => simp only [List.replicate_succ, List.cons_append, dec, ih]

theorem blocks_dec (v : List Bool) : List.replicate (dec v).1 false ++ blocks (dec v).2 = v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · simp only [dec, List.replicate_succ, List.cons_append, ih]
    · have : blocks ((dec v).1 :: (dec v).2) = true :: (List.replicate (dec v).1 false ++ blocks (dec v).2) := by
        simp [blocks]
      simp only [dec, List.replicate_zero, List.nil_append, this, ih]

theorem blocks_inj {r s : List ℕ} (h : blocks r = blocks s) : r = s := by
  have h1 := dec_blocks 0 r
  have h2 := dec_blocks 0 s
  simp only [List.replicate_zero, List.nil_append] at h1 h2
  rw [h, h2] at h1
  exact (congrArg Prod.snd h1).symm

theorem blocks_length (runs : List ℕ) : (blocks runs).length = runs.length + runs.sum := by
  induction runs with
  | nil => rfl
  | cons a runs ih =>
    have : blocks (a :: runs) = true :: (List.replicate a false ++ blocks runs) := by simp [blocks]
    rw [this]; simp [ih]; omega

theorem blocks_count (runs : List ℕ) : (blocks runs).count true = runs.length := by
  induction runs with
  | nil => rfl
  | cons a runs ih =>
    have : blocks (a :: runs) = true :: (List.replicate a false ++ blocks runs) := by simp [blocks]
    rw [this]; simp [ih, List.count_replicate]

def orient (s : Side) (runs : List ℕ) : List ℕ := if s = .left then runs else runs.reverse

theorem orient_orient (s : Side) (runs : List ℕ) : orient s (orient s runs) = runs := by
  cases s <;> simp [orient]
theorem orient_length (s : Side) (runs : List ℕ) : (orient s runs).length = runs.length := by
  cases s <;> simp [orient]
theorem orient_sum (s : Side) (runs : List ℕ) : (orient s runs).sum = runs.sum := by
  cases s <;> simp [orient]

theorem runWord_eq (s : Side) (runs : List ℕ) : I01.runWord s runs = blocks (orient s runs) := rfl

theorem runWord_length (s : Side) (runs : List ℕ) : (I01.runWord s runs).length = runs.length + runs.sum := by
  rw [runWord_eq, blocks_length, orient_length, orient_sum]

theorem runWord_inj {s : Side} {r r' : List ℕ} (h : I01.runWord s r = I01.runWord s r') : r = r' := by
  rw [runWord_eq, runWord_eq] at h
  rw [← orient_orient s r, blocks_inj h, orient_orient]

theorem card_count (v : List Bool) (m : ℕ) (h : v.length = m) :
    (Finset.univ.filter (fun i : Fin m => v[(i.val : ℕ)]'(by omega) = true)).card = v.count true := by
  subst h
  induction v with
  | nil => rfl
  | cons b v ih =>
    have : (Finset.univ.filter (fun i : Fin (v.length + 1) => (b :: v)[i.val] = true)).card =
        (if b = true then 1 else 0) + (Finset.univ.filter (fun i : Fin v.length => v[i.val] = true)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Fin.sum_univ_succ]
      rfl
    refine Eq.trans this ?_
    rw [ih]
    cases b <;> simp; omega

/-- The base ring of a run vector. -/
theorem ring_of_runs (s : Side) (runs : List ℕ) (h : 0 < runs.length) :
    ∃ w : P73.BaseRing runs.length runs.sum, ∀ i : Fin (I01.runWord s runs).length,
      (I01.runWord s runs)[i] = w.val.val (Fin.cast (runWord_length s runs) i) := by
  have hl := runWord_length s runs
  refine ⟨⟨⟨fun i => (I01.runWord s runs)[i.val]'(by omega), ?_⟩, ?_⟩, fun i => rfl⟩
  · rw [card_count _ _ hl, runWord_eq, blocks_count, orient_length]
  · intro i hi
    have ho : 0 < (orient s runs).length := by rw [orient_length]; exact h
    obtain ⟨a, t, he⟩ := List.exists_cons_of_length_pos ho
    have hb : I01.runWord s runs = true :: (List.replicate a false ++ blocks t) := by
      rw [runWord_eq, he]; simp [blocks]
    simp only [hi, hb, List.getElem_cons_zero]

/-- Every base ring comes from exactly one run vector. -/
theorem runs_of_ring (s : Side) {k l : ℕ} (hk : 0 < k) (w : P73.BaseRing k l) :
    ∃ runs : List ℕ, runs.length = k ∧ runs.sum = l ∧ ∃ h : (I01.runWord s runs).length = k + l,
      ∀ i : Fin (I01.runWord s runs).length, (I01.runWord s runs)[i] = w.val.val (Fin.cast h i) := by
  let v := List.ofFn w.val.val
  have hv : v.length = k + l := by simp [v]
  have h0 : (dec v).1 = 0 := by
    have : ∃ t, v = true :: t := by
      cases he : v with
      | nil => rw [he] at hv; simp at hv; omega
      | cons b t =>
        have hb : v[0]'(by omega) = true := by
          simp only [v, List.getElem_ofFn]
          exact w.property _ rfl
        simp only [he, List.getElem_cons_zero] at hb
        exact ⟨t, by rw [hb]⟩
    obtain ⟨t, ht⟩ := this
    rw [ht]; rfl
  have hd := blocks_dec v
  rw [h0, List.replicate_zero, List.nil_append] at hd
  let runs := orient s (dec v).2
  have hw : I01.runWord s runs = v := by rw [runWord_eq, orient_orient, hd]
  have hc : v.count true = k := by
    rw [← card_count v _ hv]
    have := w.val.property
    simpa [v] using this
  have hr : runs.length = k := by rw [orient_length, ← blocks_count, hd, hc]
  have hs : (I01.runWord s runs).length = k + l := by rw [hw, hv]
  refine ⟨runs, hr, ?_, hs, ?_⟩
  · rw [runWord_length] at hs; omega
  · intro i
    have : (I01.runWord s runs)[i] = v[i.val]'(by rw [← hw]; exact i.isLt) := by
      simp only [Fin.getElem_fin, hw]
    rw [this]
    simp [v]
    rfl

end CriticalFK.P480
