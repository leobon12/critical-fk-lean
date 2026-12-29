import CriticalFK.P1987Join
import CriticalFK.P1987Sound
import CriticalFK.P1987Keys
import CriticalFK.P308Terminals

/-! P2092: words. A raw move as a real step whose two sides have the same length; the sides of a word seen through its raw moves;
the word of a list of pieces; a ring which is put together from the words of its slices. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1893 P1987
open P1957 (ix)
open P1986 (wl pz)

/-- Any disk of the perimeter p. -/
theorem fill_ex (p : ℕ) : ∃ C : S08.Filling, C.1 = p := by
  have : MeasureTheory.IsProbabilityMeasure (S03.criticalDisk p) := P308.criticalDisk_probability p
  have : Nonempty (S03.Disk p) := MeasureTheory.nonempty_of_isProbabilityMeasure (S03.criticalDisk p)
  exact ⟨⟨p, Classical.choice inferInstance⟩, rfl⟩
def fill (p : ℕ) : S08.Filling := (fill_ex p).choose
theorem fill_one (p : ℕ) : (fill p).1 = p := (fill_ex p).choose_spec

/-- A step with the raw move z; a ring step has as many inner as outer edges. -/
def stepOf (z : S08.RawMove) : F14.Step := if z.2 ≤ -2 then .bridge z.1 (-z.2 - 2).toNat else .face z.1 (List.replicate (z.2 + 2).toNat 1)

theorem forget_step (z : S08.RawMove) : S08.forgetStep (stepOf z) = z := by
  obtain ⟨s, d⟩ := z
  unfold stepOf S08.forgetStep
  split_ifs with h <;> simp only at h
  · exact Prod.ext rfl (show -(((-d - 2).toNat : ℕ) : ℤ) - 2 = d by omega)
  · refine Prod.ext rfl ?_
    change ((List.replicate (d + 2).toNat 1).length : ℤ) - 2 = d
    rw [List.length_replicate]; omega

theorem step_face {z : S08.RawMove} {s runs} (h : stepOf z = .face s runs) : 0 < runs.length ∧ runs.sum = runs.length := by
  unfold stepOf at h
  split_ifs at h with h1
  cases h
  rw [List.length_replicate, List.sum_replicate]
  exact ⟨by omega, by simp⟩

theorem ix_iff (s s' : F14.Side) : ix s = ix s' ↔ s = s' := by cases s <;> cases s' <;> simp [ix]

theorem part_forget (s : F14.Side) (l : List F14.Step) (k : ℕ) : part s (l.take k) = pz (l.map S08.forgetStep) (ix s) k := by
  unfold part pz
  rw [← List.map_take, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  simp only [Function.comp_apply, S08.forgetStep, ix_iff]
  congr

theorem dip_forget (s : F14.Side) (l : List F14.Step) : dip s l = wl (l.map S08.forgetStep) (ix s) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, h1, h2⟩ := P1986.wl_ex (l.map S08.forgetStep) (ix s)
    rw [h2, ← part_forget]; exact dip_le s l (by simpa using h1)
  · obtain ⟨t, h1, h2⟩ := dip_ex s l
    rw [h2, part_forget]; exact P1986.wl_le _ _ (by simpa using h1)

theorem part_ends (s : F14.Side) (l : List F14.Step) :
    part s l = match s with | .left => (wordEndpoint (l.map S08.forgetStep)).1 | .right => (wordEndpoint (l.map S08.forgetStep)).2 := by
  cases s <;>
  · simp only [part, wordEndpoint, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun e _ => by
      simp only [Function.comp_apply, S08.forgetStep]; congr)

/-! One step. -/

theorem part_one (s : F14.Side) (e : F14.Step) : part s [e] = if e.side = s then e.increment else 0 := by simp [part]

theorem dip_one (s : F14.Side) (e : F14.Step) : dip s [e] = min 0 (part s [e]) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · simpa using dip_le s [e] (t := 0) (by simp)
  · simpa using dip_le s [e] (t := 1) (by simp)
  · obtain ⟨t, h1, h2⟩ := dip_ex s [e]
    rw [h2]
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp
    · obtain rfl : t = 1 := by simp at h1; omega
      simp

/-! The word of a list of pieces. -/

section
variable {α : Type*} {L : List ℕ} {f : ℕ → List α} {w : ℕ → ℕ}

theorem word_length (h : ∀ j ∈ L, (f j).length = w j) : (L.flatMap f).length = (L.map w).sum := by
  rw [List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left h)

theorem word_cut (h : ∀ j ∈ L, (f j).length = w j) {q j : ℕ} (hq : L[q]? = some j) :
    ((L.flatMap f).drop ((L.take q).map w).sum).take (w j) = f j := by
  obtain ⟨hn, hj⟩ := List.getElem?_eq_some_iff.1 hq
  have h1 : L = L.take q ++ j :: L.drop (q + 1) := by rw [← hj, ← List.drop_eq_getElem_cons hn, List.take_append_drop]
  have h2 : L.flatMap f = (L.take q).flatMap f ++ (f j ++ (L.drop (q + 1)).flatMap f) := by
    conv_lhs => rw [h1]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [h2, ← word_length fun i hi => h i (List.mem_of_mem_take hi), List.drop_left, ← h j (List.mem_of_getElem? hq), List.take_left]

theorem word_get (h : ∀ j ∈ L, (f j).length = w j) {q j : ℕ} (hq : L[q]? = some j) {e : α} (he : f j = [e]) :
    (L.flatMap f)[((L.take q).map w).sum]? = some e := by
  have h1 := word_cut h hq
  have h2 : w j = 1 := by rw [← h j (List.mem_of_getElem? hq), he]; rfl
  rw [he, h2] at h1
  have h3 := congrArg (·[0]?) h1
  simpa [List.getElem?_take, List.getElem?_drop] using h3

/-- A word whose parts are known is the word of the pieces. -/
theorem word_eq {l : List α} (hl : l.length = (L.map w).sum) (h : ∀ q j, L[q]? = some j → (l.drop ((L.take q).map w).sum).take (w j) = f j) :
    l = L.flatMap f := by
  induction L generalizing l with
  | nil => simpa using hl
  | cons j L ih =>
    have h0 : l.take (w j) = f j := by simpa using h 0 j rfl
    rw [List.flatMap_cons, ← h0]
    conv_lhs => rw [← List.take_append_drop (w j) l]
    congr 1
    refine ih (by rw [List.length_drop, hl]; simp) fun q i hi => ?_
    have := h (q + 1) i (by simpa using hi)
    rwa [List.take_succ_cons, List.map_cons, List.sum_cons, ← List.drop_drop] at this

/-- Where a step of the word lies. -/
theorem word_mem (h : ∀ j ∈ L, (f j).length = w j) {t : ℕ} {e : α} (he : (L.flatMap f)[t]? = some e) :
    ∃ q j u, L[q]? = some j ∧ t = ((L.take q).map w).sum + u ∧ u < w j ∧ (f j)[u]? = some e := by
  induction L generalizing t with
  | nil => simp at he
  | cons j L ih =>
    rw [List.flatMap_cons] at he
    have hj := h j (by simp)
    rcases Nat.lt_or_ge t (f j).length with ht | ht
    · exact ⟨0, j, t, rfl, by simp, hj ▸ ht, by rwa [List.getElem?_append_left ht] at he⟩
    · rw [List.getElem?_append_right ht] at he
      obtain ⟨q, i, u, h1, h2, h3, h4⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) he
      exact ⟨q + 1, i, u, by simpa using h1, by rw [List.take_succ_cons, List.map_cons, List.sum_cons]; omega, h3, h4⟩

end

/-- **A ring from its slices.** S slices with the places [lo, hi) which do not meet, w their words. -/
theorem ring_ex (S : Finset ℕ) (lo hi : ℕ → ℕ) (w : ℕ → List ℕ) (h1 : ∀ i ∈ S, lo i < hi i) (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) :
    ∃ runs : List ℕ, runs.length = ∑ i ∈ S, (w i).length ∧ runs.sum = ∑ i ∈ S, (w i).sum ∧
      ∀ j ∈ S, (runs.drop (∑ i ∈ S.filter (fun i => hi i ≤ lo j), (w i).length)).take (w j).length = w j := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], by simp, by simp, by simp⟩
    obtain ⟨j, hj, hmax⟩ := S.exists_max_image lo hne
    obtain ⟨runs, g1, g2, g3⟩ := ih (S.erase j) (Finset.erase_ssubset hj) (fun i hi => h1 i (Finset.mem_of_mem_erase hi))
      fun i hi i' hi' => h2 i (Finset.mem_of_mem_erase hi) i' (Finset.mem_of_mem_erase hi')
    have h3 : ∀ i ∈ S, i ≠ j → hi i ≤ lo j := fun i hi' hne => (h2 i hi' j hj hne).resolve_right fun h => by
      have := hmax i hi'; have := h1 j hj; omega
    refine ⟨runs ++ w j, ?_, ?_, fun i hi' => ?_⟩
    · rw [List.length_append, g1, Finset.sum_erase_add _ _ hj]
    · rw [List.sum_append, g2, Finset.sum_erase_add _ _ hj]
    by_cases hij : i = j
    · subst hij
      have e : S.filter (fun i' => hi i' ≤ lo i) = S.erase i := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, h3 i' h.2 h.1⟩⟩
        rintro rfl
        have := h1 i' hj; have := h.2; omega
      rw [e, ← g1, List.drop_left, List.take_length]
    · have e : S.filter (fun i' => hi i' ≤ lo i) = (S.erase j).filter fun i' => hi i' ≤ lo i := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rintro rfl
        have := h1 i' hj; have := h1 i hi'; have := hmax i hi'; have := h.2; omega
      have h4 : i ∈ S.erase j := Finset.mem_erase.2 ⟨hij, hi'⟩
      have h5 := g3 i h4
      rw [e]
      set a := ∑ i' ∈ (S.erase j).filter fun i' => hi i' ≤ lo i, (w i').length with ha
      have h6 : a + (w i).length ≤ runs.length := by
        rw [g1, ha, add_comm, ← Finset.sum_insert (s := (S.erase j).filter fun i' => hi i' ≤ lo i) (a := i) (f := fun i' => (w i').length)]
        · refine Finset.sum_le_sum_of_subset (Finset.insert_subset h4 (Finset.filter_subset _ _))
        · intro h; have := (Finset.mem_filter.1 h).2; have := h1 i hi'; omega
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), h5]

end CriticalFK.P2092
