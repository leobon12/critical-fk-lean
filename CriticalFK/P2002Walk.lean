import CriticalFK.P1948Cert
import CriticalFK.P2002Corner

/-! P2002: one finite exploration, cut at the detachments of a finite set F of children. Every corner of the disk lies in a child of F or in a
window between two neighbours of F. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2002
open I01 P1948

section
variable {k : ℕ} (x : FiniteSample k)

/-- The window (i,i') has its ends in F and no child of F is detached inside. -/
def Clean (d : FanCaller (ST1.representative x.1.1)) (F : Finset ℕ) (i i' : Option ℕ) : Prop :=
  (∀ n ∈ i, n ∈ F) ∧ (∀ n ∈ i', n ∈ F) ∧ ∀ m ∈ F, ∀ l, Out x d m l → ¬ (Past x d i l ∧ Ahead x d i' l)

end

theorem pick_low (F : Finset ℕ) (I : ℕ → ℕ) (l : ℕ) :
    ∃ i : Option ℕ, (∀ n ∈ i, n ∈ F ∧ I n < l) ∧ ∀ m ∈ F, I m < l → ∃ n ∈ i, I m ≤ I n := by
  rcases (F.filter fun m => I m < l).eq_empty_or_nonempty with h | h
  · refine ⟨none, (fun n hn => by cases hn), fun m hm hl => ?_⟩
    exact absurd (Finset.mem_filter.2 ⟨hm, hl⟩) (by rw [h]; exact Finset.notMem_empty m)
  · obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ I h
    exact ⟨some n, (fun m hm => by cases hm; exact Finset.mem_filter.1 hn), fun m hm hl => ⟨n, rfl, hmax m (Finset.mem_filter.2 ⟨hm, hl⟩)⟩⟩

theorem pick_high (F : Finset ℕ) (I : ℕ → ℕ) (l : ℕ) :
    ∃ i : Option ℕ, (∀ n ∈ i, n ∈ F ∧ l < I n) ∧ ∀ m ∈ F, l < I m → ∃ n ∈ i, I n ≤ I m := by
  rcases (F.filter fun m => l < I m).eq_empty_or_nonempty with h | h
  · refine ⟨none, (fun n hn => by cases hn), fun m hm hl => ?_⟩
    exact absurd (Finset.mem_filter.2 ⟨hm, hl⟩) (by rw [h]; exact Finset.notMem_empty m)
  · obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image _ I h
    exact ⟨some n, (fun m hm => by cases hm; exact Finset.mem_filter.1 hn), fun m hm hl => ⟨n, rfl, hmin m (Finset.mem_filter.2 ⟨hm, hl⟩)⟩⟩

variable {x : PalmSample} {A : S12.Address} {d : FanCaller (ST1.representative x.2.1.1.1)}

theorem last_state (hd : finiteCaller x A = some d) {y} (hy : requestState x A (callerTrace x.2.1 d).length = some y) :
    lastDisk x.2.1 d = y.disk := by
  rw [state_before hd] at hy
  unfold P872.before at hy
  unfold lastDisk
  by_cases h0 : (callerTrace x.2.1 d).length = 0
  · rw [ite_eq_left h0] at hy
    cases hy
    rw [List.length_eq_zero_iff.1 h0]; rfl
  · rw [ite_eq_right h0] at hy
    have h1 : (callerTrace x.2.1 d)[(callerTrace x.2.1 d).length - 1]? = (callerTrace x.2.1 d).getLast? := by rw [List.getLast?_eq_getElem?]
    rw [h1] at hy
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [he]; rfl

/-- **Corners are in windows and children.** -/
theorem corner_windows (hd : finiteCaller x A = some d) {F : Finset ℕ} (I : ℕ → ℕ) (hI : ∀ m ∈ F, ∀ l, Out x.2.1 d m l ↔ l = I m)
    (hpos : ∀ m ∈ F, ∀ e, (callerTrace x.2.1 d)[I m]? = some e → 0 < e.child.filling.1)
    {q} (hq : IsCorner (ST1.representative x.2.1.1.1) q) (hqd : q ∈ d.disk.cell) :
    (∃ m ∈ F, ∃ d', (callerChildren x.2.1 d)[m]? = some d' ∧ q ∈ d'.disk.cell) ∨
      ∃ i i', Clean x.2.1 d F i i' ∧ q ∈ windowCell x.2.1 d i i' := by
  have ht : requestTrace x A = callerTrace x.2.1 d := by simp [requestTrace, hd]
  have hlen : ∀ m ∈ F, I m < (callerTrace x.2.1 d).length := fun m hm => by
    obtain ⟨e, he, -⟩ := (hI m hm _).2 rfl
    exact (List.getElem?_eq_some_iff.1 he).1
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hc2⟩ := hc
  -- the ends around a step
  have ends : ∀ l, (∀ m ∈ F, I m ≠ l) → ∃ i i', Clean x.2.1 d F i i' ∧ Past x.2.1 d i l ∧ Ahead x.2.1 d i' l ∧
      ((∀ m ∈ F, I m < l) → i' = none) := by
    intro l hl
    obtain ⟨i, h1, h2⟩ := pick_low F I l
    obtain ⟨i', h3, h4⟩ := pick_high F I l
    refine ⟨i, i', ⟨fun n hn => (h1 n hn).1, fun n hn => (h3 n hn).1, ?_⟩, fun n hn => ⟨I n, (h1 n hn).2, (hI n (h1 n hn).1 _).2 rfl⟩,
      fun n hn => ⟨I n, (h3 n hn).2, (hI n (h3 n hn).1 _).2 rfl⟩, fun h => ?_⟩
    · rintro m hm l' hl' ⟨h5, h6⟩
      obtain rfl := (hI m hm _).1 hl'
      rcases lt_or_gt_of_ne (hl m hm) with h7 | h7
      · obtain ⟨n, hn, h8⟩ := h2 m hm h7
        obtain ⟨l₀, h9, h10⟩ := h5 n hn
        rw [(hI n (h1 n hn).1 _).1 h10] at h9
        omega
      · obtain ⟨n, hn, h8⟩ := h4 m hm h7
        obtain ⟨l₀, h9, h10⟩ := h6 n hn
        rw [(hI n (h3 n hn).1 _).1 h10] at h9
        omega
    · cases i' with
      | none => rfl
      | some n => have := h3 n rfl; have := h n this.1; omega
  -- the corner stays in all states
  have stay : ∀ l ≤ (callerTrace x.2.1 d).length, ∃ y, requestState x A l = some y ∧ q ∈ y.disk.cell := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨P872.start x.2.1 d, ?_, hqd⟩
      rw [state_before hd]; rfl
    | succ l ih =>
      intro hl
      obtain ⟨y, hy, hqy⟩ := ih (by omega)
      have he : (callerTrace x.2.1 d)[l]? = some (callerTrace x.2.1 d)[l] := List.getElem?_eq_getElem (by omega)
      set e := (callerTrace x.2.1 d)[l] with hedef
      obtain ⟨h1, h2, h3⟩ := P1374.request_fair hy (ht ▸ he)
      refine ⟨e.after, ?_, ?_⟩
      · rw [state_before hd]
        simp only [P872.before, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, he, Option.map_some]
      by_cases hl' : ∃ m ∈ F, I m = l
      · obtain ⟨m, hm, rfl⟩ := hl'
        have hch : q ∉ e.child.cell := by
          obtain ⟨e', he', hk⟩ := (hI m hm _).2 rfl
          cases he.symm.trans he'
          have := hc1 m hm _ hk
          rwa [P505.detachedCaller_disk] at this
        rcases P1484.step_cover h2 h1 hqy with (h4 | h4) | h4
        · exact absurd h4 hch
        · exact (exposed_corner h2 h3 h1 (hpos m hm e he) hq h4).resolve_left hch
        · exact h4
      · push Not at hl'
        obtain ⟨i, i', h4, h5, h6, -⟩ := ends l hl'
        have h7 := hc2 i i' h4
        have hyb : P872.before (P872.start x.2.1 d) (callerTrace x.2.1 d) l = some y := by rw [← state_before hd]; exact hy
        rcases P1484.step_cover h2 h1 hqy with (h8 | h8) | h8
        · exact absurd (Or.inl ⟨l, e, he, h5, h6, Or.inl h8⟩) h7
        · exact absurd (Or.inl ⟨l, e, he, h5, h6, Or.inr ⟨y, hyb, h8⟩⟩) h7
        · exact h8
  obtain ⟨y, hy, hqy⟩ := stay _ le_rfl
  obtain ⟨i, i', h4, h5, h6, h7⟩ := ends (callerTrace x.2.1 d).length fun m hm => (hlen m hm).ne
  obtain rfl := h7 hlen
  exact hc2 i none h4 (Or.inr ⟨rfl, h5, by rw [last_state hd hy]; exact hqy⟩)

/-- A window is a part of what the steps between two bounds take off. -/
theorem window_explored (hd : finiteCaller x A = some d) {i : Option ℕ} {n f h : ℕ} (hf : ∀ l, Past x.2.1 d i l → f ≤ l)
    (hh : ∀ l, Ahead x.2.1 d (some n) l → l < h) : windowCell x.2.1 d i (some n) ⊆ exploredCell x A f h := by
  rintro q (⟨l, e, h3, h4, h5, h6⟩ | ⟨h3, -⟩)
  · refine ⟨l, e, hf l h4, hh l h5, by simpa [requestTrace, hd] using h3, h6.imp_right ?_⟩
    rintro ⟨z, hz, hz'⟩
    exact ⟨z, by rw [state_before hd]; exact hz, hz'⟩
  · cases h3

theorem window_none {i i' : Option ℕ} : windowCell x.2.1 d i i' ⊆ windowCell x.2.1 d i none := by
  rintro q (⟨l, e, h3, h4, -, h6⟩ | ⟨rfl, h⟩)
  · exact Or.inl ⟨l, e, h3, h4, (fun n hn => by cases hn), h6⟩
  · exact Or.inr ⟨rfl, h⟩

end CriticalFK.P2002
#print axioms CriticalFK.P2002.corner_windows
