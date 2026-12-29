import CriticalFK.P910Data
import CriticalFK.P910Good
import CriticalFK.P910Sort
import CriticalFK.P910Trace

/-! P910: a robust address of the fan, read in the sub-fan of the detached disk which contains it. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P910
open I01 S48 P658

variable {k k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'}

abbrev per {n : ℕ+} {M : ST1.Decorated n} (c : FanCaller M) : ℕ := c.disk.filling.1

/-- Perimeters of the detached disks. -/
def cut (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : List ℕ := (callerTrace x c).map (·.child.filling.1)

theorem children_eq (c : FanCaller (ST1.representative x.1.1)) : callerChildren x c =
    ((callerTrace x c).map (detachedCaller x c) ++ (terminalCaller x c).toList).mergeSort (down per) := by
  unfold callerChildren
  congr 1

theorem detached_disk (c : FanCaller (ST1.representative x.1.1)) (a) : (detachedCaller x c a).disk = a.child := by
  unfold detachedCaller
  cases a.step
  · dsimp only
    split_ifs <;> rfl
  · rfl

theorem detached_cut (c : FanCaller (ST1.representative x.1.1)) : ((callerTrace x c).map (detachedCaller x c)).map per = cut x c := by
  rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp, per, detached_disk]

/-- A large child of a caller with two children is a detached disk, and its number depends on the perimeters only. -/
theorem large_child {c d d' : FanCaller (ST1.representative x.1.1)} {i m : ℕ} (hm : 1 ≤ m)
    (h1 : (callerChildren x c)[i]? = some d) (h2 : (callerChildren x c)[i + m]? = some d')
    (h3 : rest (callerSplit x c) (callerSteps x c) < per d) :
    ∃ ev, (callerTrace x c)[sel (cut x c) i]? = some ev ∧ d = detachedCaller x c ev := by
  have hne : callerTrace x c ≠ [] := by
    intro h0
    have hl := (List.getElem?_eq_some_iff.1 h2).1
    rw [children_eq, List.length_mergeSort, h0] at hl
    simp only [List.map_nil, List.nil_append] at hl
    cases ht : terminalCaller x c <;> simp [ht] at hl
    omega
  rw [children_eq] at h1
  have h4 := sort_append per _ (terminalCaller x c) (fun e he => (terminal_perimeter he hne).ge) h3 h1
  have h5 := sort_sel per _ h4
  rw [detached_cut, List.getElem?_map, Option.map_eq_some_iff] at h5
  obtain ⟨ev, he, h6⟩ := h5
  exact ⟨ev, he, h6.symm⟩

theorem count_children (c : FanCaller (ST1.representative x.1.1)) :
    ((callerTrace x c).map (detachedCaller x c)).countP (fun a => decide (0 < per a)) = (cut x c).countP fun n => decide (0 < n) := by
  rw [← detached_cut, List.countP_map (f := per)]
  rfl

/-- The terminal caller may be missing in the sub-fan: that costs one rank. -/
theorem same_children {c : FanCaller (ST1.representative x.1.1)} {c' : FanCaller (ST1.representative x'.1.1)} {d' : _} {n l : ℕ}
    (hs : callerSplit x c = callerSplit x' c') (hw : callerSteps x c = callerSteps x' c')
    (h : (callerChildren x c)[n]? = some d') (hd : 0 < per d') (hl : l < n) :
    ∃ e, (callerChildren x' c')[l]? = some e ∧ 0 < per e := by
  rw [children_eq] at h ⊢
  have h1 := count_of_pos per _ h hd
  rw [List.countP_append, count_children] at h1
  have h2 : (terminalCaller x c).toList.countP (fun a => decide (0 < per a)) ≤ 1 :=
    List.countP_le_length.trans (by cases terminalCaller x c <;> simp)
  have h3 : cut x c = cut x' c' := perimeters_congr hs hw
  refine pos_of_count per _ ?_
  rw [List.countP_append, count_children, ← h3]
  omega

theorem descend_append (x : FiniteSample k) (a b : List ℕ) (c : FanCaller (ST1.representative x.1.1)) :
    descendCaller x c (a ++ b) = (descendCaller x c a).bind fun d => descendCaller x d b := by
  induction a generalizing c with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, descendCaller]
    cases (callerChildren x c)[i]? with
    | none => rfl
    | some d => exact ih d

theorem descend_snoc (x : FiniteSample k) {a : List ℕ} {c d : FanCaller (ST1.representative x.1.1)} (h : descendCaller x c a = some d)
    (i : ℕ) : descendCaller x c (a ++ [i]) = (callerChildren x d)[i]? := by
  rw [descend_append, h, Option.bind_some]
  simp only [descendCaller]
  cases (callerChildren x d)[i]? <;> rfl

/-- `Robust` below a caller. -/
def Firm (x : FiniteSample k) (r : FanCaller (ST1.representative x.1.1)) (a : List ℕ) (m : ℕ) : Prop :=
  ∀ b i, b ++ [i] <+: a → ∃ p c c', descendCaller x r b = some p ∧ descendCaller x r (b ++ [i]) = some c ∧
    descendCaller x r (b ++ [i + m]) = some c' ∧ 0 < per c' ∧ rest (callerSplit x p) (callerSteps x p) < per c

/-- What the last clause of FanBranch says. -/
def Copies (x : FiniteSample k) (x' : FiniteSample k') (r : FanCaller (ST1.representative x.1.1))
    (r' : FanCaller (ST1.representative x'.1.1)) : Prop :=
  ∃ φ : ℕ → ℕ, ∀ a c', descendCaller x' r' a = some c' → 0 < per c' → ∃ c, descendCaller x r a = some c ∧ SameRun x x' c c' φ

theorem same_per {φ : ℕ → ℕ} {c : FanCaller (ST1.representative x.1.1)} {c' : FanCaller (ST1.representative x'.1.1)}
    (h : SameRun x x' c c' φ) : per c' = per c := congrArg Sigma.fst h.1.choose

theorem walk_step {r : FanCaller (ST1.representative x.1.1)} {r' : FanCaller (ST1.representative x'.1.1)} (hc : Copies x x' r r')
    {a : List ℕ} {m : ℕ} (hm : 1 ≤ m) (hf : Firm x r a (m + 1)) {b : List ℕ} {i : ℕ} (hb : b ++ [i] <+: a) {p' : _}
    (hp' : descendCaller x' r' b = some p') (hpos : 0 < per p') :
    ∃ e e', descendCaller x' r' (b ++ [i]) = some e ∧ descendCaller x' r' (b ++ [i + m]) = some e' ∧ 0 < per e' ∧ 0 < per e ∧
      rest (callerSplit x' p') (callerSteps x' p') < per e := by
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨p, c, c', h1, h2, h3, h4, h5⟩ := hf b i hb
  obtain ⟨p0, h6, h7⟩ := hφ b p' hp' hpos
  obtain rfl := Option.some.inj (h1.symm.trans h6)
  rw [descend_snoc x h1] at h2 h3
  obtain ⟨e, he, he0⟩ := same_children h7.2.2.2.1 h7.2.2.2.2.1 h3 h4 (l := i) (by omega)
  obtain ⟨e', he', he0'⟩ := same_children h7.2.2.2.1 h7.2.2.2.2.1 h3 h4 (l := i + m) (by omega)
  have g : descendCaller x' r' (b ++ [i]) = some e := (descend_snoc x' hp' i).trans he
  obtain ⟨c0, h8, h9⟩ := hφ _ e g he0
  rw [descend_snoc x h1] at h8
  obtain rfl := Option.some.inj (h2.symm.trans h8)
  refine ⟨e, e', g, (descend_snoc x' hp' _).trans he', he0', he0, ?_⟩
  rw [same_per h9, ← h7.2.2.2.1, ← h7.2.2.2.2.1]
  exact h5

theorem walk {r : FanCaller (ST1.representative x.1.1)} {r' : FanCaller (ST1.representative x'.1.1)} (hc : Copies x x' r r')
    (hr : 0 < per r') {a : List ℕ} {m : ℕ} (hm : a ≠ [] → 1 ≤ m) (hf : Firm x r a (m + 1)) :
    ∀ b, b <+: a → ∃ p', descendCaller x' r' b = some p' ∧ 0 < per p' := by
  intro b
  induction b using List.reverseRecOn with
  | nil => exact fun _ => ⟨r', rfl, hr⟩
  | append_singleton b i ih =>
    intro hb
    have hne : a ≠ [] := by rintro rfl; simp at hb
    obtain ⟨p', h1, h2⟩ := ih ((List.prefix_append b [i]).trans hb)
    obtain ⟨e, -, h3, -, -, h4, -⟩ := walk_step hc (hm hne) hf hb h1 h2
    exact ⟨e, h3, h4⟩

theorem walk_firm {r : FanCaller (ST1.representative x.1.1)} {r' : FanCaller (ST1.representative x'.1.1)} (hc : Copies x x' r r')
    (hr : 0 < per r') {a : List ℕ} {m : ℕ} (hm : a ≠ [] → 1 ≤ m) (hf : Firm x r a (m + 1)) : Firm x' r' a m := by
  intro b i hb
  have hne : a ≠ [] := by rintro rfl; simp at hb
  obtain ⟨p', h1, h2⟩ := walk hc hr hm hf b ((List.prefix_append b [i]).trans hb)
  obtain ⟨e, e', h3, h4, h5, -, h6⟩ := walk_step hc (hm hne) hf hb h1 h2
  exact ⟨p', e, e', h1, h3, h4, h5, h6⟩

/-- **From the fan to the sub-fan.** The number of the detached disk is `sel (cut …) i`. -/
theorem descend_hit {D D' : S08.Filling} {J : JoinedDisk D.1 D.2} {J' : JoinedDisk D'.1 D'.2} {u u' : Seeds} {w w' : Window} {i : ℕ}
    {a : List ℕ} {m : ℕ} (hm : a ≠ [] → 1 ≤ m) {c : FanCaller (ST1.representative J.sample.1)} (h1 : fanFrom J u w (i :: a) = some c)
    (h2 : Robust J u w (i :: a) (m + 1)) :
    ∃ ev, (callerTrace (seeded J u) (startCaller J u w))[sel (cut (seeded J u) (startCaller J u w)) i]? = some ev ∧
      0 < ev.child.filling.1 ∧
      (Copies (seeded J u) (seeded J' u') (detachedCaller (seeded J u) (startCaller J u w) ev) (startCaller J' u' w') → 0 < D'.1 →
        ∃ c', fanFrom J' u' w' a = some c' ∧ Robust J' u' w' a m ∧ look (seeded J' u') c' = look (seeded J u) c) := by
  obtain ⟨p, d, d', g1, g2, g3, -, g5⟩ := h2 [] i (by simp)
  obtain rfl : startCaller J u w = p := Option.some.inj g1
  have q2 := (descend_snoc (seeded J u) g1 i).symm.trans g2
  have q3 := (descend_snoc (seeded J u) g1 (i + (m + 1))).symm.trans g3
  obtain ⟨ev, h3, rfl⟩ := large_child (by omega) q2 q3 g5
  have hcons (b : List ℕ) : fanFrom J u w (i :: b) =
      descendCaller (seeded J u) (detachedCaller (seeded J u) (startCaller J u w) ev) b := by
    unfold fanFrom
    simp only [descendCaller]
    rw [q2, Option.bind_some]
  refine ⟨ev, h3, ?_, fun hc hD => ?_⟩
  · have h : 0 < (detachedCaller (seeded J u) (startCaller J u w) ev).disk.filling.1 := (Nat.zero_le _).trans_lt g5
    rwa [detached_disk] at h
  have hf : Firm (seeded J u) (detachedCaller (seeded J u) (startCaller J u w) ev) a (m + 1) := by
    intro b j hb
    obtain ⟨p, c, c', k1, k2, k3, k4, k5⟩ := h2 (i :: b) j (by simpa using hb)
    rw [List.cons_append, hcons] at k2 k3
    rw [hcons] at k1
    exact ⟨p, c, c', k1, k2, k3, k4, k5⟩
  have hr : 0 < per (startCaller J' u' w') := by
    have : (startCaller J' u' w').disk.filling = D' := root_filling (J := J') (u := u') (w := w') rfl
    change 0 < (startCaller J' u' w').disk.filling.1
    rw [this]; exact hD
  obtain ⟨c', k1, k2⟩ := walk hc hr hm hf a List.prefix_rfl
  refine ⟨c', k1, walk_firm hc hr hm hf, ?_⟩
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨c0, k3, k4⟩ := hφ a c' k1 k2
  rw [hcons, k3] at h1
  obtain rfl := Option.some.inj h1
  obtain ⟨⟨e1, -⟩, e2, -, e3, e4, -⟩ := k4
  unfold look
  rw [e1, e2, e3, e4]

end CriticalFK.P910
