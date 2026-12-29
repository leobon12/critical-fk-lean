import CriticalFK.P2070Rows
import CriticalFK.P1801Final

/-! P2070: the ends of the interfaces of two codes with the same `ports` (after P1801Ends and P1801Walk). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P1801 (prts Ports endAt adr OnceAll Comm mem_comm once at_pos find_mem compare_idx ends named last_filter idx_last port_lt ports_mem)
open P965 (allEnds entry endOf)
open P1800 (labels allLabels rowAt row labels_mem end_mem entry_some entry_of named_head idx_zero port_mem)

variable {c c' : FiniteChartCode} {s t q : BoundaryPort} {x x' x0 : PalmSample} {P P' P0 : ℝ} {m m' m0 : MosaicMarks} {a a' b b' e e' v v' : ℕ}

theorem code_rows (hx : c.Realized x P m) : c.ports = (prts c).map (rowAt x P c.key.requests m) := by
  rw [← congrArg FiniteChartCode.ports hx.2]
  change portSignature (allLabels x P c.key.requests m) = _
  rw [P965.signature_eq, allLabels, List.map_map]; rfl

/-- The same column of the port signature. -/
def Match2 (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (e : ℕ) (c' : FiniteChartCode) (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks) (e' : ℕ) : Prop :=
  ∃ k : ℕ, (ends c x P m)[k]? = some e ∧ (ends c' x' P' m')[k]? = some e'

theorem Match2.symm (h : Match2 c x P m e c' x' P' m' e') : Match2 c' x' P' m' e' c x P m e := let ⟨k, h1, h2⟩ := h; ⟨k, h2, h1⟩
theorem Match2.left (h : Match2 c x P m e c' x' P' m' e') : e ∈ ends c x P m := let ⟨_, h1, _⟩ := h; List.mem_of_getElem? h1

theorem rows_same2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hq : q ∈ prts c) :
    rowAt x P c.key.requests m q = rowAt x' P' c'.key.requests m' q := by
  have e := code_rows hx'
  rw [K.ports, code_rows hx, K.prts] at e
  exact List.map_inj_left.1 e q hq

theorem K_mem (K : Kin c c') (hq : q ∈ prts c) : q ∈ prts c' := by rw [K.prts]; exact hq

section two
variable (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m')
include K hx hx'

theorem match_entry2 (hq : q ∈ prts c) (h : Match2 c x P m e c' x' P' m' e') :
    entry (allLabels x P c.key.requests m) (labels x P c.key.requests m q) e = entry (allLabels x' P' c'.key.requests m') (labels x' P' c'.key.requests m' q) e' := by
  obtain ⟨k, h1, h2⟩ := h
  have := congrArg (·[k]?) (rows_same2 K hx hx' hq)
  simp only [rowAt, row, List.getElem?_map] at this
  rw [show (allEnds (allLabels x P c.key.requests m))[k]? = some e from h1, show (allEnds (allLabels x' P' c'.key.requests m'))[k]? = some e' from h2] at this
  exact Option.some.inj this

theorem match_ex2 (hq : q ∈ prts c) (he : e ∈ ends c x P m) : ∃ e', Match2 c x P m e c' x' P' m' e' := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
  have hl := congrArg List.length (rows_same2 K hx hx' hq)
  simp only [rowAt, row, List.length_map] at hl
  have h1 := (List.getElem?_eq_some_iff.1 hk).1
  exact ⟨_, k, hk, List.getElem?_eq_getElem (show k < (allEnds (allLabels x' P' c'.key.requests m')).length from hl ▸ h1)⟩

theorem match_mem2 (hq : q ∈ prts c) (h : Match2 c x P m e c' x' P' m' e') (he : e ∈ labels x P c.key.requests m q) : e' ∈ labels x' P' c'.key.requests m' q := by
  have h1 := match_entry2 K hx hx' hq h
  rw [entry_of he h.left] at h1
  exact (List.mem_filter.1 (entry_some h1.symm).1).1
end two

open P1801 (ends_mem)

/-- **Partners are the same ends.** -/
theorem match_end2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hq : q ∈ prts c) (hn : (labels x P c.key.requests m q).Nodup) (hn' : (labels x' P' c'.key.requests m' q).Nodup)
    (h : Match2 c x P m e c' x' P' m' e') {l : Bool} (he : endOf (labels x P c.key.requests m q) l = some e) : endOf (labels x' P' c'.key.requests m' q) l = some e' := by
  have hq' := K_mem K hq
  obtain ⟨h1, h2⟩ := ends_mem hq he
  have h3 := match_entry2 K hx hx' hq h
  rw [entry_of h2 h1] at h3
  obtain ⟨h4, h5⟩ := entry_some h3.symm
  have h6 := (List.mem_filter.1 h4).1
  cases l with
  | false =>
    have h7 : (labels x P c.key.requests m q).head? = some e := he
    rw [(idx_zero (named_head (labels_mem hq) h7) (List.mem_filter.2 ⟨h2, by simpa using h1⟩)).2 rfl] at h5
    change (labels x' P' c'.key.requests m' q).head? = some e'
    obtain ⟨y, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h6)
    have h8 : (labels x' P' c'.key.requests m' q).head? = some y := by rw [hl]; rfl
    rw [h8, (idx_zero (named_head (labels_mem hq') h8) h4).1 h5]
  | true =>
    have h7 : (labels x P c.key.requests m q).getLast? = some e := he
    change (labels x' P' c'.key.requests m' q).getLast? = some e'
    obtain ⟨z', hz'⟩ : ∃ z', (labels x' P' c'.key.requests m' q).getLast? = some z' := by
      cases hh : (labels x' P' c'.key.requests m' q).getLast? with
      | none => rw [List.getLast?_eq_none_iff.1 hh] at h6; exact (List.not_mem_nil h6).elim
      | some z' => exact ⟨z', rfl⟩
    have g1 := end_mem (labels_mem (x := x') (P := P') (m := m') hq') (.inr hz')
    have g2 := List.mem_of_getLast? hz'
    obtain ⟨z, hz⟩ := match_ex2 K.symm hx' hx hq' g1
    have g3 := match_mem2 K.symm hx' hx hq' hz g2
    have g4 := match_entry2 K.symm hx' hx hq' hz
    rw [entry_of g2 g1, entry_of g3 hz.symm.left] at g4
    have g4 := Option.some.inj g4
    have k1 := (idx_last (hn.filter _) (last_filter h7 (p := (· ∈ ends c x P m)) (by simpa using h1)) (w := z) (List.mem_filter.2 ⟨g3, by simpa using hz.symm.left⟩)).1
    have k2 := idx_last (hn'.filter _) (last_filter hz' (p := (· ∈ ends c' x' P' m')) (by simpa using g1)) h4
    have h5' : (named c' x' P' m' q).idxOf e' = (named c x P m q).idxOf e := h5
    have g4' : (named c' x' P' m' q).idxOf z' = (named c x P m q).idxOf z := g4
    have k1' : (named c x P m q).idxOf z ≤ (named c x P m q).idxOf e := k1
    have k3 : (named c' x' P' m' q).idxOf e' ≤ (named c' x' P' m' q).idxOf z' := k2.1
    rw [hz', k2.2 (show (named c' x' P' m' q).idxOf e' = (named c' x' P' m' q).idxOf z' by omega)]

/-- **Partners have the same class.** -/
theorem match_near2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hs : s ∈ prts c) (ho : s.2.1 = true)
    (h : Match2 c x P m v c' x' P' m' v') (h1 : (v, a) ∈ chartInterface x P c.key.requests m s) (h2 : (v', a') ∈ chartInterface x' P' c'.key.requests m' s) :
    Near2 c x P m c' x' P' m' s a a' := by
  have H := K.once _ _ _ hx
  have H' := K.once' _ _ _ hx'
  have hs' := K_mem K hs
  intro r l
  by_cases hr : r ∈ prts c
  swap
  · simp only [endAt, H.other r hr, H'.other r (by rw [K.prts]; exact hr)]
    cases l <;> rfl
  have hr' := K_mem K hr
  unfold endAt
  cases he : endOf (labels x P c.key.requests m r) l with
  | none =>
    have he' : endOf (labels x' P' c'.key.requests m' r) l = none := by
      cases h3 : endOf (labels x' P' c'.key.requests m' r) l with
      | none => rfl
      | some e' =>
        obtain ⟨e, h4⟩ := match_ex2 K.symm hx' hx hr' (ends_mem hr' h3).1
        rw [match_end2 K.symm hx' hx hr' (H'.nodup r hr') (H.nodup r hr) h4 h3] at he; cases he
    unfold labels at he he'
    rw [he, he']; rfl
  | some e =>
    obtain ⟨e', h4⟩ := match_ex2 K hx hx' hr (ends_mem hr he).1
    have he' := match_end2 K hx hx' hr (H.nodup r hr) (H'.nodup r hr') h4 he
    unfold labels at he he'
    rw [he, he', Option.bind_some, Option.bind_some]
    by_cases hm : e ∈ labels x P c.key.requests m s
    · have hm' := match_mem2 K hx hx' hs h4 hm
      have g1 := match_entry2 K hx hx' hs h4
      have g2 := match_entry2 K hx hx' hs h
      have hv : v ∈ labels x P c.key.requests m s := List.mem_map.2 ⟨_, h1, rfl⟩
      have hv' : v' ∈ labels x' P' c'.key.requests m' s := List.mem_map.2 ⟨_, h2, rfl⟩
      rw [entry_of hm h4.left, entry_of hm' h4.symm.left] at g1
      rw [entry_of hv h.left, entry_of hv' h.symm.left] at g2
      obtain ⟨⟨e1, p⟩, h5, rfl⟩ := List.mem_map.1 hm
      obtain ⟨⟨e2, p'⟩, h5', rfl⟩ := List.mem_map.1 hm'
      dsimp only at h4 g1 ⊢
      rw [find_mem (H.nodup s hs) h5, find_mem (H'.nodup s hs') h5']
      simp only [Option.map_some, Option.some.injEq]
      rw [compare_idx (H.sorted s hs ho) (H.nodup s hs) h5 h1 h4.left h.left, compare_idx (H'.sorted s hs' ho) (H'.nodup s hs') h5' h2 h4.symm.left h.symm.left]
      exact congrArg₂ compare (Option.some.inj g1) (Option.some.inj g2)
    · have hm' : e' ∉ labels x' P' c'.key.requests m' s := fun h5 => hm (match_mem2 K.symm hx' hx hs' h4.symm h5)
      have no : ∀ {S : List (ℕ × ℕ)} {e : ℕ}, e ∉ S.map Prod.fst → (S.find? fun u => u.1 = e) = none := fun {S e} h =>
        List.find?_eq_none.2 fun u hu h6 => h (List.mem_map.2 ⟨u, hu, by simpa using h6⟩)
      rw [no hm, no hm']; rfl

/-- The partner of an end is this end. -/
theorem near_end2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hs : s ∈ prts c) (ho : s.2.1 = true)
    (h1 : (v, a) ∈ chartInterface x P c.key.requests m s) (h2 : (v', a') ∈ chartInterface x' P' c'.key.requests m' s) (h : Near2 c x P m c' x' P' m' s a a')
    {l : Bool} (he : endOf (labels x P c.key.requests m q) l = some v) : endOf (labels x' P' c'.key.requests m' q) l = some v' := by
  have H := K.once _ _ _ hx
  have H' := K.once' _ _ _ hx'
  have hs' := K_mem K hs
  have h3 := h q l
  unfold endAt at h3
  unfold labels at he ⊢
  rw [he, Option.bind_some, find_mem (H.nodup s hs) h1] at h3
  simp only [Option.map_some] at h3
  rw [compare_eq_iff_eq.2 rfl] at h3
  cases h4 : endOf ((chartInterface x' P' c'.key.requests m' q).map Prod.fst) l with
  | none => rw [h4] at h3; cases h3
  | some e =>
    rw [h4, Option.bind_some] at h3
    cases h5 : (chartInterface x' P' c'.key.requests m' s).find? fun u => u.1 = e with
    | none => rw [h5] at h3; cases h3
    | some u =>
      rw [h5] at h3
      simp only [Option.map_some, Option.some.injEq] at h3
      have h6 : u.2 = a' := compare_eq_iff_eq.1 h3.symm
      have h7 := at_pos (H'.sorted s hs' ho) (List.mem_of_find?_eq_some h5) h2 h6
      have h8 : u.1 = e := by simpa using List.find?_some h5
      rw [← h8, h7]

theorem twin_end2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (h : Twin2 c x P m c' x' P' m' v v') {l : Bool}
    (he : endOf (labels x P c.key.requests m q) l = some v) : endOf (labels x' P' c'.key.requests m' q) l = some v' := by
  obtain ⟨s, h1, h2, a, a', h3, h4, h5⟩ := h
  exact near_end2 K hx hx' h1 h2 h3 h4 h5 he

/-- An end which lies in a source interface has a twin. -/
theorem end_twin2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hs : s ∈ prts c) (ho : s.2.1 = true)
    (hv : v ∈ labels x P c.key.requests m s) (hq : q ∈ prts c) {l : Bool} (he : endOf (labels x P c.key.requests m q) l = some v) :
    ∃ v', Twin2 c x P m c' x' P' m' v v' ∧ endOf (labels x' P' c'.key.requests m' q) l = some v' := by
  obtain ⟨v', h1⟩ := match_ex2 K hx hx' hs (ends_mem hq he).1
  obtain ⟨⟨_, a⟩, h2, rfl⟩ := List.mem_map.1 hv
  obtain ⟨⟨_, a'⟩, h3, rfl⟩ := List.mem_map.1 (match_mem2 K hx hx' hs h1 hv)
  exact ⟨_, ⟨s, hs, ho, a, a', h2, h3, match_near2 K hx hx' hs ho h1 h2 h3⟩,
    match_end2 K hx hx' hq ((K.once _ _ _ hx).nodup q hq) ((K.once' _ _ _ hx').nodup q (K_mem K hq)) h1 he⟩

/-- Positions with different classes have the same order. -/
theorem near_order2 {a0 b0 : ℕ} (h1 : Near2 c x0 P0 m0 c' x P m s a0 a) (h2 : Near2 c x0 P0 m0 c' x P m s b0 b) (hne : ¬ P1801.Near c s x0 P0 m0 a0 x0 P0 m0 b0) (h : a < b) : a0 < b0 := by
  unfold P1801.Near at hne
  push Not at hne
  obtain ⟨r, l, hne⟩ := hne
  have e1 := h1 r l
  have e2 := h2 r l
  cases h3 : endAt c s x0 P0 m0 r l with
  | none => rw [h3] at hne; exact (hne rfl).elim
  | some p0 =>
    cases h4 : endAt c' s x P m r l with
    | none => rw [h3, h4] at e1; cases e1
    | some p =>
      rw [h3, h4] at e1 e2
      rw [h3] at hne
      simp only [Option.map_some, Option.some.injEq, ne_eq] at e1 e2 hne
      have q1 := compare_lt_iff_lt (a := p) (b := a); have q2 := compare_lt_iff_lt (a := p) (b := b); have q3 := compare_lt_iff_lt (a := p0) (b := a0)
      have q4 := compare_lt_iff_lt (a := p0) (b := b0); have q5 := compare_gt_iff_gt (a := p) (b := a); have q6 := compare_gt_iff_gt (a := p) (b := b)
      have q7 := compare_gt_iff_gt (a := p0) (b := a0); have q8 := compare_gt_iff_gt (a := p0) (b := b0)
      have q9 := compare_eq_iff_eq (a := p0) (b := a0); have q10 := compare_eq_iff_eq (a := p0) (b := b0)
      rw [e1] at q3 q7 q9; rw [e2] at q4 q8 q10; rw [e1, e2] at hne
      cases h5 : compare p a <;> cases h6 : compare p b <;> simp_all <;> omega

end CriticalFK.P2070
