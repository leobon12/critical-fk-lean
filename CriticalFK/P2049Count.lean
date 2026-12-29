import CriticalFK.P1117Runs
import CriticalFK.P1351
import CriticalFK.P1646
import CriticalFK.P1481
import CriticalFK.P1867Central

/-! P2049, finite part: along a ring the number of triangles between two places is about twice the number of outer bases between them, both ways round (`Paced.spread`).
The central ring and the ring of a face step are of this kind if their slices are balanced (`central_paced`, `face_paced`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2049
open I01 S03

/-- The bases of the panel stand in order, and at most 2 c + E triangles stand over c consecutive bases. -/
structure Paced {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (E : ℝ) : Prop where
  mono : (∀ i j, i ≤ j → r.baseIndex i ≤ r.baseIndex j) ∨ (∀ i j, i ≤ j → r.baseIndex j ≤ r.baseIndex i)
  count : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ r.outer →
    ((((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi).length : ℕ) : ℝ) ≤ 2 * ((hi : ℝ) - lo) + E

theorem count_ge {n : ℕ} {p : Fin n → Prop} [DecidablePred p] {a b : ℕ} (hb : b ≤ n) (h : ∀ k : Fin n, a ≤ k.val → k.val < b → p k) :
    b - a ≤ ((List.finRange n).filter fun k => p k).length := by
  have e : ((List.finRange n).filter fun k => p k).length = (Finset.univ.filter fun k : Fin n => p k).card := rfl
  rw [e, ← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  refine Finset.card_le_card fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
  exact Finset.mem_map.2 ⟨⟨k, h2.trans_le hb⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h _ h1 h2⟩, rfl⟩

variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {E : ℝ}

theorem Paced.room (H : Paced r E) {a b lo hi : ℕ} (hb : b ≤ r.length) (hab : a ≤ b) (h1 : lo ≤ hi) (h2 : hi ≤ r.outer)
    (h : ∀ k : Fin r.length, a ≤ k.val → k.val < b → lo ≤ r.baseIndex k ∧ r.baseIndex k < hi) : (b : ℝ) - a ≤ 2 * ((hi : ℝ) - lo) + E := by
  have h3 := count_ge hb h
  rw [← Nat.cast_sub hab]
  exact (Nat.cast_le.2 h3).trans (H.count lo hi h1 h2)

/-- **Far along the ring is far in bases**, both ways round. -/
theorem Paced.spread (H : Paced r E) (hB : ∀ i, r.baseIndex i < r.outer) {i i' : Fin r.length} (h : i.val ≤ i'.val) :
    ((i' : ℝ) - i ≤ 2 * (|(r.baseIndex i : ℝ) - r.baseIndex i'| + 1) + E) ∧
      (r.length : ℝ) - ((i' : ℝ) - i) ≤ 2 * ((r.outer : ℝ) - |(r.baseIndex i : ℝ) - r.baseIndex i'| + 1) + 2 * E := by
  have b1 := hB i
  have b2 := hB i'
  have l1 := i.isLt
  have l2 := i'.isLt
  rcases H.mono with m | m
  · have m0 := m i i' h
    have k1 := H.room (a := i) (b := i' + 1) (lo := r.baseIndex i) (hi := r.baseIndex i' + 1) (by omega) (by omega) (by omega) (by omega)
      fun k h1 h2 => ⟨m _ _ h1, Nat.lt_succ_of_le (m _ _ (Nat.le_of_lt_succ h2))⟩
    have k2 := H.room (a := 0) (b := i + 1) (lo := 0) (hi := r.baseIndex i + 1) (by omega) (by omega) (by omega) (by omega)
      fun k _ h2 => ⟨Nat.zero_le _, Nat.lt_succ_of_le (m _ _ (Nat.le_of_lt_succ h2))⟩
    have k3 := H.room (a := i') (b := r.length) (lo := r.baseIndex i') (hi := r.outer) le_rfl (by omega) (by omega) le_rfl
      fun k h1 _ => ⟨m _ _ h1, hB k⟩
    have c : (r.baseIndex i : ℝ) ≤ r.baseIndex i' := by exact_mod_cast m0
    rw [abs_of_nonpos (by linarith)]
    push_cast at k1 k2 k3
    constructor <;> linarith
  · have m0 := m i i' h
    have k1 := H.room (a := i) (b := i' + 1) (lo := r.baseIndex i') (hi := r.baseIndex i + 1) (by omega) (by omega) (by omega) (by omega)
      fun k h1 h2 => ⟨m _ _ (Nat.le_of_lt_succ h2), Nat.lt_succ_of_le (m _ _ h1)⟩
    have k2 := H.room (a := 0) (b := i + 1) (lo := r.baseIndex i) (hi := r.outer) (by omega) (by omega) (by omega) le_rfl
      fun k _ h2 => ⟨m _ _ (Nat.le_of_lt_succ h2), hB k⟩
    have k3 := H.room (a := i') (b := r.length) (lo := 0) (hi := r.baseIndex i' + 1) le_rfl (by omega) (by omega) (by omega)
      fun k h1 _ => ⟨Nat.zero_le _, Nat.lt_succ_of_le (m _ _ h1)⟩
    have c : (r.baseIndex i' : ℝ) ≤ r.baseIndex i := by exact_mod_cast m0
    rw [abs_of_nonneg (by linarith)]
    push_cast at k1 k2 k3
    constructor <;> linarith

/-- The whole ring has at most 2 O + E triangles. -/
theorem Paced.whole (H : Paced r E) (hB : ∀ i, r.baseIndex i < r.outer) : (r.length : ℝ) ≤ 2 * r.outer + E := by
  have := H.room (a := 0) (b := r.length) (lo := 0) (hi := r.outer) le_rfl (Nat.zero_le _) (Nat.zero_le _) le_rfl fun k _ _ => ⟨Nat.zero_le _, hB k⟩
  simpa using this

/-- **The central ring.** -/
theorem central_paced {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair)
    (h : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ palmBlue x → |((((List.finRange (centralPanel x).length).filter fun i =>
      lo ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < hi).length : ℕ) : ℝ) - 2 * ((hi : ℝ) - lo)| < E) : Paced (centralPanel x) E := by
  refine ⟨.inl ?_, fun lo hi h1 h2 => ?_⟩
  · unfold embeddedCut at hp
    dsimp only at hp
    cases hq : selectedCut (markedLoop x)
        (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
        (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
    | none => rw [hq] at hp; simp only [Bind.bind, Option.bind] at hp; contradiction
    | some c =>
      rw [hq] at hp
      simp only [Bind.bind, Option.bind] at hp
      split at hp
      case isFalse => contradiction
      case isTrue h =>
      have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
          (fun i => ((List.ofFn c.1.val).take (i.val+1)).count true - 1),
          (fun i => crossedFlag (h.choose.symm (.inr (i,c.1.val i)))),
          (fun i => (ringBase c.1 c.2.1 c.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
          c.1.val⟩ := by
        unfold centralPanel palmBlue palmRed
        dsimp only
        rw [hq]
        exact dite_eq_left h
      rw [hpanel]
      exact fun i j hij => P1646.number_mono _ hij
  · rw [P1867.outer_blue hp] at h2
    linarith [(abs_lt.1 (h lo hi h1 h2)).2]

/-- The panel of a face step: its bases are numbered by `P1351.baseAt`. -/
theorem face_shape {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} (he : IsPeelEvent x z e)
    {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs) :
    ∃ f g h, facePanel x z e = ⟨(runWord s runs).length, runs.length, fun i => P1351.baseAt s runs i, f, g, h⟩ := by
  obtain ⟨j, hj, -⟩ := P1351.panel_face hs he
  have hx : ∃ e', FacePanelIdentification x z s runs e.child e.after.disk e' := ⟨j, hj⟩
  refine ⟨(fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i]))))),
    (fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map (fun b => sideNumber (z.disk.dart (hx.choose b)))),
    (fun i => (runWord s runs)[i]), ?_⟩
  unfold facePanel
  rw [hs]
  exact dite_eq_left hx

theorem face_base {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} (he : IsPeelEvent x z e)
    {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs) : ∀ i, (facePanel x z e).baseIndex i < (facePanel x z e).outer := by
  obtain ⟨f, g, h, hpanel⟩ := face_shape he hs
  rw [hpanel]
  intro i
  have h1 := P1117.take_count s runs (i.val + 1)
  have h0 : 0 < runs.length := by
    refine List.length_pos_iff.2 fun h0 => ?_
    subst h0
    exact absurd i.isLt (by simp [runWord])
  change P1351.baseAt s runs i < runs.length
  unfold P1351.baseAt
  split_ifs <;> omega

/-- **The ring of a face step.** -/
theorem face_paced {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} (he : IsPeelEvent x z e)
    {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs)
    (h : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length → |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < E) : Paced (facePanel x z e) E := by
  have hout := P1481.panel_outer he hs
  refine ⟨?_, fun lo hi h1 h2 => ?_⟩
  · obtain ⟨_, _, _, hpanel⟩ := face_shape he hs
    rw [hpanel]
    by_cases hl : s = .left
    · refine .inl fun i j hij => ?_
      simp only [P1351.baseAt, ite_eq_left hl]
      exact P1646.number_mono _ hij
    · refine .inr fun i j hij => ?_
      simp only [P1351.baseAt, ite_eq_right hl]
      exact Nat.sub_le_sub_left (P1646.number_mono _ hij) _
  · rw [hout] at h2
    have h3 := P1117.fibre_sum (facePanel x z e) lo (hi - lo)
    rw [Nat.add_sub_cancel' h1] at h3
    have h4 : ((List.range (hi - lo)).map fun k => P1117.fibre (facePanel x z e) (lo + k)).sum ≤ ((runs.drop lo).take (hi - lo)).sum + (hi - lo) := by
      rw [← P1117.slice_sum]
      generalize hi - lo = c
      induction c with
      | zero => simp
      | succ c ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
        have := P1117.facePanel_eq he hs (lo + c)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
    have h5 : ((((List.finRange (facePanel x z e).length).filter fun i => lo ≤ (facePanel x z e).baseIndex i ∧ (facePanel x z e).baseIndex i < hi).length : ℕ) : ℝ) ≤
        ((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) + ((hi : ℝ) - lo) := by
      rw [← Nat.cast_sub h1]
      exact_mod_cast h3.le.trans h4
    linarith [(abs_lt.1 (h lo hi h1 h2)).2]

end CriticalFK.P2049
#print axioms CriticalFK.P2049.Paced.spread
#print axioms CriticalFK.P2049.central_paced
#print axioms CriticalFK.P2049.face_paced
