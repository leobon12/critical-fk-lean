import CriticalFK.P1886Path
import CriticalFK.P1793Start
import CriticalFK.P1801Plain

/-! P1886: the last step, from the rim of the consumer to the position in its interface (`Eat`), in one realization. `Cross`: the slot which is active when the consumer
begins, later than at the first step, and which comes from the other side; there is one at most, and one of the two sides is shorter than at the start. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth freshAt sourceAt rightAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain)
open P965 (rimLen sideLen)
open P1793 (sd)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

/-- The active slot, from the other side. -/
def Cross (c : FiniteChartCode) (t : BoundaryPort) (A : Prop) (x : PalmSample) (y : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  ¬ A ∧ (y.1.1 ∈ rightAt x (adr c t) ↔ t.2.2 = 0)

/-- Perimeter when the consumer begins. -/
def rest (c : FiniteChartCode) (t : BoundaryPort) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℤ :=
  (sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .left : ℤ) + sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .right + 2

structure Eat (c : FiniteChartCode) (s t : BoundaryPort) (A : Prop) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  val : ∃ J : ℤ, ∀ y ∈ Comm c s t x P m, sgn t.2.2 * y.2.2 = rimPos x (adr c t) y.1.1 + J + base c t A x y (adr c t) * rimLen x (adr c t) +
    if Cross c t A x y then -sgn t.2.2 * rest c t x P m else 0
  zero : ∀ y ∈ Comm c s t x P m, Cross c t A x y → y.2.2 = 0
  short : ∀ y ∈ Comm c s t x P m, Cross c t A x y → ¬ (sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .left = sideLen x (adr c t) 0 .left ∧
    sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .right = sideLen x (adr c t) 0 .right)
  one : ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, Cross c t A x y → Cross c t A x w → y.1.1 = w.1.1
  thr : ∃ θ : ℤ, ∀ y ∈ Comm c s t x P m, base c t A x y (adr c t) = if rimPos x (adr c t) y.1.1 < θ then 1 else 0
  rt : ¬ A → ∃ T S : ℤ, 0 ≤ S ∧ ∀ y ∈ Comm c s t x P m, (y.1.1 ∈ rightAt x (adr c t) ↔ T < S ∧ T < rimPos x (adr c t) y.1.1 ∧ rimPos x (adr c t) y.1.1 < S ∨
    S < T ∧ (T < rimPos x (adr c t) y.1.1 ∨ rimPos x (adr c t) y.1.1 < S)) ∧ base c t A x y (adr c t) = if rimPos x (adr c t) y.1.1 < S then 1 else 0
  typ : A → ∀ y ∈ Comm c s t x P m, y.2.2 ≠ 0 → ¬ (AtBirth c t.1 (adr c t) ∧ freshAt x (adr c t) = some true) → (y.1.1 ∈ rightAt x (adr c t) ↔ t.2.2 = 1)

theorem pos_nonneg (v : ℕ) : 0 ≤ rimPos x a v := by unfold rimPos; exact Int.natCast_nonneg _

theorem pos_lt {v : ℕ} (h : v ∈ rim x a) : rimPos x a v < rimLen x a := by
  rw [← P1805.rim_length]; unfold rimPos; exact_mod_cast List.idxOf_lt_length_iff.2 h

theorem right_place (H : Alive x n) {R T S : ℕ} (F : Start x n R T S) {v p : ℕ} (hp : Rim x n p v) :
    v ∈ rightAt x n ↔ T < S ∧ T < p ∧ p < S ∨ S < T ∧ (T < p ∨ p < S) := by
  rw [P1793.right_iff]
  have g1 := F.hT; have g2 := F.hS; have g3 := F.len; have g4 := F.cyc; have g5 := F.lt hp
  constructor
  · rintro ⟨g, hg⟩
    rcases F.place hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g', h, -⟩ | ⟨g', h, h1, h2⟩
    · exact (hg.not_t H h).elim
    · exact (hg.not_a H h).elim
    · exact absurd (hg.uniq H h).1 (by simp)
    · omega
  · intro h
    rcases F.place hp with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨g', -, h1, h2⟩ | ⟨g', h, -⟩
    · omega
    · omega
    · omega
    · exact ⟨g', h⟩

/-- **A consumer which moves.** -/
theorem eat_moving (hp : Ports s t) (hx : c.Realized x P m) {r} (hr : (reqs c)[t.1]? = some r) (hb : ∀ a ε, r ≠ .bridge a ε) (h0 : ∀ a, r ≠ .terminal a .start)
    (hA : A ↔ firstAt x P m (reqs c) t.1 = 0) (hon : ∀ y ∈ Comm c s t x P m, y.1.1 ∈ rim x (adr c t)) : Eat c s t A x P m := by
  have ha : r.address = adr c t := by unfold adr; rw [hr]; rfl
  by_cases hex : ∃ y, y ∈ Comm c s t x P m
  swap
  · have no : ∀ y ∈ Comm c s t x P m, False := fun y hy => hex ⟨y, hy⟩
    exact ⟨⟨0, fun y hy => (no y hy).elim⟩, fun y hy => (no y hy).elim, fun y hy => (no y hy).elim, fun y hy => (no y hy).elim, ⟨0, fun y hy => (no y hy).elim⟩,
      fun _ => ⟨0, 0, le_rfl, fun y hy => (no y hy).elim⟩, fun _ y hy => (no y hy).elim⟩
  have C := fun y (hy : y ∈ Comm c s t x P m) => P1793.consumer_dep hx.1 hr hp.consumer_kind (comm_data hp hx hy).choose_spec.2.2.2.2.2.2.1 h0
  rw [ha] at C
  set n := adr c t with hn
  set l := firstAt x P m (reqs c) t.1 with hl
  have C' : ∀ y ∈ Comm c s t x P m, (∃ z, mosaicState x n l = some z) ∧ (t.2.2 = 1 → ¬ IsT x n l y.1.1) ∧ Bd x n l y.1.1 ∧ Dep x n l (sd t.2.2) y.2.2 y.1.1 := fun y hy => by
    obtain ⟨-, g2, g3, g4, g5⟩ := C y hy
    refine ⟨g2, g3, g4, ?_⟩
    rcases g5 with ⟨-, h⟩ | ⟨⟨a, ε, h⟩, -⟩
    · exact h
    · exact (hb a ε h).elim
  obtain ⟨y0, hy0⟩ := hex
  have H := (C y0 hy0).1
  clear C
  obtain ⟨R, T, S, F⟩ := start_of H caller_valid
  have hS : sourceAt x n = S := F.src_eq
  have hR : rimLen x n = R := F.rim_eq
  have hlen : (R : ℤ) = sideLen x n 0 .left + sideLen x n 0 .right + 2 := by exact_mod_cast F.len
  have hbirth : ¬ (AtBirth c t.1 n ∧ freshAt x n = some true) := fun h => h0 n (Option.some.inj (hr.symm.trans h.1))
  have hbase : ∀ y, base c t A x y n = (if rimPos x n y.1.1 < S then 1 else 0) + if A ∧ t.2.2 = 1 ∧ y.2.2 = 0 then 1 else 0 := fun y => by
    unfold base; simp only [hbirth, not_false_eq_true, and_true, hS, ← hn, true_and]
  -- the slot which is active at the consumer
  have act : ∀ y ∈ Comm c s t x P m, (y.1.1 ∈ rightAt x n ↔ t.2.2 = 0) → y.2.2 = 0 ∧ IsA x n l y.1.1 := by
    intro y hy h
    obtain ⟨g2, g3, g4, g5⟩ := C' y hy
    obtain ⟨p, hP⟩ := P1805.place_rim (hon y hy)
    have key : y.2.2 = 0 := by
      rcases hp.consumer_kind with hk | hk
      · obtain ⟨g, hg⟩ := P1793.right_iff.1 (h.2 hk)
        have h1 := P1793.dep_move H (Nat.zero_le _) g2 (P1793.dep_right H F hP hg) g4
        have hT' : ¬ IsT x n l y.1.1 := fun h => hg.not_t H ((isT_iff H (hg.imp fun _ h => h.1) g2).2 h)
        rw [hk] at g5
        exact_mod_cast (P1793.dep_both H g5 h1 hT').1
      · have h1 := P1793.dep_move H (Nat.zero_le _) g2 (P1793.dep_left F hP fun h' => by have := h.1 (P1793.right_iff.2 h'); omega) g4
        rw [hk] at g5
        exact_mod_cast (P1793.dep_both H h1 g5 (g3 hk)).2
    refine ⟨key, ?_⟩
    rw [key] at g5
    rcases g5 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨g, h, h'⟩
    · exact h
    · push_cast at h; omega
    · have := h'.len; push_cast at h; omega
  -- at the first step
  have first : l = 0 → ∀ y ∈ Comm c s t x P m, ¬ (y.1.1 ∈ rightAt x n ∧ t.2.2 = 0) ∧ (y.2.2 = 0 ↔ rimPos x n y.1.1 = S) := by
    intro h y hy
    obtain ⟨g2, g3, g4, g5⟩ := C' y hy
    rw [h] at g5
    obtain ⟨p, hP⟩ := P1805.place_rim (hon y hy)
    rw [(P1805.rim_place hP).2]
    refine ⟨fun h' => ?_, ?_⟩
    · obtain ⟨g, hg⟩ := P1793.right_iff.1 h'.1
      have := (act y hy (iff_of_true h'.1 h'.2)).2
      rw [h] at this
      exact hg.not_a H this
    · have e : ((p : ℤ) = S) ↔ IsA x n 0 y.1.1 := by
        rw [F.act]
        exact ⟨fun h => by rwa [show S = p by omega], fun h => by rw [F.inj hP h]⟩
      rw [e]
      constructor
      · intro h1
        rw [h1] at g5
        rcases g5 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨g, h, h'⟩
        · exact h
        · push_cast at h; omega
        · have := h'.len; push_cast at h; omega
      · intro h1
        exact_mod_cast g5.uniq H (.inl ⟨rfl, h1⟩)
  have rd : ∀ y ∈ Comm c s t x P m, _ := fun y hy =>
    let ⟨g2, g3, g4, g5⟩ := C' y hy
    P1793.rim_read H g2 hp.consumer_kind g3 g4 (δ := 0) (by rw [add_zero]; exact g5) (hon y hy)
  refine ⟨⟨if t.2.2 = 0 then -(S : ℤ) + (sideLen x n l .left - sideLen x n 0 .left) else -(S : ℤ) - R - (sideLen x n l .right - sideLen x n 0 .right), fun y hy => ?_⟩, fun y hy h => ?_, fun y hy h h' => ?_,
    fun y hy w hw h h' => ?_, ?_, fun hnA => ⟨T, S, by omega, fun y hy => ?_⟩, fun hA' y hy hne _ => ?_⟩
  · have h1 := rd y hy
    rw [P1805.rim_length, hR, hS] at h1
    rw [hbase, hR]
    unfold P1793.gap at h1
    unfold Cross rest
    rw [← hl, ← hn]
    by_cases hA' : A
    · have h2 := first (hA.1 hA') y hy
      have h3 : l = 0 := hA.1 hA'
      rw [h3] at h1 ⊢
      have h4 := act y hy
      simp only [hA', not_true_eq_false, false_and, ite_false, true_and]
      rcases hp.consumer_kind with hk | hk
      · have h5 : ¬ y.1.1 ∈ rightAt x n := fun h => h2.1 ⟨h, hk⟩
        simp only [hk, h5, ite_true, ite_false, zero_ne_one, false_and] at h1 ⊢
        split_ifs at h1 ⊢ <;> linarith
      · by_cases h5 : y.1.1 ∈ rightAt x n
        · simp only [hk, h5, ite_true, one_ne_zero, ite_false, true_and] at h1 ⊢
          have h6 : y.2.2 ≠ 0 := fun h6 => by
            obtain ⟨g, hg⟩ := P1793.right_iff.1 h5
            obtain ⟨p, hP⟩ := P1805.place_rim (hon y hy)
            have h7 := h2.2.1 h6
            rw [(P1805.rim_place hP).2] at h7
            exact hg.not_a H ((F.act _).2 (by rwa [show S = p by omega]))
          simp only [h6, ite_false]
          split_ifs at h1 ⊢ <;> linarith
        · have h6 := (h4 (by simp [h5, hk])).1
          have h7 := h2.2.1 h6
          simp only [hk, h6, ite_true, one_ne_zero, ite_false, h7, lt_irrefl, sgn, and_self]
          push_cast; ring
    · simp only [hA', not_false_eq_true, true_and, false_and, ite_false]
      rcases hp.consumer_kind with hk | hk
      · by_cases h5 : y.1.1 ∈ rightAt x n
        · simp only [hk, h5, ite_true, true_iff, sgn] at h1 ⊢
          split_ifs at h1 ⊢ <;> linarith
        · simp only [hk, h5, ite_true, ite_false, false_iff, not_true_eq_false, sgn] at h1 ⊢
          split_ifs at h1 ⊢ <;> linarith
      · by_cases h5 : y.1.1 ∈ rightAt x n
        · simp only [hk, h5, ite_true, one_ne_zero, ite_false, true_iff, sgn] at h1 ⊢
          split_ifs at h1 ⊢ <;> linarith
        · simp only [hk, h5, ite_true, one_ne_zero, ite_false, sgn] at h1 ⊢
          split_ifs at h1 ⊢ <;> linarith
  · exact (act y hy h.2).1
  · obtain ⟨p, hP⟩ := P1805.place_rim (hon y hy)
    have h1 := (act y hy h.2).2
    obtain ⟨σ, hσ⟩ := h1.old H (Nat.pos_of_ne_zero fun h0 => h.1 (hA.2 h0)) (P1805.rim_bd (hon y hy))
    have := hσ.len
    have h1 := h'.1; have h2 := h'.2
    rw [← hl, ← hn] at h1 h2
    cases σ <;> omega
  · exact (act y hy h.2).2.val (act w hw h'.2).2
  · by_cases h : A ∧ t.2.2 = 1
    · refine ⟨S + 1, fun y hy => ?_⟩
      have h2 := (first (hA.1 h.1) y hy).2
      rw [← hn, hbase]
      simp only [h.1, h.2, true_and, h2]
      split_ifs <;> omega
    · refine ⟨S, fun y hy => ?_⟩
      have : ¬ (A ∧ t.2.2 = 1 ∧ y.2.2 = 0) := fun h' => h ⟨h'.1, h'.2.1⟩
      rw [← hn, hbase, ite_eq_right this, add_zero]
  · obtain ⟨p, hP⟩ := P1805.place_rim (hon y hy)
    rw [← hn, hbase]
    simp only [hnA, false_and, ite_false, add_zero, and_true]
    rw [(P1805.rim_place hP).2, right_place H F hP]
    norm_cast
  · have h1 := (first (hA.1 hA') y hy).1
    have h2 := act y hy
    rw [← hn]
    rcases hp.consumer_kind with hk | hk
    · simp only [hk, and_true] at h1
      simp [h1, hk]
    · by_contra h3
      exact hne (h2 (by simp only [hk, iff_true] at h3; simp [h3, hk])).1

end CriticalFK.P1886
