import CriticalFK.P1649Port

/-! P1649: lists which show consecutive places of a side or of a rim. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

/-- The list `I` shows the places `A, ..., B-1` in this order; `R y w`: the label `w` is at the place `y`. -/
def Reads (I : List ℕ) (A B : ℤ) (R : ℤ → ℕ → Prop) : Prop :=
  (I.length = (B - A).toNat) ∧ ∀ (k : ℕ) w, I[k]? = some w → ∀ w', R (A + k) w' ↔ w = w'

theorem Reads.run {I : List ℕ} {A B : ℤ} {R : ℤ → ℕ → Prop} (H : Reads I A B R) :
    I = run (fun y => I[(y - A).toNat]?.getD 0) A B ∧ ∀ y, A ≤ y → y < B → ∀ w, I[(y - A).toNat]?.getD 0 = w ↔ R y w := by
  obtain ⟨h1, h2⟩ := H
  constructor
  · refine List.ext_getElem (by simp [P1649.run, h1]) fun k k1 k2 => ?_
    simp only [P1649.run, List.getElem_map, List.getElem_range]
    rw [show (A + (k : ℤ) - A).toNat = k by omega, List.getElem?_eq_getElem k1]; rfl
  · intro y h3 h4 w
    have h5 : (y - A).toNat < I.length := by omega
    have h6 := h2 _ _ (List.getElem?_eq_getElem h5) w
    rw [show A + ((y - A).toNat : ℤ) = y by omega] at h6
    rw [List.getElem?_eq_getElem h5, h6]; rfl

theorem filter_range {α : Type*} (L : List α) (q : α → Bool) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L.length)
    (h : ∀ k (hk : k < L.length), q L[k] = true ↔ a ≤ k ∧ k < b) : L.filter q = (L.drop a).take (b - a) := by
  have e : L = L.take a ++ ((L.drop a).take (b - a) ++ L.drop b) := by
    conv_lhs => rw [← List.take_append_drop a L, ← List.take_append_drop (b - a) (L.drop a), List.drop_drop, show a + (b - a) = b by omega]
  conv_lhs => rw [e]
  rw [List.filter_append, List.filter_append]
  have h1 : (L.take a).filter q = [] := by
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_take] at hk
    rw [List.getElem_take, h k (by omega)]; omega
  have h2 : (L.drop b).filter q = [] := by
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_drop] at hk
    rw [List.getElem_drop, h (b + k) (by omega)]; omega
  have h3 : ((L.drop a).take (b - a)).filter q = (L.drop a).take (b - a) := by
    refine List.filter_eq_self.2 fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_take, List.length_drop] at hk
    rw [List.getElem_take, List.getElem_drop, h (a + k) (by omega)]; omega
  rw [h1, h2, h3]; simp

/-- A part of a list which shows places. -/
theorem Reads.filter {L : List ℕ} {N : ℕ} {R : ℤ → ℕ → Prop} (H : Reads L 0 N R) (q : ℕ → Bool) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N)
    (h : ∀ k w, k < N → R k w → (q w = true ↔ a ≤ k ∧ k < b)) : Reads (L.filter q) a b R := by
  obtain ⟨h1, h2⟩ := H
  have hl : L.length = N := by omega
  rw [filter_range L q a b hab (by omega) fun k hk => h k _ (by omega) (by simpa using (h2 k _ (List.getElem?_eq_getElem hk) _).2 rfl)]
  refine ⟨by rw [List.length_take, List.length_drop]; omega, fun k w hw => ?_⟩
  rw [List.getElem?_take] at hw
  split_ifs at hw with h3
  rw [List.getElem?_drop] at hw
  have := h2 _ _ hw
  rwa [show (0 : ℤ) + ((a + k : ℕ) : ℤ) = a + k by push_cast; ring] at this

variable {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {N : Set S12.Address} {n : S12.Address} {t : MosaicTime} {v v' : ℕ → ℕ}

theorem Good.of_reads {I : ℕ → List ℕ} {A B : ℕ → ℤ} {R : ℕ → ℤ → ℕ → Prop} (hR : ∀ᶠ j in atTop, Reads (I j) (A j) (B j) (R j))
    (hi : ∀ᶠ j in atTop, ∀ y y' w, A j ≤ y → y < B j → A j ≤ y' → y' < B j → R j y w → R j y' w → y = y')
    (hmem : ∀ v, Tame X P h m N v → Settles fun j => ∃ y, A j ≤ y ∧ y < B j ∧ R j y (v j))
    (hord : ∀ v v', Tame X P h m N v → Tame X P h m N v' → Settles fun j => ∃ y y', A j ≤ y ∧ y < B j ∧ A j ≤ y' ∧ y' < B j ∧ y < y' ∧ R j y (v j) ∧ R j y' (v' j))
    (hAB : Settles fun j => A j < B j)
    (e1 : (∀ᶠ j in atTop, A j < B j) → ∃ v, Tame X P h m N v ∧ ∀ᶠ j in atTop, R j (A j) (v j))
    (e2 : (∀ᶠ j in atTop, A j < B j) → ∃ v, Tame X P h m N v ∧ ∀ᶠ j in atTop, R j (B j - 1) (v j)) : Good X P h m N I :=
  (Good.of_run (f := fun j y => (I j)[(y - A j).toNat]?.getD 0) (A := A) (B := B) (R := fun y w j => R j y w) (hR.mono fun _ h => h.run.2) hi hmem hord hAB e1 e2).congr
    (hR.mono fun _ h => h.run.1)

/-! Places on one side: 0 is the active slot, `d` is `d` slots down the side, the last one is the target. -/

def Dep (x : PalmSample) (n : S12.Address) (l : ℕ) (s : F14.Side) (y : ℤ) (w : ℕ) : Prop :=
  (y = 0 ∧ IsA x n l w) ∨ (y = sideLen x n l s + 1 ∧ IsT x n l w) ∨ ∃ g : ℕ, (g : ℤ) = sideLen x n l s - y ∧ On x n l s g w

section one
variable {x : PalmSample} {l : ℕ} {s : F14.Side}

theorem Dep.uniq (H : Alive x n) {y y' : ℤ} {w : ℕ} (h : Dep x n l s y w) (h' : Dep x n l s y' w) : y = y' := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨g, hg, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨g', hg', h'⟩
  · rfl
  · exact (h.not_t H h').elim
  · exact (h'.not_a H h).elim
  · exact (h'.not_t H h).elim
  · rfl
  · exact (h'.not_t H h).elim
  · exact (h.not_a H h').elim
  · exact (h.not_t H h').elim
  · have := (h.uniq H h').2; omega

theorem Dep.val {y : ℤ} {w w' : ℕ} (h : Dep x n l s y w) (h' : Dep x n l s y w') : w = w' := by
  rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩ <;> rcases h' with ⟨h1, h'⟩ | ⟨h1, h'⟩ | ⟨g', hg', h'⟩
  · exact h.val h'
  · omega
  · have := h'.len; omega
  · omega
  · exact h.val h'
  · omega
  · have := h.len; omega
  · omega
  · obtain rfl : g = g' := by omega
    exact h.val h'

/-- The whole side with the active slot and the target. -/
theorem dep_reads (s : F14.Side) {z} (hz : mosaicState x n l = some z) :
    Reads ((z.frame.active :: (z.frame.sideList s).reverse) ++ [z.frame.target]) 0 ((sideLen x n l s + 2 : ℕ) : ℤ) (Dep x n l s) := by
  have hl := sideLen_eq hz s
  refine ⟨by simp; omega, fun k w hw => ?_⟩
  have key : Dep x n l s (0 + k) w := by
    rcases Nat.lt_or_ge k ((z.frame.active :: (z.frame.sideList s).reverse).length) with h1 | h1
    · rw [List.getElem?_append_left h1] at hw
      cases k with
      | zero => exact .inl ⟨by simp, z, hz, by simpa using hw⟩
      | succ k =>
        rw [List.length_cons, List.length_reverse] at h1
        rw [List.getElem?_cons_succ, List.getElem?_reverse (by omega)] at hw
        exact .inr (.inr ⟨_, by omega, z, hz, hw⟩)
    · rw [List.getElem?_append_right h1] at hw
      have h2 := (List.getElem?_eq_some_iff.1 hw).1
      rw [List.length_cons, List.length_reverse] at h1 h2
      rw [List.length_singleton] at h2
      refine .inr (.inl ⟨by omega, z, hz, ?_⟩)
      rw [show k - (z.frame.active :: (z.frame.sideList s).reverse).length = 0 by simp; omega] at hw
      simpa using hw
  exact fun w' => ⟨fun h => key.val h, fun h => h ▸ key⟩
end one

/-- **An interval on a side.** -/
theorem Good.side (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (s : F14.Side) {A B : ℕ → ℤ} {I : ℕ → List ℕ}
    (hA : Hgt X P h m n s fun j => sideLen (X j) n (stp X P h m n t j) s - A j) (hB : Hgt X P h m n s fun j => sideLen (X j) n (stp X P h m n t j) s - B j)
    (hr : ∀ᶠ j in atTop, 0 ≤ A j ∧ B j ≤ sideLen (X j) n (stp X P h m n t j) s + 2)
    (hI : ∀ᶠ j in atTop, Reads (I j) (A j) (B j) (Dep (X j) n (stp X P h m n t j) s)) : Good X P h m N I := by
  have hs := C.side hn ht s
  have st := C.state hn ht
  have at0 := (hs.le C hA).congr (q := fun j => A j ≤ 0) (.of_forall fun j => by omega)
  have at1 := (hB.lt C hs).congr (q := fun j => 0 < B j) (.of_forall fun j => by omega)
  have at2 := ((Hgt.const (-1)).le C hA).congr (q := fun j => A j ≤ sideLen (X j) n (stp X P h m n t j) s + 1) (.of_forall fun j => by omega)
  have at3 := (hB.lt C (Hgt.const (-1))).congr (q := fun j => sideLen (X j) n (stp X P h m n t j) s + 1 < B j) (.of_forall fun j => by omega)
  have mem : ∀ {v}, Loc X P h m n t v → Settles fun j => ∃ y, A j ≤ y ∧ y < B j ∧ Dep (X j) n (stp X P h m n t j) s y (v j) := by
    intro v L
    refine (((at0.and at1).and L.act).or (((at2.and at3).and L.tgt).or ((L.on s _ (hA.add 1)).and (L.on s _ (hB.add 1)).not))).congr ?_
    filter_upwards [st] with j ⟨H, _⟩
    constructor
    · rintro ⟨y, h1, h2, ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨g, h3, h4⟩⟩
      · exact .inl ⟨⟨h1, h2⟩, h3⟩
      · exact .inr (.inl ⟨⟨h1, h2⟩, h3⟩)
      · refine .inr (.inr ⟨⟨g, by omega, h4⟩, ?_⟩)
        rintro ⟨g', h5, h6⟩
        have := (h4.uniq H h6).2; omega
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨g, h3, h4⟩, h5⟩)
      · exact ⟨0, h1, h2, .inl ⟨rfl, h3⟩⟩
      · exact ⟨_, h1, h2, .inr (.inl ⟨rfl, h3⟩)⟩
      · refine ⟨sideLen (X j) n (stp X P h m n t j) s - g, by omega, ?_, .inr (.inr ⟨g, by omega, h4⟩)⟩
        by_contra h6
        exact h5 ⟨g, by omega, h4⟩
  have own : ∀ {y : ℕ → ℤ}, (Hgt X P h m n s fun j => sideLen (X j) n (stp X P h m n t j) s - y j) →
      (∀ᶠ j in atTop, 0 ≤ y j ∧ y j < sideLen (X j) n (stp X P h m n t j) s + 2) →
      ∃ v, Tame X P h m N v ∧ ∀ᶠ j in atTop, Dep (X j) n (stp X P h m n t j) s (y j) (v j) := by
    intro y hy hb
    have ex : ∀ᶠ j in atTop, ∃ w, Dep (X j) n (stp X P h m n t j) s (y j) w := by
      filter_upwards [hb, st] with j ⟨h1, h2⟩ ⟨_, z, hz⟩
      obtain ⟨h3, h4⟩ := dep_reads s hz
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h1
      have h5 : k < ((z.frame.active :: (z.frame.sideList s).reverse) ++ [z.frame.target]).length := by omega
      have := (h4 k _ (List.getElem?_eq_getElem h5) _).2 rfl
      rw [zero_add, ← hk] at this; exact ⟨_, this⟩
    let v : ℕ → ℕ := fun j => if h : ∃ w, Dep (X j) n (stp X P h m n t j) s (y j) w then h.choose else 0
    have hv : ∀ᶠ j in atTop, Dep (X j) n (stp X P h m n t j) s (y j) (v j) := ex.mono fun j h => by
      simp only [v, dite_eq_left h]; exact h.choose_spec
    refine ⟨v, ⟨n, hn, Own.of_home C hn ht ?_ ?_⟩, hv⟩
    · rcases hy.eq C hs with q | q
      · refine .inr (.inl ?_)
        filter_upwards [q, hv] with j q1 q2
        rcases q2 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
        · exact h
        · omega
        · have := h.len; omega
      rcases hy.eq C (Hgt.const (-1)) with q' | q'
      · refine .inr (.inr (.inl ?_))
        filter_upwards [q', hv] with j q1 q2
        rcases q2 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
        · omega
        · exact h
        · omega
      · refine .inr (.inr (.inr ⟨s, _, hy, ?_⟩))
        filter_upwards [q, q', hv] with j q0 q1 q2
        rcases q2 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
        · exact absurd (by omega) q0
        · exact absurd (by omega) q1
        · exact ⟨g, hg, h⟩
    · filter_upwards [hv, st] with j q2 ⟨H, _⟩
      rcases q2 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
      · exact h.bd H
      · exact h.bd H
      · exact h.bd H
  refine Good.of_reads hI (st.mono fun j H y y' w _ _ _ _ h1 h2 => h1.uniq H.1 h2) (fun v ⟨a, ha, hv⟩ => mem (tame_loc C ha hv hn ht)) ?_ ?_ ?_ ?_
  · rintro v v' ⟨a, ha, hv⟩ ⟨a', ha', hv'⟩
    have L := tame_loc C ha hv hn ht
    have L' := tame_loc C ha' hv' hn ht
    refine ((mem L).and ((mem L').and ((L.act.and L'.act.not).or ((L'.tgt.and L.tgt.not).or (tame_pair C ha' hv' ha hv hn ht s))))).congr ?_
    filter_upwards [st] with j ⟨H, _⟩
    constructor
    · rintro ⟨y, y', h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨⟨y, h1, h2, h6⟩, ⟨y', h3, h4, h7⟩, ?_⟩
      rcases h6 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩ <;> rcases h7 with ⟨h0', h'⟩ | ⟨h0', h'⟩ | ⟨g', hg', h'⟩
      · omega
      · exact .inl ⟨h, fun h8 => h8.not_t H h'⟩
      · exact .inl ⟨h, h'.not_a H⟩
      · omega
      · omega
      · omega
      · have := h.len; omega
      · exact .inr (.inl ⟨h', h.not_t H⟩)
      · exact .inr (.inr ⟨g', g, by omega, h', h⟩)
    · rintro ⟨⟨y, h1, h2, h6⟩, ⟨y', h3, h4, h7⟩, h8⟩
      refine ⟨y, y', h1, h2, h3, h4, ?_, h6, h7⟩
      rcases h6 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩ <;> rcases h7 with ⟨h0', h'⟩ | ⟨h0', h'⟩ | ⟨g', hg', h'⟩ <;>
        rcases h8 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨g1, g2, q0, q1, q2⟩
      all_goals first
        | omega
        | exact absurd h' q2
        | exact absurd h q2
        | exact absurd q1 (h.not_a H)
        | exact absurd q1 (h'.not_t H)
        | exact absurd q1 (IsA.not_t H h')
        | exact absurd h (IsA.not_t H q1)
        | exact absurd h (q2.not_a H)
        | exact absurd h (q2.not_t H)
        | exact absurd h' (q1.not_a H)
        | (have := h'.len; omega)
        | (have := h.len; omega)
        | (have := (h.uniq H q2).2; have := (h'.uniq H q1).2; omega)
  · exact (hB.lt C hA).congr (.of_forall fun j => by omega)
  · intro hlt
    exact own hA (by filter_upwards [hr, hlt] with j a b; omega)
  · intro hlt
    exact own ((hB.add 1).congr (.of_forall fun j => by ring)) (by filter_upwards [hr, hlt] with j a b; omega)

end CriticalFK.P1649
