import CriticalFK.P480Chord

/-! P480: the ring surgery of `S48.Attach` is the ring gluing of P73. -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P480
open Equiv ST1 S03 P84 S48

/-- `D` is the ring join with the word of bases `word`, inside `C`, outside `E₀`. -/
def FcJ (D C E₀ : S08.Filling) (word : List Bool) : Prop :=
  ∃ e, IsJoin D (I01.faceFlip C.2 E₀.2) (I01.faceNext C.2 E₀.2 word) (I01.faceCrossed C.2 E₀.2)
    (.inl (.inr false)) e

theorem rank_eq {m : ℕ} (w : Fin m → Bool) (b : Bool) (word : List Bool) (h : word.length = m)
    (hw : ∀ i : Fin word.length, word[i] = w (Fin.cast h i)) (n : ℕ) (hn : n ≤ m) :
    ((word.take n).filter (fun x => x == b)).length = rk w n b := by
  induction n with
  | zero => simp [rk_zero]
  | succ n ih =>
    have hl : n < word.length := by omega
    rw [List.take_succ_eq_append_getElem hl, List.filter_append, List.length_append, ih (by omega),
      rk_succ w ⟨n, by omega⟩ b, show w ⟨n, by omega⟩ = word[n] from (hw ⟨n, hl⟩).symm]
    congr 1
    by_cases hb : word[n] = b <;> simp [hb]

theorem rank_surj {m : ℕ} (w : Fin m → Bool) (b : Bool) (r n : ℕ) (hn : n ≤ m) (h : r < rk w n b) :
    ∃ i : Fin m, w i = b ∧ rk w i.val b = r := by
  induction n with
  | zero => rw [rk_zero] at h; omega
  | succ n ih =>
    have h1 := rk_succ w ⟨n, by omega⟩ b
    by_cases h2 : r < rk w n b
    · exact ih (by omega) h2
    · refine ⟨⟨n, by omega⟩, ?_⟩
      dsimp only at h1 ⊢
      split_ifs at h1 with h3
      · exact ⟨h3, by omega⟩
      · omega

theorem mod_cast1 {m n i : ℕ} (h : m = n) : (i + m - 1) % m = (i + n - 1) % n := by rw [h]
theorem mod_cast2 {m n i : ℕ} (h : m = n) : (i + 1) % m = (i + 1) % n := by rw [h]

section
variable {l q k : ℕ} (C : Disk l) (E : Disk q) (hk : 0 < k) (hle : k ≤ q + 1) (w : P73.BaseRing k l)
  (word : List Bool) (h : word.length = k + l) (hw : ∀ i : Fin word.length, word[i] = w.val.val (Fin.cast h i))

def faInner : (DiskDart C ⊕ DiskDart E) ⊕ Bool ≃ P73.FaceOuter E C where
  toFun
    | .inl (.inl a) => .inr a
    | .inl (.inr a) => .inl (.inl (.inl a))
    | .inr true => .inl (.inr ())
    | .inr false => .inl (.inl (.inr ()))
  invFun
    | .inr a => .inl (.inl a)
    | .inl (.inl (.inl a)) => .inl (.inr a)
    | .inl (.inr ()) => .inr true
    | .inl (.inl (.inr ())) => .inr false
  left_inv := by rintro ((a | a) | (_ | _)) <;> rfl
  right_inv := by rintro (((a | ⟨⟩) | ⟨⟩) | a) <;> rfl

def faMap : I01.FaceDart C E word.length ≃ P73.FaceOuter E C ⊕ (Fin (k + l) × Bool) :=
  sumCongr (faInner C E) (prodCongr (finCongr h) (Equiv.refl _))

include hw in
/-- The two lists of bases agree. -/
theorem base_eq (i : Fin word.length) : ∃ y, I01.faceBase C E word i = some (.inl y) ∧
    faInner C E y = (P73.faceRing E C k hk hle w.val).base (Fin.cast h i) := by
  have hr : ((word.take i.val).filter (fun b => b == word[i])).length =
      rk w.val.val i.val (w.val.val (Fin.cast h i)) := by
    rw [rank_eq w.val.val _ word h hw i.val (by omega), hw i]
  unfold I01.faceBase
  dsimp only
  rw [hr, hw i]
  cases hi : w.val.val (Fin.cast h i)
  · obtain ⟨d, h1, h2⟩ := P73.faceRing_red_at E C k hk hle w.val _ hi
    rw [h2]
    rw [show (Fin.cast h i).val = i.val from rfl] at h1
    refine ⟨.inl (.inl d), ?_, rfl⟩
    simp [h1]
  · rw [P73.faceRing_blue E C k hk hle w.val _ hi]
    have hlt : rk w.val.val i.val true < k := rk_lt w.val _ true hi
    simp only [↓reduceIte, Fin.val_cast]
    split_ifs with h0
    · exact ⟨.inr true, rfl, by rw [h0]; rfl⟩
    · obtain ⟨d, h1, h2⟩ := chord_slot E k hle _ (Nat.one_le_iff_ne_zero.mpr h0) hlt
      exact ⟨.inl (.inr d), by rw [h1]; rfl, by rw [h2]; rfl⟩

theorem fa_flip (a : I01.FaceDart C E word.length) :
    faMap C E word h (I01.faceFlip C E a) = (P73.faceRing E C k hk hle w.val).gFlip (faMap C E word h a) := by
  rcases a with ((a | a) | (_ | _)) | ⟨i, _ | _⟩
  · exact congrArg (fun z => Sum.inl (Sum.inr z)) (dA_apply C a).symm
  · refine congrArg Sum.inl (congrArg Sum.inl ((congrArg Sum.inl (congrArg Sum.inl ?_)).trans (P73.chordFlip_old E a).symm))
    exact (dFlip_eq E a).symm
  · exact congrArg (fun z => Sum.inl (Sum.inl z)) (P73.chordFlip_root E).symm
  · exact congrArg (fun z => Sum.inl (Sum.inl z)) (P73.chordFlip_new E).symm
  · refine congrArg (fun z => Sum.inr (z, true)) (Fin.ext ?_)
    exact mod_cast1 h
  · refine congrArg (fun z => Sum.inr (z, false)) (Fin.ext ?_)
    exact mod_cast2 h

include hw in
theorem fa_next (a : I01.FaceDart C E word.length) :
    faMap C E word h (I01.faceNext C E word a) = (P73.faceRing E C k hk hle w.val).gNext (faMap C E word h a) := by
  let G := P73.faceRing E C k hk hle w.val
  have hB := base_eq C E hk hle w word h hw
  have hG : ∀ i, G.w i = w.val.val i := fun _ => rfl
  rcases a with a | ⟨i, b⟩
  · by_cases hx : ∃ i, I01.faceBase C E word i = some (.inl a)
    · have hc := hx.choose_spec
      obtain ⟨y, h1, h2⟩ := hB hx.choose
      rw [hc] at h1
      cases h1
      have e1 : I01.faceNext C E word (.inl a) = .inr (hx.choose, word[hx.choose]) := by
        rw [I01.faceNext]; exact dite_eq_left hx
      rw [e1]
      change _ = G.gNext (.inl (faInner C E a))
      rw [h2, G.gNext_base, hG]
      change Sum.inr (Fin.cast h hx.choose, word[hx.choose]) = _
      rw [hw]
    · have hn : ∀ i, G.base i ≠ faInner C E a := by
        intro i hi
        obtain ⟨y, h1, h2⟩ := hB (Fin.cast h.symm i)
        refine hx ⟨_, h1.trans ?_⟩
        rw [(faInner C E).injective (h2.trans hi)]
      change _ = G.gNext (.inl (faInner C E a))
      rw [G.gNext_out _ hn]
      have hblue : ∀ r < k, ∃ i, w.val.val i = true ∧ rk w.val.val i.val true = r := by
        intro r hr
        exact rank_surj w.val.val true r (k + l) le_rfl (by rw [rk_tot]; exact hr)
      have hslot : ∀ r < k, .inl ((P73.chordFace E k)^[r] (.inr ())) ≠ faInner C E a := by
        intro r hr
        obtain ⟨i, hi, hi'⟩ := hblue r hr
        rw [← hi', ← P73.faceRing_blue E C k hk hle w.val i hi]
        exact hn i
      have hcount : (word.filter id).length = k := by
        have := rank_eq w.val.val true word h hw (k + l) le_rfl
        rw [List.take_of_length_le h.le, rk_tot] at this
        rwa [show (fun x : Bool => x == true) = id by funext x; simp] at this
      rcases a with (a | a) | (_ | _)
      · have e1 : I01.faceNext C E word (.inl (.inl (.inl a))) = .inl (.inl (.inl (diskNext C a))) := by
          rw [I01.faceNext]; exact dite_eq_right hx
        rw [e1]
        exact congrArg (fun z => Sum.inl (Sum.inr z)) (dP_apply C a).symm
      · have e1 : I01.faceNext C E word (.inl (.inl (.inr a))) =
            if boundaryDart E (q - 1) = some a then .inl (.inr false) else .inl (.inl (.inr (diskNext E a))) := by
          rw [I01.faceNext]; exact dite_eq_right hx
        rw [e1]
        change _ = Sum.inl (Sum.inl (P73.chordFace E k (.inl (.inl a))))
        rw [chord_old' E k hk hle a]
        · split_ifs <;> rfl
        · intro r h1 hr he
          obtain ⟨d, h2, h3⟩ := chord_slot E k hle r h1 hr
          rw [he] at h2
          cases h2
          exact hslot r hr (by rw [h3]; rfl)
      · have e1 : I01.faceNext C E word (.inl (.inr false)) =
            (if (word.filter id).length - 1 < q then (boundaryDart E ((word.filter id).length - 1)).map
              (Sum.inl ∘ Sum.inl ∘ Sum.inr) else none).getD (.inl (.inr false)) := by
          rw [I01.faceNext]; exact dite_eq_right hx
        rw [e1, hcount]
        change _ = Sum.inl (Sum.inl (P73.chordFace E k (.inl (.inr ()))))
        rw [chord_root' E k hk hle]
        split_ifs
        · cases boundaryDart E (k - 1) <;> rfl
        · rfl
      · exact (hslot 0 hk rfl).elim
  · change _ = G.gNext (.inr (Fin.cast h i, b))
    change faMap C E word h (if b = word[i] then .inr (i, !b) else _) = (if b = G.w (Fin.cast h i) then _ else _)
    obtain ⟨y, h1, h2⟩ := hB i
    rw [h1, hG, hw i]
    split_ifs
    · rfl
    · exact congrArg Sum.inl h2

end

theorem fcJ_iff {p l q k : ℕ} (T : PositiveDisk p) (C : Disk l) (E : Disk q) (hk : 0 < k) (hle : k ≤ q + 1)
    (w : P73.BaseRing k l) (word : List Bool) (h : word.length = k + l)
    (hw : ∀ i : Fin word.length, word[i] = w.val.val (Fin.cast h i)) :
    FcJ ⟨p, .inr T⟩ ⟨l, C⟩ ⟨q, E⟩ word ↔ Nonempty (P72.Enc (representative T.2.val)
      (P73.faceRing E C k hk hle w.val).flipP (P73.faceRing E C k hk hle w.val).nextP
      (P73.faceRingCrossed E C k hk hle w) (.inl (P73.faceRoot E C))) := by
  refine join_enc T (faMap C E word h) (fa_flip C E hk hle w word h) (fa_next C E hk hle w word h hw) ?_
  rintro (((a | a) | (_ | _)) | ⟨i, _ | _⟩) <;> exact Iff.rfl

end CriticalFK.P480
