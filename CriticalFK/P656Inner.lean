import CriticalFK.P490Face

/-! P656: turns on the inside of an exposed ring. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open S03 I01 P490

variable {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool}

theorem inner_turn_link (H : RW D E w) (i : Fin w.length) :
    (w[cyclicPrev i] = true ∧
      faceNext D E w (.inr (cyclicPrev i, true)) = .inr (cyclicPrev i, false)) ∨
    ∃ a, w[cyclicPrev i] = false ∧
      boundaryDart D (k - ct w false (cyclicPrev i).val) = some a ∧
      faceNext D E w (.inr (cyclicPrev i, true)) = .inl (.inl (.inl a)) := by
  cases h : w[cyclicPrev i] with
  | true => exact .inl ⟨rfl, by rw [next_ring, h]; rfl⟩
  | false =>
    have hk : ct w false (cyclicPrev i).val < k := H.inner ▸ ct_lt h
    obtain ⟨a, ha⟩ := bd_exists D (by omega) (k - ct w false (cyclicPrev i).val)
    refine .inr ⟨a, rfl, ha, ?_⟩
    rw [next_ring, h, ite_eq_right (by decide), ring_base_false h, P160.boundary_mod, ha]
    rfl

theorem inner_link_inv {β : Type*} (s : FaceDart D E w.length → β)
    (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    (hk : 0 < k) (i : Fin w.length) {a : DiskDart D}
    (ha : boundaryDart D (k - ct w false i.val + 1) = some a) :
    s (.inr (i, false)) = s (.inl (.inl (.inl a))) := by
  have dn : ∀ i : Fin w.length,
      boundaryDart D (k - ct w false ((cyclicPrev i).val + 1) + 1) =
        boundaryDart D (k - ct w false i.val + 1) := by
    intro i
    rcases P160.prev_cases i with h | ⟨h, h'⟩
    · rw [← h]
    · rw [h, h', ct_zero, H.inner, Nat.sub_self, Nat.sub_zero, Nat.zero_add,
        Nat.add_comm k 1]
      exact (P160.boundary_period D 1).symm
  let C : Fin w.length → Prop := fun i => ∀ a,
    boundaryDart D (k - ct w false i.val + 1) = some a →
      s (.inr (i, false)) = s (.inl (.inl (.inl a)))
  have step : ∀ i, (w[cyclicPrev i] = false ∨ C (cyclicPrev i)) → C i := by
    intro i hc a ha
    have hturn := hs (.inr (i, false))
    change s (faceNext D E w (.inr (cyclicPrev i, true))) = _ at hturn
    rcases inner_turn_link H i with ⟨h, ht⟩ | ⟨b, h, hb, ht⟩
    · rcases hc with hc | hc
      · rw [h] at hc; cases hc
      · rw [← hturn, ht]
        apply hc a
        rw [← ha, ← dn i, ct_succ, h]
        rfl
    · rw [← hturn, ht]
      have hlt : ct w false (cyclicPrev i).val < k := H.inner ▸ ct_lt h
      rw [← dn i, ct_succ, h, ite_eq_left rfl,
        show k - (ct w false (cyclicPrev i).val + 1) + 1 =
          k - ct w false (cyclicPrev i).val by omega, hb] at ha
      cases ha; rfl
  obtain ⟨j, hj, _⟩ := ct_surj (w := w) (b := false) (c := 0) (by rw [H.inner]; exact hk)
  have hn := H.pos
  have pv : ∀ (m : ℕ) (h : m + 1 < w.length),
      cyclicPrev (⟨m+1, h⟩ : Fin w.length) = ⟨m, by omega⟩ := by
    intro m h
    apply Fin.ext
    change (m + 1 + w.length - 1) % w.length = m
    rw [show m + 1 + w.length - 1 = m + w.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have up : ∀ r m (hm : m < w.length),
      (w[(⟨m, hm⟩ : Fin w.length)] = false ∨ C ⟨m, hm⟩) → m+r=w.length-1 →
      w[(⟨w.length-1, by omega⟩ : Fin w.length)] = false ∨ C ⟨w.length-1, by omega⟩ := by
    intro r
    induction r with
    | zero =>
      intro m hm h h'
      obtain rfl : m = w.length-1 := by omega
      exact h
    | succ r ih =>
      intro m hm h h'
      exact ih (m+1) (by omega) (.inr (step _ (by simpa only [pv m (by omega)] using h))) (by omega)
  have hlast := up (w.length-1-j.val) j.val j.isLt (.inl hj) (by have := j.isLt; omega)
  have first : C ⟨0, hn⟩ := by
    apply step
    have hp : cyclicPrev (⟨0, hn⟩ : Fin w.length) = ⟨w.length-1, by omega⟩ := by
      apply Fin.ext
      change (0+w.length-1) % w.length = w.length-1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    simpa only [hp] using hlast
  have hall : ∀ m (hm : m < w.length), C ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => exact fun _ => first
    | succ m ih => exact fun hm => step _ (.inr (by rw [pv m hm]; exact ih _))
  exact hall i.val i.isLt a ha

theorem inner_inv {β : Type*} (s : FaceDart D E w.length → β)
    (H : RW D E w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    (a : DiskDart D) :
    s (.inl (.inl (.inl (diskNext D (diskFlip D a))))) = s (.inl (.inl (.inl a))) := by
  rw [← hs (.inl (.inl (.inl a)))]
  change _ = s (faceNext D E w (.inl (.inl (.inl (diskFlip D a)))))
  by_cases hb : ∃ i, faceBase D E w i = some (.inl (.inl (.inl (diskFlip D a))))
  · obtain ⟨i, hi, ht⟩ := next_base hb
    rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, b, _, h⟩ | ⟨hf, b, _, h⟩
    · cases h
    · cases h
    · cases h
      have hbase := hi
      rw [ring_base_false hf, P160.boundary_mod] at hbase
      have he : boundaryDart D (k-ct w false i.val) = some (diskFlip D a) := by
        simpa using hbase
      rw [ht, hf]
      exact (inner_link_inv s H hs (pos_of_dart a) i (bd_next D he)).symm
  · rw [next_nobase hb]

theorem face_turn_inner {T : S08.Filling} {e} {β : Type*} {s : DiskDart T.2 → β}
    (H : RW D E w) (h : FJoin D E w T e) (hs : Turn T s) :
    Turn ⟨k,D⟩ (fun a => s (e (.inl (.inl (.inl a))))) :=
  inner_inv (s ∘ e) H (face_turn h hs)

end CriticalFK.P656
