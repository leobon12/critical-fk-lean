import CriticalFK.P504Ring

/-! The inner disk of a ring, read against the ring; a point is allowed. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P504
open S03 Function I01 S08 P160 P487

variable {l q : ℕ} {D : Disk l} {E : Disk q} {w : List Bool}
  {β : Type} (s : FaceDart D E w.length → β) (H : Word l q w)
  (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
include H hs

theorem inner_turn (i j : Fin w.length) (h : cyclicPrev j = i) :
    (w[i] = true → s (.inr (j, false)) = s (.inr (i, false))) ∧
    (w[i] = false → ∀ a, boundaryDart D (l - cf w i.val) = some a →
      s (.inr (j, false)) = s (.inl (.inl (.inl a)))) := by
  have h1 : s (faceNext D E w (.inr (i, true))) = s (.inr (j, false)) := by
    rw [← h]; exact hs (.inr (j, false))
  rw [← h1, next_ring]
  constructor
  · intro hw; rw [hw, ite_eq_left rfl]; rfl
  · intro hw a ha
    rw [hw, ite_eq_right (by simp), base_false hw, boundary_mod, ha]; rfl

omit H hs in
theorem prev_succ (i : ℕ) (h : i + 1 < w.length) :
    cyclicPrev (⟨i+1, h⟩ : Fin w.length) = ⟨i, by omega⟩ := by
  apply Fin.ext
  change (i + 1 + w.length - 1) % w.length = i
  rw [show i + 1 + w.length - 1 = i + w.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem inner_link_pos : ∀ (i : ℕ) (h : i < w.length), cf w i ≠ 0 →
    ∀ a, boundaryDart D (l - cf w i + 1) = some a →
      s (.inr (⟨i, h⟩, false)) = s (.inl (.inl (.inl a))) := by
  intro i
  induction i with
  | zero => intro h h0; exact absurd (by simp [cf]) h0
  | succ i ih =>
    intro h h0 a ha
    have h1 := inner_turn s H hs _ _ (prev_succ i h)
    have h2 := cf_succ (⟨i, by omega⟩ : Fin w.length)
    have h3 := cf_mono w (show i + 1 ≤ w.length by omega)
    rw [H.inner] at h3
    cases hw : w[(⟨i, by omega⟩ : Fin w.length)] with
    | true =>
      rw [hw] at h2
      simp only [Bool.true_eq_false, ite_false, Nat.add_zero] at h2
      rw [h1.1 hw]
      exact ih _ (by omega) a (by rw [← h2]; exact ha)
    | false =>
      rw [hw, ite_eq_left rfl] at h2
      simp only at h2
      refine h1.2 hw a ?_
      rw [← ha]; congr 1; simp only; omega

theorem inner_link_zero : ∀ (i : ℕ) (h : i < w.length), cf w i = 0 →
    s (.inr (⟨i, h⟩, false)) = s (.inr (⟨0, H.pos⟩, false)) := by
  intro i
  induction i with
  | zero => intro h _; rfl
  | succ i ih =>
    intro h h0
    have h1 := inner_turn s H hs _ _ (prev_succ i h)
    have h2 := cf_succ (⟨i, by omega⟩ : Fin w.length)
    simp only at h2
    have hw : w[(⟨i, by omega⟩ : Fin w.length)] = true := by
      by_contra hn
      rw [ite_eq_left (by simpa using hn)] at h2; omega
    rw [h1.1 hw]
    exact ih _ (by omega)

theorem inner_first {a : DiskDart D} (ha : boundaryDart D 1 = some a) :
    s (.inr (⟨0, H.pos⟩, false)) = s (.inl (.inl (.inl a))) := by
  have hl := pos_of_bd ha
  have hn := H.pos
  have hj : cyclicPrev (⟨0, hn⟩ : Fin w.length) = ⟨w.length - 1, by omega⟩ := by
    apply Fin.ext
    change (0 + w.length - 1) % w.length = w.length - 1
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have h1 := inner_turn s H hs _ _ hj
  have h2 := cf_succ (⟨w.length - 1, by omega⟩ : Fin w.length)
  simp only at h2
  rw [show w.length - 1 + 1 = w.length by omega, H.inner] at h2
  cases hw : w[(⟨w.length - 1, by omega⟩ : Fin w.length)] with
  | true =>
    rw [hw] at h2
    simp only [Bool.true_eq_false, ite_false, Nat.add_zero] at h2
    rw [h1.1 hw]
    exact inner_link_pos s H hs _ _ (by omega) a (by rw [← h2, ← ha]; congr 1; omega)
  | false =>
    rw [hw, ite_eq_left rfl] at h2
    refine h1.2 hw a ?_
    rw [← ha]; congr 1; simp only; omega

theorem inner_link (i : Fin w.length) {a : DiskDart D}
    (ha : boundaryDart D (l - cf w i.val + 1) = some a) :
    s (.inr (i, false)) = s (.inl (.inl (.inl a))) := by
  by_cases h : cf w i.val = 0
  · refine (inner_link_zero s H hs i.val i.isLt h).trans (inner_first s H hs ?_)
    rw [← ha, h, show l - 0 + 1 = 1 + l by omega, boundary_period]
  · exact inner_link_pos s H hs i.val i.isLt h a ha

/-- `s` is a function of the vertices of the inner disk. -/
theorem inner_step (a : DiskDart D) : s (.inl (.inl (.inl (diskNext D (diskFlip D a))))) =
    s (.inl (.inl (.inl a))) := by
  rw [← hs (.inl (.inl (.inl a)))]
  change _ = s (faceNext D E w (.inl (.inl (.inl (diskFlip D a)))))
  by_cases h : ∃ i, faceBase D E w i = some (.inl (.inl (.inl (diskFlip D a))))
  · obtain ⟨i, hi, hn⟩ := next_base h
    have hw : w[i] = false := by
      rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, b, _, h⟩ | ⟨h2, b, h⟩
      · cases h
      · cases h
      · exact h2
    rw [base_false hw, boundary_mod] at hi
    obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 hi
    cases h
    rw [hn, hw]
    exact (inner_link s H hs i (bd_next D hb)).symm
  · rw [next_nobase h]

end CriticalFK.P504
