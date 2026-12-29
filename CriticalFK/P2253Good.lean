import CriticalFK.P1647Track

/-! P2253, part 1, lists. `Good w S D`: two labels which S and D have in common and whose numbers in S differ by at most w have the same distance in D, and all labels of S between them are in D, in the same or in the opposite order.
Steps along one caller: from the rim to a side at the start (`rim_side`; here w must be smaller than the other side), from a side to the same side later (`side_step`), from a side to the rim of a child (`side_child`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2253
open I01 S08 S03 P799 P961 P965 P872 P1647

/-- Common labels which are close in S are consecutive in S and D. -/
def Good (w : ℕ) (S D : List ℕ) : Prop :=
  ∀ n n' m m' ℓ ℓ' : ℕ, S[n]? = some ℓ → S[n']? = some ℓ' → D[m]? = some ℓ → D[m']? = some ℓ' → |(n' : ℤ) - n| ≤ w →
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (m' : ℤ) - m = τ * ((n' : ℤ) - n) ∧ ∀ e : ℕ, min n n' ≤ e → e ≤ max n n' → ∃ v f : ℕ, S[e]? = some v ∧ D[f]? = some v ∧ (f : ℤ) - m = τ * ((e : ℤ) - n)

theorem Good.none {w : ℕ} {S D : List ℕ} (h : ∀ v ∈ S, v ∉ D) : Good w S D :=
  fun _ _ _ _ _ _ h1 _ h3 _ _ => (h _ (List.mem_of_getElem? h1) (List.mem_of_getElem? h3)).elim

theorem place_one {S : List ℕ} (h : S.Nodup) {n m v : ℕ} (h1 : S[n]? = some v) (h2 : S[m]? = some v) : n = m :=
  (h.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1).1 (h1.trans h2.symm)

theorem Good.refl {w : ℕ} {S : List ℕ} (h : S.Nodup) : Good w S S := by
  intro n n' m m' ℓ ℓ' h1 h2 h3 h4 _
  obtain rfl := place_one h h1 h3
  obtain rfl := place_one h h2 h4
  refine ⟨1, .inl rfl, by ring, fun e _ e2 => ?_⟩
  have l1 := (List.getElem?_eq_some_iff.1 h1).1
  have l2 := (List.getElem?_eq_some_iff.1 h2).1
  have l3 : e < S.length := by omega
  exact ⟨_, e, List.getElem?_eq_getElem l3, List.getElem?_eq_getElem l3, by ring⟩

/-- **Composition.** -/
theorem Good.trans {w : ℕ} {S D D' : List ℕ} (h1 : Good w S D) (h2 : Good w D D') (h : ∀ v ∈ S, v ∈ D' → v ∈ D) : Good w S D' := by
  intro n n' m m' ℓ ℓ' a1 a2 b1 b2 hw
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (h _ (List.mem_of_getElem? a1) (List.mem_of_getElem? b1))
  obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.1 (h _ (List.mem_of_getElem? a2) (List.mem_of_getElem? b2))
  obtain ⟨τ, t1, t2, t3⟩ := h1 n n' k k' ℓ ℓ' a1 a2 hk hk' hw
  obtain ⟨σ, s1, s2, s3⟩ := h2 k k' m m' ℓ ℓ' hk hk' b1 b2 (by rw [t2]; rcases t1 with rfl | rfl <;> simpa [abs_sub_comm] using hw)
  refine ⟨σ * τ, by rcases t1 with rfl | rfl <;> rcases s1 with rfl | rfl <;> simp, by rw [s2, t2]; ring, fun e e1 e2 => ?_⟩
  obtain ⟨v, f, f1, f2, f3⟩ := t3 e e1 e2
  obtain ⟨v', g, g1, g2, g3⟩ := s3 f (by rcases t1 with rfl | rfl <;> omega) (by rcases t1 with rfl | rfl <;> omega)
  cases f2.symm.trans g1
  exact ⟨v, g, f1, g2, by rw [g3, f3]; ring⟩

/-- The form without direction: the labels are close in both lists. -/
def Two (w : ℕ) (S D : List ℕ) : Prop :=
  ∀ n n' m m' ℓ ℓ' : ℕ, S[n]? = some ℓ → S[n']? = some ℓ' → D[m]? = some ℓ → D[m']? = some ℓ' → |(n' : ℤ) - n| ≤ w → |(m' : ℤ) - m| ≤ w →
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (m' : ℤ) - m = τ * ((n' : ℤ) - n) ∧ ∀ e : ℕ, min n n' ≤ e → e ≤ max n n' → ∃ v f : ℕ, S[e]? = some v ∧ D[f]? = some v ∧ (f : ℤ) - m = τ * ((e : ℤ) - n)

theorem Good.two {w : ℕ} {S D : List ℕ} (h : Good w S D) : Two w S D := fun n n' m m' ℓ ℓ' h1 h2 h3 h4 h5 _ => h n n' m m' ℓ ℓ' h1 h2 h3 h4 h5

theorem Two.symm {w : ℕ} {S D : List ℕ} (h : Two w S D) : Two w D S := by
  intro n n' m m' ℓ ℓ' h1 h2 h3 h4 h5 h6
  obtain ⟨τ, t1, t2, t3⟩ := h m m' n n' ℓ ℓ' h3 h4 h1 h2 h6 h5
  refine ⟨τ, t1, by rw [t2]; rcases t1 with rfl | rfl <;> ring, fun e e1 e2 => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ, (f : ℤ) = m + τ * ((e : ℤ) - n) := ⟨(m + τ * ((e : ℤ) - n)).toNat, Int.toNat_of_nonneg (by rcases t1 with rfl | rfl <;> omega)⟩
  obtain ⟨v, g, g1, g2, g3⟩ := t3 f (by rcases t1 with rfl | rfl <;> omega) (by rcases t1 with rfl | rfl <;> omega)
  obtain rfl : g = e := by rcases t1 with rfl | rfl <;> omega
  exact ⟨v, f, g2, g1, by rw [hf]; ring⟩

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- **From the rim to a side at the start.** Two labels of one side which are close on the list of the rim but not on the side have the whole other side between them. -/
theorem rim_side {w : ℕ} {B : List ℕ} {z : PeelState (ST1.representative x.2.1.1.1)} (R : Rim x n B z) (hs : ∀ s, w < sideLen x n 0 s) (s : F14.Side) : Good w B (z.frame.sideList s) := by
  intro p p' h h' ℓ ℓ' a1 a2 b1 b2 hw
  have hl := sideLen_eq R.state s
  have l1 := (List.getElem?_eq_some_iff.1 b1).1
  have l2 := (List.getElem?_eq_some_iff.1 b2).1
  have k1 := hs .left
  have k2 := hs .right
  have per := R.per
  have hB := R.len
  have B1 := (List.getElem?_eq_some_iff.1 a1).1
  have B2 := (List.getElem?_eq_some_iff.1 a2).1
  obtain ⟨q, q1, q2⟩ := R.side s h ℓ b1
  obtain ⟨q', q1', q2'⟩ := R.side s h' ℓ' b2
  obtain rfl := place_one R.nodup a1 q1
  obtain rfl := place_one R.nodup a2 q1'
  rw [abs_le] at hw
  have key : ∀ e : ℕ, min p p' ≤ e → e ≤ max p p' → ∀ f : ℕ, f < (z.frame.sideList s).length → (∃ i : ℤ, (e : ℤ) = pos (targetAt x n) s f + i * rimLen x n) → ∃ v g : ℕ, B[e]? = some v ∧ (z.frame.sideList s)[g]? = some v ∧ g = f := by
    rintro e e1 e2 f hf ⟨i, hi⟩
    have hv := List.getElem?_eq_getElem hf
    obtain ⟨r, r1, r2⟩ := R.side s f _ hv
    have B3 := (List.getElem?_eq_some_iff.1 r1).1
    obtain ⟨i', hi'⟩ : ∃ i' : ℤ, (r : ℤ) = pos (targetAt x n) s f + i' * rimLen x n := by
      rcases r2 with r2 | r2 | r2
      exacts [⟨0, by rw [r2]; ring⟩, ⟨1, by rw [r2]; ring⟩, ⟨-1, by rw [r2]; ring⟩]
    have e3 : (r : ℤ) - e = (i' - i) * rimLen x n := by rw [hi, hi']; ring
    have e4 : i' - i = 0 := by
      have R0 : 0 < rimLen x n := by omega
      have k3 : (r : ℤ) - e < 1 * rimLen x n := by omega
      have k4 : (-1) * rimLen x n < (r : ℤ) - e := by omega
      rw [e3] at k3 k4
      have := lt_of_mul_lt_mul_right k3 R0.le
      have := lt_of_mul_lt_mul_right k4 R0.le
      omega
    rw [e4, zero_mul] at e3
    obtain rfl : r = e := by omega
    exact ⟨_, f, r1, hv, rfl⟩
  cases s with
  | left =>
    simp only [pos] at q2 q2'
    have e : (h' : ℤ) - h = -1 * ((p' : ℤ) - p) := by rcases q2 with q2 | q2 | q2 <;> rcases q2' with q2' | q2' | q2' <;> omega
    refine ⟨-1, .inr rfl, e, fun e e1 e2 => ?_⟩
    obtain ⟨f, hf⟩ : ∃ f : ℕ, (f : ℤ) = h - ((e : ℤ) - p) := ⟨(h - ((e : ℤ) - p)).toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨v, g, g1, g2, rfl⟩ := key e e1 e2 f (by omega) (by
      simp only [pos]
      rcases q2 with q2 | q2 | q2
      exacts [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨-1, by omega⟩])
    exact ⟨v, g, g1, g2, by rw [hf]; ring⟩
  | right =>
    simp only [pos] at q2 q2'
    have e : (h' : ℤ) - h = 1 * ((p' : ℤ) - p) := by rcases q2 with q2 | q2 | q2 <;> rcases q2' with q2' | q2' | q2' <;> omega
    refine ⟨1, .inl rfl, e, fun e e1 e2 => ?_⟩
    obtain ⟨f, hf⟩ : ∃ f : ℕ, (f : ℤ) = h + ((e : ℤ) - p) := ⟨(h + ((e : ℤ) - p)).toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨v, g, g1, g2, rfl⟩ := key e e1 e2 f (by omega) (by
      simp only [pos]
      rcases q2 with q2 | q2 | q2
      exacts [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨-1, by omega⟩])
    exact ⟨v, g, g1, g2, by rw [hf]; ring⟩

theorem side_bd {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) {s : F14.Side} {v : ℕ} (h : v ∈ z.frame.sideList s) : v ∈ z.disk.boundary := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  exact (mem_boundary hz).2 (.inr (.inr ⟨s, i, hi⟩))

section caller
variable (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length)
include hc h0

/-- **From a side to the same side at a later state.** -/
theorem side_step {w : ℕ} {S : List ℕ} {l l' : ℕ} (hl : l ≤ l') {z z'} (hz : mosaicState x n l = some z) (hz' : mosaicState x n l' = some z') (hS : OldBoundary S z.disk) {s : F14.Side}
    (G : Good w S (z.frame.sideList s)) : Good w S (z'.frame.sideList s) := by
  have old : ∀ {h v : ℕ}, v ∈ S → (z'.frame.sideList s)[h]? = some v → (z.frame.sideList s)[h]? = some v ∧ h < low x n l l' s := fun {h v} h1 h2 => by
    have h3 := side_old hc h0 hl hz hz' h2
    obtain ⟨d, hd, e⟩ := slot_of (side_bd (valid_state hc h0 hz') (List.mem_of_getElem? h2))
    have h4 := h3.1.1 (old_mem hS h1 ⟨d, (state_anti hc hl hz hz').2 hd, e⟩)
    exact ⟨h3.2 h4, h4⟩
  intro n n' m m' ℓ ℓ' a1 a2 b1 b2 hw
  obtain ⟨c1, d1⟩ := old (List.mem_of_getElem? a1) b1
  obtain ⟨c2, d2⟩ := old (List.mem_of_getElem? a2) b2
  obtain ⟨τ, t1, t2, t3⟩ := G n n' m m' ℓ ℓ' a1 a2 c1 c2 hw
  refine ⟨τ, t1, t2, fun e e1 e2 => ?_⟩
  obtain ⟨v, f, f1, f2, f3⟩ := t3 e e1 e2
  exact ⟨v, f, f1, side_new hc h0 hl hz hz' f2 (by rcases t1 with rfl | rfl <;> omega), f3⟩

/-- Direction of the rim of a child along a side of the mother. -/
def dir : F14.Side → ℤ
  | .left => -1
  | .right => 1

omit h0 in
/-- **From the sides to the rim of a child.** -/
theorem side_child {w : ℕ} {S : List ℕ} {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (hS : OldBoundary S z.disk) (G : ∀ s, Good w S (z.frame.sideList s)) :
    OldBoundary S e.child ∧ Good w S e.child.boundary := by
  obtain ⟨z', hz', hv, -, -, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨f, hf, hfe⟩ := (P659.event_sub hv).1
  refine ⟨oldBoundary_sub hS hf hfe, ?_⟩
  cases hs : e.step with
  | face s runs => exact .none fun v h1 h2 => P961.face_child_new hv hS hs v h2 h1
  | bridge s j =>
    intro n n' p p' ℓ ℓ' a1 a2 b1 b2 hw
    obtain ⟨h, h1, -, h2⟩ := child_rim hv hs b1 0
    obtain ⟨h', h1', -, h2'⟩ := child_rim hv hs b2 0
    obtain ⟨τ, t1, t2, t3⟩ := G s n n' h h' ℓ ℓ' a1 a2 h1 h1' hw
    have l1 := (List.getElem?_eq_some_iff.1 b1).1
    have l2 := (List.getElem?_eq_some_iff.1 b2).1
    refine ⟨dir s * τ, by cases s <;> rcases t1 with rfl | rfl <;> simp [dir], ?_, fun e' e1 e2 => ?_⟩
    · cases s <;> simp only [pos, dir] at h2 h2' ⊢ <;> rcases t1 with rfl | rfl <;> omega
    · obtain ⟨v, f, f1, f2, f3⟩ := t3 e' e1 e2
      obtain ⟨g, hg⟩ : ∃ g : ℕ, (g : ℤ) = p + dir s * τ * ((e' : ℤ) - n) :=
        ⟨_, Int.toNat_of_nonneg (by cases s <;> simp only [pos, dir] at h2 h2' ⊢ <;> rcases t1 with rfl | rfl <;> omega)⟩
      have lg : g < e.child.boundary.length := by cases s <;> simp only [pos, dir] at h2 h2' hg <;> rcases t1 with rfl | rfl <;> omega
      have b3 := List.getElem?_eq_getElem lg
      obtain ⟨h3, k1, -, k2⟩ := child_rim hv hs b3 0
      obtain rfl : h3 = f := by cases s <;> simp only [pos, dir] at h2 h2' hg k2 <;> rcases t1 with rfl | rfl <;> omega
      rw [k1] at f2
      exact ⟨v, g, f1, b3.trans f2, by rw [hg]; ring⟩

end caller
end CriticalFK.P2253
