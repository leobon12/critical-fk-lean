import CriticalFK.P2253Good

/-! P2255, part 2, lists. `Far w O S D`: for any two labels which S and D have in common, the distance in D is the distance in S up to a number c of O (and one direction for the whole pair of lists); either c = 0 and all labels of S between them are in D, or c is larger than w.
Unlike `P2253.Good` nothing is asked of the distance itself. Steps along one caller: from the rim to a side at the start c is 0 or the length of the rim, up to the sign (`rim_side`); the other steps keep c (`side_step`, `side_child`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2255
open I01 S08 S03 P799 P961 P965 P872 P1647
open P2253 (place_one side_bd)

/-- The labels of S between n and n' are in D, at the numbers m + τ (e - n). -/
def Fill (S D : List ℕ) (τ : ℤ) (n n' m : ℕ) : Prop :=
  ∀ e : ℕ, min n n' ≤ e → e ≤ max n n' → ∃ v f : ℕ, S[e]? = some v ∧ D[f]? = some v ∧ (f : ℤ) - m = τ * ((e : ℤ) - n)

def Far (w : ℕ) (O : Set ℤ) (S D : List ℕ) : Prop :=
  ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ n n' m m' ℓ ℓ' : ℕ, S[n]? = some ℓ → S[n']? = some ℓ' → D[m]? = some ℓ → D[m']? = some ℓ' →
    ∃ c ∈ O, (m' : ℤ) - m = τ * ((n' : ℤ) - n - c) ∧ (c = 0 ∧ Fill S D τ n n' m ∨ (w : ℤ) < |c|)

/-- Direction of the rim of a child along a side of the mother. -/
def dr : F14.Side → ℤ
  | .left => -1
  | .right => 1

/-- The offsets after a rim of length L. -/
def grow (O : Set ℤ) (L : ℤ) : Set ℤ := {c | ∃ c₁ ∈ O, c = c₁ ∨ c = c₁ + L ∨ c = c₁ - L}

variable {w : ℕ} {O O' : Set ℤ} {S D D' : List ℕ}

theorem sub_grow (O : Set ℤ) (L : ℤ) : O ⊆ grow O L := fun c h => ⟨c, h, .inl rfl⟩

theorem Far.mono (h : Far w O S D) (hO : O ⊆ O') : Far w O' S D := by
  obtain ⟨τ, t, h⟩ := h
  exact ⟨τ, t, fun n n' m m' ℓ ℓ' a1 a2 a3 a4 => (h n n' m m' ℓ ℓ' a1 a2 a3 a4).imp fun c hc => ⟨hO hc.1, hc.2⟩⟩

theorem Far.none (h : ∀ v ∈ S, v ∉ D) : Far w O S D :=
  ⟨1, .inl rfl, fun _ _ _ _ _ _ h1 _ h3 _ => (h _ (List.mem_of_getElem? h1) (List.mem_of_getElem? h3)).elim⟩

theorem Far.refl (h : S.Nodup) : Far w {0} S S := by
  refine ⟨1, .inl rfl, fun n n' m m' ℓ ℓ' h1 h2 h3 h4 => ?_⟩
  obtain rfl := place_one h h1 h3
  obtain rfl := place_one h h2 h4
  refine ⟨0, rfl, by ring, .inl ⟨rfl, fun e _ e2 => ?_⟩⟩
  have l1 := (List.getElem?_eq_some_iff.1 h1).1
  have l2 := (List.getElem?_eq_some_iff.1 h2).1
  have l3 : e < S.length := by omega
  exact ⟨_, e, List.getElem?_eq_getElem l3, List.getElem?_eq_getElem l3, by ring⟩

/-- **Composition with a rim of length L.** -/
theorem Far.trans {L : ℤ} (h1 : Far w O S D) (h2 : Far w (grow {0} L) D D') (h : ∀ v ∈ S, v ∈ D' → v ∈ D) (hL : ∀ c ∈ O, (w : ℤ) < |c + L| ∧ (w : ℤ) < |c - L|) : Far w (grow O L) S D' := by
  obtain ⟨τ, t1, H1⟩ := h1
  obtain ⟨σ, s1, H2⟩ := h2
  refine ⟨σ * τ, by rcases t1 with rfl | rfl <;> rcases s1 with rfl | rfl <;> simp, fun n n' m m' ℓ ℓ' a1 a2 b1 b2 => ?_⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (h _ (List.mem_of_getElem? a1) (List.mem_of_getElem? b1))
  obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.1 (h _ (List.mem_of_getElem? a2) (List.mem_of_getElem? b2))
  obtain ⟨c, c1, c2, c3⟩ := H1 n n' k k' ℓ ℓ' a1 a2 hk hk'
  obtain ⟨d, ⟨d0, rfl, d1⟩, d2, d3⟩ := H2 k k' m m' ℓ ℓ' hk hk' b1 b2
  obtain ⟨l1, l2⟩ := hL c c1
  by_cases hd : d = 0
  · subst hd
    refine ⟨c, sub_grow _ _ c1, by rw [d2, c2]; ring, c3.imp (fun ⟨h0, F⟩ => ⟨h0, fun e e1 e2 => ?_⟩) id⟩
    subst h0
    have F' : Fill D D' σ k k' m := (d3.resolve_right fun h => by simp at h; omega).2
    obtain ⟨v, f, f1, f2, f3⟩ := F e e1 e2
    obtain ⟨v', g, g1, g2, g3⟩ := F' f (by rcases t1 with rfl | rfl <;> omega) (by rcases t1 with rfl | rfl <;> omega)
    cases f2.symm.trans g1
    exact ⟨v, g, f1, g2, by rw [g3, f3]; ring⟩
  · rcases d1.resolve_left hd with rfl | rfl <;> rcases t1 with rfl | rfl
    · exact ⟨c + L, ⟨c, c1, .inr (.inl rfl)⟩, by rw [d2, c2]; ring, .inr l1⟩
    · exact ⟨c - L, ⟨c, c1, .inr (.inr rfl)⟩, by rw [d2, c2]; ring, .inr l2⟩
    · exact ⟨c - L, ⟨c, c1, .inr (.inr rfl)⟩, by rw [d2, c2]; ring, .inr l2⟩
    · exact ⟨c + L, ⟨c, c1, .inr (.inl rfl)⟩, by rw [d2, c2]; ring, .inr l1⟩

theorem Far.symm (h : Far w O S D) : Far w univ D S := by
  obtain ⟨τ, t1, H⟩ := h
  refine ⟨τ, t1, fun n n' m m' ℓ ℓ' h1 h2 h3 h4 => ?_⟩
  obtain ⟨c, -, t2, t3⟩ := H m m' n n' ℓ ℓ' h3 h4 h1 h2
  refine ⟨-(τ * c), mem_univ _, by rw [t2]; rcases t1 with rfl | rfl <;> ring, ?_⟩
  rcases t3 with ⟨h0, F⟩ | h
  · refine .inl ⟨by rw [h0]; ring, fun e e1 e2 => ?_⟩
    subst h0
    obtain ⟨f, hf⟩ : ∃ f : ℕ, (f : ℤ) = m + τ * ((e : ℤ) - n) := ⟨(m + τ * ((e : ℤ) - n)).toNat, Int.toNat_of_nonneg (by rcases t1 with rfl | rfl <;> omega)⟩
    obtain ⟨v, g, g1, g2, g3⟩ := F f (by rcases t1 with rfl | rfl <;> omega) (by rcases t1 with rfl | rfl <;> omega)
    obtain rfl : g = e := by rcases t1 with rfl | rfl <;> omega
    exact ⟨v, f, g2, g1, by rw [hf]; ring⟩
  · right; rcases t1 with rfl | rfl <;> simpa using h

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- **From the rim to a side at the start.** The rim is cut at one place, so the distance on the side is the distance on the rim, or it differs by the whole rim. -/
theorem rim_side {B : List ℕ} {z : PeelState (ST1.representative x.2.1.1.1)} (R : Rim x n B z) (hw : (w : ℤ) < rimLen x n) (s : F14.Side) : Far w (grow {0} (rimLen x n)) B (z.frame.sideList s) := by
  have hl := sideLen_eq R.state s
  have per := R.per
  have hB := R.len
  have key : ∀ e f : ℕ, e < B.length → f < (z.frame.sideList s).length → (∃ i : ℤ, (e : ℤ) = pos (targetAt x n) s f + i * rimLen x n) → ∃ v : ℕ, B[e]? = some v ∧ (z.frame.sideList s)[f]? = some v := by
    rintro e f he hf ⟨i, hi⟩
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
    exact ⟨_, r1, hv⟩
  have hlen : ((z.frame.sideList s).length : ℤ) + 2 ≤ rimLen x n := by cases s <;> omega
  have place : ∀ {h p ℓ : ℕ}, (z.frame.sideList s)[h]? = some ℓ → B[p]? = some ℓ → ∃ i : ℤ, (i = 0 ∨ i = 1 ∨ i = -1) ∧ (p : ℤ) = pos (targetAt x n) s h + i * rimLen x n := by
    intro h p ℓ h1 h2
    obtain ⟨q, q1, q2⟩ := R.side s h ℓ h1
    obtain rfl := place_one R.nodup h2 q1
    rcases q2 with r2 | r2 | r2
    exacts [⟨0, .inl rfl, by rw [r2]; ring⟩, ⟨1, .inr (.inl rfl), by rw [r2]; ring⟩, ⟨-1, .inr (.inr rfl), by rw [r2]; ring⟩]
  refine ⟨dr s, by cases s <;> simp [dr], fun p p' h h' ℓ ℓ' a1 a2 b1 b2 => ?_⟩
  have l1 := (List.getElem?_eq_some_iff.1 b1).1
  have l2 := (List.getElem?_eq_some_iff.1 b2).1
  have B1 := (List.getElem?_eq_some_iff.1 a1).1
  have B2 := (List.getElem?_eq_some_iff.1 a2).1
  obtain ⟨i, i1, i2⟩ := place b1 a1
  obtain ⟨i', i1', i2'⟩ := place b2 a2
  by_cases hi : i' = i
  · subst hi
    have e0 : (h' : ℤ) - h = dr s * ((p' : ℤ) - p - 0) := by rw [i2, i2']; cases s <;> simp only [pos, dr] <;> ring
    refine ⟨0, ⟨0, rfl, .inl rfl⟩, e0, .inl ⟨rfl, fun e e1 e2 => ?_⟩⟩
    obtain ⟨f, hf⟩ : ∃ f : ℕ, (f : ℤ) = h + dr s * ((e : ℤ) - p) := ⟨(h + dr s * ((e : ℤ) - p)).toNat, Int.toNat_of_nonneg (by cases s <;> simp only [dr] at e0 ⊢ <;> omega)⟩
    obtain ⟨v, g1, g2⟩ := key e f (by omega) (by cases s <;> simp only [dr] at e0 hf <;> omega) ⟨i', by
      cases s <;> simp only [pos, dr] at hf i2 ⊢
      · linear_combination i2 + hf
      · linear_combination i2 - hf⟩
    exact ⟨v, f, g1, g2, by rw [hf]; ring⟩
  · have e0 : (h' : ℤ) - h = dr s * ((p' : ℤ) - p - (i' - i) * rimLen x n) := by rw [i2, i2']; cases s <;> simp only [pos, dr] <;> ring
    refine ⟨(i' - i) * rimLen x n, ⟨0, rfl, ?_⟩, e0, .inr ?_⟩ <;>
      cases s <;> simp only [pos] at i2 i2' <;> rcases i1 with rfl | rfl | rfl <;> rcases i1' with rfl | rfl | rfl <;> simp at hi i2 i2' ⊢ <;> first | omega | (rw [lt_abs]; omega)

section caller
variable (hc : mosaicCaller x n = some c)
include hc

/-- **From a side to the same side at a later state.** -/
theorem side_step (h0 : 0 < (mosaicTrace x n).length) {l l' : ℕ} (hl : l ≤ l') {z z'} (hz : mosaicState x n l = some z) (hz' : mosaicState x n l' = some z') (hS : OldBoundary S z.disk) {s : F14.Side}
    (G : Far w O S (z.frame.sideList s)) : Far w O S (z'.frame.sideList s) := by
  have old : ∀ {h v : ℕ}, v ∈ S → (z'.frame.sideList s)[h]? = some v → (z.frame.sideList s)[h]? = some v ∧ h < low x n l l' s := fun {h v} h1 h2 => by
    have h3 := side_old hc h0 hl hz hz' h2
    obtain ⟨d, hd, e⟩ := slot_of (side_bd (valid_state hc h0 hz') (List.mem_of_getElem? h2))
    have h4 := h3.1.1 (old_mem hS h1 ⟨d, (state_anti hc hl hz hz').2 hd, e⟩)
    exact ⟨h3.2 h4, h4⟩
  obtain ⟨τ, t1, H⟩ := G
  refine ⟨τ, t1, fun n n' m m' ℓ ℓ' a1 a2 b1 b2 => ?_⟩
  obtain ⟨c1, d1⟩ := old (List.mem_of_getElem? a1) b1
  obtain ⟨c2, d2⟩ := old (List.mem_of_getElem? a2) b2
  obtain ⟨c, q1, q2, q3⟩ := H n n' m m' ℓ ℓ' a1 a2 c1 c2
  refine ⟨c, q1, q2, q3.imp (fun ⟨e0, F⟩ => ⟨e0, fun e e1 e2 => ?_⟩) id⟩
  subst e0
  obtain ⟨v, f, f1, f2, f3⟩ := F e e1 e2
  exact ⟨v, f, f1, side_new hc h0 hl hz hz' f2 (by rcases t1 with rfl | rfl <;> omega), f3⟩

/-- **From the sides to the rim of a child.** -/
theorem side_child {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (hS : OldBoundary S z.disk) (G : ∀ s, Far w O S (z.frame.sideList s)) :
    OldBoundary S e.child ∧ Far w O S e.child.boundary := by
  obtain ⟨z', hz', hv, -, -, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨f, hf, hfe⟩ := (P659.event_sub hv).1
  refine ⟨oldBoundary_sub hS hf hfe, ?_⟩
  cases hs : e.step with
  | face s runs => exact .none fun v h1 h2 => P961.face_child_new hv hS hs v h2 h1
  | bridge s j =>
    obtain ⟨τ, t1, H⟩ := G s
    refine ⟨dr s * τ, by cases s <;> rcases t1 with rfl | rfl <;> simp [dr], fun n n' p p' ℓ ℓ' a1 a2 b1 b2 => ?_⟩
    obtain ⟨h, h1, -, h2⟩ := child_rim hv hs b1 0
    obtain ⟨h', h1', -, h2'⟩ := child_rim hv hs b2 0
    obtain ⟨c, q1, q2, q3⟩ := H n n' h h' ℓ ℓ' a1 a2 h1 h1'
    have l1 := (List.getElem?_eq_some_iff.1 b1).1
    have l2 := (List.getElem?_eq_some_iff.1 b2).1
    refine ⟨c, q1, ?_, q3.imp (fun ⟨e0, F⟩ => ⟨e0, fun e' e1 e2 => ?_⟩) id⟩
    · cases s <;> simp only [pos, dr] at h2 h2' ⊢ <;> rcases t1 with rfl | rfl <;> omega
    · subst e0
      obtain ⟨v, f, f1, f2, f3⟩ := F e' e1 e2
      obtain ⟨g, hg⟩ : ∃ g : ℕ, (g : ℤ) = p + dr s * τ * ((e' : ℤ) - n) :=
        ⟨_, Int.toNat_of_nonneg (by cases s <;> simp only [pos, dr] at h2 h2' ⊢ <;> rcases t1 with rfl | rfl <;> omega)⟩
      have lg : g < e.child.boundary.length := by cases s <;> simp only [pos, dr] at h2 h2' hg <;> rcases t1 with rfl | rfl <;> omega
      have b3 := List.getElem?_eq_getElem lg
      obtain ⟨h3, k1, -, k2⟩ := child_rim hv hs b3 0
      obtain rfl : h3 = f := by cases s <;> simp only [pos, dr] at h2 h2' hg k2 <;> rcases t1 with rfl | rfl <;> omega
      rw [k1] at f2
      exact ⟨v, g, f1, b3.trans f2, by rw [hg]; ring⟩

end caller
end CriticalFK.P2255
