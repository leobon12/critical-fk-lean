import CriticalFK.P1988Elig

/-! P2014. Which slots of a caller belong to its list, counted from the target: on each side all slots but the `w` last ones of the first
side. The number `w` of the child of a bridge comes from the number of the parent and from lengths of the sides of the parent, and the first
lengths cancel. So whether the disk cut off by a bridge inherits a list is a comparison of a bridge size with side lengths, without marks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2014
open I01 S03 S08 P965 P873 P1893 P1920 P1649 P1988
open P1302 (callers childStep readsTarget)
open P1514 (birthStep)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n : S12.Address} {s : ℕ}

/-- The slot at the height g of the first side σ belongs to the list iff it is not one of the last w σ slots. -/
def Rest (x : PalmSample) (n : S12.Address) (w : F14.Side → ℤ) : Prop :=
  ∀ σ g v, On x n 0 σ g v → (Elig x n v ↔ (g : ℤ) + w σ < sideLen x n 0 σ)

theorem rest_fresh (D : Draft c P m x) (hn : n ∈ callers c) (hf : poolBirth x n = n) (H : Alive x n) : Rest x n fun _ => 0 := by
  intro σ g v h
  have h1 := h.len
  obtain ⟨z, hz, hv⟩ := h.bd H
  obtain ⟨⟨d, hd⟩, -⟩ := H
  have h2 : ∃ p, Rim x n p v := by
    rw [P874.requestState_zero hd] at hz
    cases hz
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hv
    exact ⟨p, d, hd, hp⟩
  obtain ⟨p, hp⟩ := h2
  simp only [add_zero, Nat.cast_lt, h1, iff_true]
  exact elig_fresh D hn hf p v hp

/-- Number of slots on the part which a bridge of the side σ at the step l cuts off, which do not belong to the list. -/
def lost (x : PalmSample) (n : S12.Address) (l : ℕ) (σ : F14.Side) (w : F14.Side → ℤ) : ℤ :=
  max ((sideLen x n l σ : ℤ) - low x n 0 l σ) ((sideLen x n l σ : ℤ) - sideLen x n 0 σ + w σ)

theorem lost_nonneg (l : ℕ) (σ : F14.Side) (w : F14.Side → ℤ) : 0 ≤ lost x n l σ w :=
  le_max_of_le_left (sub_nonneg.2 (by exact_mod_cast low_le (Nat.zero_le _) le_rfl σ))

/-- The place p of the child belongs to the list of the parent. -/
theorem place_elig (H : Alive x n) {w} (hw : Rest x n w) (hc : ∃ d, mosaicCaller x (child n s) = some d) {e} {σ : F14.Side} {k : ℕ}
    (he : (mosaicTrace x n)[birthStep x n s]? = some e) (hst : e.step = .bridge σ k) {p v : ℕ} (hr : Rim x (child n s) p v) :
    p < k ∧ (Elig x n v ↔ if σ = .left then lost x n (birthStep x n s) σ w ≤ p else (p : ℤ) + lost x n (birthStep x n s) σ w < k) := by
  obtain ⟨e', h1', -, -, h4⟩ := child_rel H hc
  cases he.symm.trans h1'
  obtain ⟨h5, -, h6, h7⟩ := h4 σ k hst
  obtain ⟨hp, hon⟩ := (h7 p v).1 hr
  refine ⟨hp, ?_⟩
  have h0 : ∃ z, mosaicState x n 0 = some z := state_some H (Nat.zero_le _)
  obtain ⟨g1, g2⟩ := hon.old H (Nat.zero_le _) h0
  have hEb : Elig x n v → Bd x n 0 v := fun hE => by
    obtain ⟨q, c0, hc0, hq⟩ := hE.rim
    exact ⟨_, P874.requestState_zero hc0, List.mem_of_getElem? hq⟩
  have key : Elig x n v ↔ (if σ = .left then sideLen x n (birthStep x n s) σ - 1 - p else sideLen x n (birthStep x n s) σ - k + p) <
      low x n 0 (birthStep x n s) σ ∧ (((if σ = .left then sideLen x n (birthStep x n s) σ - 1 - p else sideLen x n (birthStep x n s) σ - k + p : ℕ)) : ℤ) +
        w σ < sideLen x n 0 σ :=
    ⟨fun hE => ⟨g1.1 (hEb hE), (hw _ _ _ (g2 (g1.1 (hEb hE)))).1 hE⟩, fun ⟨a, b⟩ => (hw _ _ _ (g2 a)).2 b⟩
  rw [key]
  unfold lost
  cases σ with
  | left => simp only [ite_true] at *; omega
  | right => simp only [reduceCtorEq, ite_false] at *; omega

/-- **The disk which a bridge cuts off inherits the list iff not all of its slots are lost.** -/
theorem inherits_iff (D : Draft c P m x) (hs : child n s ∈ callers c) (H : Alive x n) {w} (hw : Rest x n w) {e} {σ : F14.Side} {k : ℕ}
    (he : (mosaicTrace x n)[birthStep x n s]? = some e) (hst : e.step = .bridge σ k) :
    poolBirth x (child n s) ≠ child n s ↔ lost x n (birthStep x n s) σ w < k := by
  obtain ⟨d, hd⟩ := caller_ex D hs
  obtain ⟨d0, hd0⟩ := H.1
  have hrim : ∀ {p v}, Rim x (child n s) p v ↔ d.disk.boundary[p]? = some v := fun {p v} =>
    ⟨fun ⟨c', hc', h⟩ => by cases hd.symm.trans hc'; exact h, fun h => ⟨d, hd, h⟩⟩
  obtain ⟨e', h1', -, -, h4⟩ := child_rel H ⟨d, hd⟩
  cases he.symm.trans h1'
  obtain ⟨-, -, h6, -⟩ := h4 σ k hst
  -- the child is the detached disk
  have hdet : d = detachedCaller x.2.1 d0 e := by
    obtain ⟨i, r, K⟩ := P1981.kid_ex D hs
    obtain ⟨z, e', ⟨⟨h1, h2⟩, d1, h3, h4⟩, h5⟩ := K.born
    rw [show requestStep x P (mosaicRequests c.key.requests) m n (.beforeJump i) = birthStep x n s from K.step] at h2
    cases he.symm.trans h2
    cases hd0.symm.trans h3
    exact Option.some.inj (hd.symm.trans h4)
  have hdisk : d.disk = e.child := by rw [hdet, P505.detachedCaller_disk]
  have hin : poolBirth x (child n s) ≠ child n s ↔ ∃ v ∈ d.disk.boundary, Elig x n v := by
    rw [ne_eq, ← fresh_birth D hs, freshAt_eq hd, hdet]
    have e1 : (∃ v ∈ (detachedCaller x.2.1 d0 e).disk.boundary, Elig x n v) ↔ d0.eligible.filter (· ∈ e.child.boundary) ≠ [] := by
      rw [← hdet, hdisk, ← List.length_pos_iff, List.length_pos_iff_exists_mem]
      refine exists_congr fun v => ?_
      rw [List.mem_filter, decide_eq_true_iff, and_comm]
      exact and_congr_left fun _ => ⟨fun ⟨d', h, h'⟩ => by cases hd0.symm.trans h; exact h', fun h => ⟨d0, hd0, h⟩⟩
    rw [e1]
    unfold detachedCaller
    rw [hst]
    dsimp only
    split_ifs with h
    · simp [h, freshCaller]
    · simp [h]
  rw [hin]
  have h9 := h6 d hd
  have h0 := lost_nonneg (x := x) (n := n) (birthStep x n s) σ w
  constructor
  · rintro ⟨v, hv, hE⟩
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hv
    obtain ⟨h7, h8⟩ := place_elig H hw ⟨d, hd⟩ he hst (hrim.2 hp)
    have := h8.1 hE
    split_ifs at this <;> omega
  · intro hl
    have hk : 0 < k := by omega
    obtain ⟨p, hp, hpp⟩ : ∃ p < k, if σ = .left then lost x n (birthStep x n s) σ w ≤ p else (p : ℤ) + lost x n (birthStep x n s) σ w < k := by
      cases σ with
      | left => exact ⟨k - 1, by omega, by simp only [ite_true]; omega⟩
      | right => exact ⟨0, hk, by simp only [reduceCtorEq, ite_false]; omega⟩
    have hp' : p < d.disk.boundary.length := by omega
    have hr := List.getElem?_eq_getElem hp'
    obtain ⟨-, h8⟩ := place_elig H hw ⟨d, hd⟩ he hst (hrim.2 hr)
    exact ⟨_, List.getElem_mem hp', h8.2 hpp⟩

/-- The numbers of a child which inherits. -/
def next (σ : F14.Side) (u : ℤ) : F14.Side → ℤ := fun τ => if τ = σ then (if σ = .left then u - 1 else u) else 0

/-- **From the parent to the child.** -/
theorem rest_child (D : Draft c P m x) (hs : child n s ∈ callers c) (hf : poolBirth x (child n s) ≠ child n s) (H : Alive x n) {w} (hw : Rest x n w)
    (H' : Alive x (child n s)) {v₀} (ht : IsT x (child n s) 0 v₀) (hE : Elig x (child n s) v₀) {e} {σ : F14.Side} {k : ℕ}
    (he : (mosaicTrace x n)[birthStep x n s]? = some e) (hst : e.step = .bridge σ k) : Rest x (child n s) (next σ (lost x n (birthStep x n s) σ w)) := by
  obtain ⟨hsrc, e', σ', k', h1, h2, h3⟩ := elig_child D hs hf
  cases he.symm.trans h1
  cases hst.symm.trans h2
  obtain ⟨d, hd⟩ := H'.1
  obtain ⟨e', h1', -, -, h4⟩ := child_rel H ⟨d, hd⟩
  cases he.symm.trans h1'
  obtain ⟨-, -, h6, -⟩ := h4 σ k hst
  obtain ⟨R, T, S, F⟩ := start_of H' caller_valid
  have hS : S = 0 := by have := F.src_eq; rw [hsrc] at this; exact_mod_cast this.symm
  have hR : R = k := by
    have := F.rim_eq
    simp only [rimLen, hd, Option.map_some, Option.getD_some, h6 d hd] at this
    exact_mod_cast this.symm
  subst hS hR
  have hcyc : sideLen x (child n s) 0 .left + 1 = T := by have := F.cyc; have := F.len; have := F.hT; omega
  have hlen := F.len
  have hTR := F.hT
  have all : ∀ {p v}, Rim x (child n s) p v → (Elig x (child n s) v ↔ if σ = .left then lost x n (birthStep x n s) σ w ≤ p else (p : ℤ) + lost x n (birthStep x n s) σ w < R) :=
    fun {p v} hp => by rw [h3 v, (place_elig H hw ⟨d, hd⟩ he hst hp).2]; exact and_iff_left ⟨p, hp⟩
  have hT := (all ((F.tgt _).1 ht)).1 hE
  have h0 := lost_nonneg (x := x) (n := n) (birthStep x n s) σ w
  generalize lost x n (birthStep x n s) σ w = u at *
  intro τ g v hon
  have hp : Rim x (child n s) (if τ = .left then T - 1 - g else T + 1 + g) v := by
    have hg := hon.len
    cases τ with
    | left =>
      have := ((F.left g v).1 hon).2
      rwa [show T + R - 1 - g = (T - 1 - g) + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this
    | right =>
      have := ((F.right g v).1 hon).2
      rwa [Nat.mod_eq_of_lt (by omega)] at this
  have hg := hon.len
  rw [all hp]
  unfold next
  cases σ <;> cases τ <;> simp only [ite_true, reduceCtorEq, ite_false] at * <;> omega

end CriticalFK.P2014
