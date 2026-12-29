import CriticalFK.P1647Rim
import CriticalFK.P1514Finite

/-! P1647: which slots of a caller carry the labels of a list `S`, with their numbers in `S`: at a later state, at the start, at the rim of a child,
and for the labels created by a sweep. One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1647
open I01 S08 S03 P799 P961 P965 P872

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- The entry number `h` of the list `l` has the number `d` in `S`. -/
def Rel (l : List ℕ) (S : List (ℕ × ℕ)) (h d : ℤ) : Prop := ∃ p v e : ℕ, (p : ℤ) = h ∧ (e : ℤ) = d ∧ l[p]? = some v ∧ (v, e) ∈ S

/-- The label `v` has the number `d` in `S`. -/
def Has (S : List (ℕ × ℕ)) (v : ℕ) (d : ℤ) : Prop := ∃ e : ℕ, (e : ℤ) = d ∧ (v, e) ∈ S

theorem rel_nat {l : List ℕ} {S} {p : ℕ} {d : ℤ} : Rel l S p d ↔ ∃ v, l[p]? = some v ∧ Has S v d := by
  constructor
  · rintro ⟨p', v, e, h1, h2, h3, h4⟩
    obtain rfl : p' = p := by omega
    exact ⟨v, h3, e, h2, h4⟩
  · rintro ⟨v, h3, e, h2, h4⟩; exact ⟨p, v, e, rfl, h2, h3, h4⟩

theorem Rel.nat {l : List ℕ} {S} {h d : ℤ} (H : Rel l S h d) : ∃ p : ℕ, h = p ∧ p < l.length := by
  obtain ⟨p, v, e, h1, -, h3, -⟩ := H
  exact ⟨p, h1.symm, (List.getElem?_eq_some_iff.1 h3).1⟩

theorem rel_at {l : List ℕ} {S} {p v : ℕ} {d : ℤ} (hv : l[p]? = some v) : Rel l S p d ↔ Has S v d := by
  rw [rel_nat, hv]; simp

/-- Labels of `S`. -/
abbrev Lb (S : List (ℕ × ℕ)) : List ℕ := S.map Prod.fst

theorem Has.lb {S : List (ℕ × ℕ)} {v : ℕ} {d : ℤ} (h : Has S v d) : v ∈ Lb S := by
  obtain ⟨e, -, h⟩ := h
  exact List.mem_map.2 ⟨_, h, rfl⟩

theorem slot_of {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {v : ℕ} (h : v ∈ D.boundary) : ∃ d ∈ range D.dart, sideNumber d = v := by
  obtain ⟨i, -, d, -, hd⟩ := (P656.boundary_mem D).1 h
  exact ⟨_, ⟨d, rfl⟩, hd⟩

theorem old_mem {E : List ℕ} {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} (h : OldBoundary E D) {v : ℕ} (hv : v ∈ E)
    (hd : ∃ d ∈ range D.dart, sideNumber d = v) : v ∈ D.boundary := by
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hd
  obtain ⟨i, hi⟩ := h a hv
  exact P1312.mem_boundary.2 ⟨a, ⟨i, hi⟩, rfl⟩

section caller
variable (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length)
include hc h0

omit h0 in
theorem old_later {S : List (ℕ × ℕ)} {l l' : ℕ} (hl : l ≤ l') {z w} (hz : mosaicState x n l = some z) (hw : mosaicState x n l' = some w)
    (hS : OldBoundary (Lb S) z.disk) {v : ℕ} (hv : v ∈ w.disk.boundary) (hv' : v ∈ Lb S) : v ∈ z.disk.boundary := by
  obtain ⟨d, hd, h⟩ := slot_of hv
  exact old_mem hS hv' ⟨d, (state_anti hc hl hz hw).2 hd, h⟩

/-- **A side at a later state.** -/
theorem side_later {S : List (ℕ × ℕ)} {l l' : ℕ} (hl : l ≤ l') {z w} (hz : mosaicState x n l = some z) (hw : mosaicState x n l' = some w)
    (hS : OldBoundary (Lb S) z.disk) (s : F14.Side) (h d : ℤ) :
    Rel (w.frame.sideList s) S h d ↔ Rel (z.frame.sideList s) S h d ∧ h < low x n l l' s := by
  constructor
  · rintro ⟨p, v, e, rfl, rfl, h3, h4⟩
    have h5 := side_old hc h0 hl hz hw h3
    have h6 := h5.1.1 (old_later hc hl hz hw hS ((mem_boundary (valid_state hc h0 hw)).2 (.inr (.inr ⟨s, p, h3⟩)))
      (List.mem_map.2 ⟨_, h4, rfl⟩))
    exact ⟨⟨p, v, e, rfl, rfl, h5.2 h6, h4⟩, by exact_mod_cast h6⟩
  · rintro ⟨⟨p, v, e, rfl, rfl, h3, h4⟩, h5⟩
    exact ⟨p, v, e, rfl, rfl, side_new hc h0 hl hz hw h3 (by exact_mod_cast h5), h4⟩

/-- **The active slot at a later state.** -/
theorem active_later {S : List (ℕ × ℕ)} {l l' : ℕ} (hl : l < l') {z w} (hz : mosaicState x n l = some z) (hw : mosaicState x n l' = some w)
    (hS : OldBoundary (Lb S) z.disk) (d : ℤ) :
    Has S w.frame.active d ↔ ∃ s : F14.Side, (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active ∧
      Rel (z.frame.sideList s) S (sideLen x n l' s) d := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := top_old hc h0 hl hz hw (old_later hc hl.le hz hw hS ((mem_boundary (valid_state hc h0 hw)).2 (.inl rfl)) h.lb)
    exact ⟨s, hs, by rw [sideLen_eq hw, rel_at hs]; exact h⟩
  · rintro ⟨s, hs, h⟩
    rwa [sideLen_eq hw, rel_at hs] at h

omit h0 in
theorem target_later {l l' : ℕ} {z w} (hz : mosaicState x n l = some z) (hw : mosaicState x n l' = some w) :
    w.frame.target = z.frame.target := by
  have hy := P874.requestState_zero hc
  rw [target_state hc hy hw, target_state hc hy hz]

/-- **The labels created by a sweep** from the state `l` to the state `r`, on the side `s0` of the state `r`. -/
theorem sweep_side {l r : ℕ} (hl : l ≤ r) {z w} (hz : mosaicState x n l = some z) (hw : mosaicState x n r = some w) (s0 : F14.Side)
    {S : List (ℕ × ℕ)} (hS : S = (sideLabels w.frame s0).filter fun a => a.1 ∉ z.disk.boundary) :
    OldBoundary (Lb S) w.disk ∧
    (∀ (s : F14.Side) (h d : ℤ), Rel (w.frame.sideList s) S h d ↔
      s = s0 ∧ low x n l r s0 ≤ h ∧ h < sideLen x n r s0 ∧ d = sideLen x n r s0 + -1 * h) ∧
    (∀ d, Has S w.frame.active d ↔ d = 0 ∧ w.frame.active ∉ z.disk.boundary) ∧
    ∀ d, ¬ Has S w.frame.target d := by
  have vw := valid_state hc h0 hw
  have hm : ∀ v d, (v, d) ∈ S ↔ ((d = 0 ∧ v = w.frame.active) ∨ ∃ h, h + d = (w.frame.sideList s0).length ∧ (w.frame.sideList s0)[h]? = some v) ∧
      v ∉ z.disk.boundary := fun v d => by
    rw [hS, List.mem_filter, mem_sideLabels]; simp
  refine ⟨oldBoundary_of_subset vw.1 fun v hv => ?_, fun s h d => ?_, fun d => ?_, fun d => ?_⟩
  · obtain ⟨⟨v, d⟩, h1, rfl⟩ := List.mem_map.1 hv
    rcases ((hm _ _).1 h1).1 with ⟨-, h2⟩ | ⟨h, -, h2⟩
    · exact (mem_boundary vw).2 (.inl h2)
    · exact (mem_boundary vw).2 (.inr (.inr ⟨s0, h, h2⟩))
  · rw [sideLen_eq hw]
    constructor
    · rintro ⟨p, v, e, rfl, rfl, h3, h4⟩
      obtain ⟨h5, h6⟩ := (hm _ _).1 h4
      rcases h5 with ⟨-, h5⟩ | ⟨h, h5, h7⟩
      · exact (active_side vw.2.1 h3 h5).elim
      · obtain ⟨rfl, rfl⟩ := side_unique vw.2.1 h3 h7
        have h8 := (List.getElem?_eq_some_iff.1 h3).1
        have h9 := not_lt.1 fun h => h6 ((side_old hc h0 hl hz hw h3).1.2 h)
        exact ⟨rfl, by exact_mod_cast h9, by exact_mod_cast h8, by omega⟩
    · rintro ⟨rfl, h1, h2, h3⟩
      obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans h1)
      have h4 : p < (w.frame.sideList s).length := by exact_mod_cast h2
      have h5 := List.getElem?_eq_getElem h4
      refine ⟨p, _, (w.frame.sideList s).length - p, rfl, by omega, h5, (hm _ _).2 ⟨.inr ⟨p, by omega, h5⟩, fun h => ?_⟩⟩
      have := (side_old hc h0 hl hz hw h5).1.1 h
      omega
  · constructor
    · rintro ⟨e, rfl, h⟩
      obtain ⟨h5, h6⟩ := (hm _ _).1 h
      refine ⟨?_, h6⟩
      rcases h5 with ⟨rfl, -⟩ | ⟨h, -, h7⟩
      · rfl
      · exact (active_side vw.2.1 h7 rfl).elim
    · rintro ⟨rfl, h⟩; exact ⟨0, rfl, (hm _ _).2 ⟨.inl ⟨rfl, rfl⟩, h⟩⟩
  · rintro ⟨e, rfl, h⟩
    rcases ((hm _ _).1 h).1 with ⟨-, h7⟩ | ⟨h, -, h7⟩
    · exact target_active vw.2.1 h7
    · exact target_side vw.2.1 h7 rfl
end caller

/-- **The sides at the start** in places of the rim. -/
theorem Rim.start_side {B : List ℕ} {z} (R : Rim x n B z) {S : List (ℕ × ℕ)} (s : F14.Side) (h d : ℤ) :
    Rel (z.frame.sideList s) S h d ↔ ((Rel B S (pos (targetAt x n) s h) d ∨ Rel B S (pos (targetAt x n) s h + rimLen x n) d ∨
      Rel B S (pos (targetAt x n) s h - rimLen x n) d) ∧ 0 ≤ h) ∧ h < sideLen x n 0 s := by
  rw [sideLen_eq R.state]
  constructor
  · rintro ⟨p, v, e, rfl, rfl, h3, h4⟩
    have h5 := (List.getElem?_eq_some_iff.1 h3).1
    refine ⟨⟨?_, by omega⟩, by exact_mod_cast h5⟩
    obtain ⟨q, h6, h7⟩ := R.side s p v h3
    have : Rel B S q e := ⟨q, v, e, rfl, rfl, h6, h4⟩
    rcases h7 with h7 | h7 | h7 <;> rw [h7] at this
    · exact .inl this
    · exact .inr (.inl this)
    · exact .inr (.inr this)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h2
    have h4 : p < (z.frame.sideList s).length := by exact_mod_cast h3
    have h5 := List.getElem?_eq_getElem h4
    obtain ⟨q, h6, h7⟩ := R.side s p _ h5
    have h8 := (List.getElem?_eq_some_iff.1 h6).1
    have hN := R.len
    have key : ∀ y : ℤ, (y = pos (targetAt x n) s p ∨ y = pos (targetAt x n) s p + rimLen x n ∨ y = pos (targetAt x n) s p - rimLen x n) →
        Rel B S y d → Rel (z.frame.sideList s) S p d := by
      intro y hy hr
      obtain ⟨p', v, e, h9, h10, h11, h12⟩ := hr
      have h13 := (List.getElem?_eq_some_iff.1 h11).1
      have : p' = q := by omega
      subst this
      exact ⟨p, v, e, rfl, h10, by rw [h5, ← h6, h11], h12⟩
    rcases h1 with h1 | h1 | h1
    · exact key _ (.inl rfl) h1
    · exact key _ (.inr (.inl rfl)) h1
    · exact key _ (.inr (.inr rfl)) h1

theorem Rim.start_active {B : List ℕ} {z} (R : Rim x n B z) {S : List (ℕ × ℕ)} (d : ℤ) : Has S z.frame.active d ↔ Rel B S (sourceAt x n) d := by
  obtain ⟨h1, -, h2⟩ := R.source
  rw [← Int.toNat_of_nonneg h1, rel_at h2]

theorem Rim.start_target {B : List ℕ} {z} (R : Rim x n B z) {S : List (ℕ × ℕ)} (d : ℤ) : Has S z.frame.target d ↔ Rel B S (targetAt x n) d := by
  obtain ⟨h1, -, h2⟩ := R.target
  rw [← Int.toNat_of_nonneg h1, rel_at h2]

/-- Height at which the place `p` of a bridge child stands: `start + dir * p`, if the side has the length `H` and the child has the rim `j`. -/
def start (H j : ℤ) : F14.Side → ℤ
  | .left => H - 1
  | .right => H - j

def dir : F14.Side → ℤ
  | .left => -1
  | .right => 1

/-- **The rim of a bridge child** in heights of the side which is cut. -/
theorem child_rel {k : ℕ} {y : FiniteSample k} {z e} (he : IsPeelEvent y z e) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j)
    (S : List (ℕ × ℕ)) (p d : ℤ) : Rel e.child.boundary S p d ↔
      (Rel (z.frame.sideList s) S (start (z.frame.sideList s).length j s + dir s * p) d ∧ 0 ≤ p) ∧ p < j := by
  have hj : j + 2 ≤ (z.frame.sideList s).length := by
    have h := he.2.2.2.1
    rw [hs] at h
    simp only [lengthStep] at h
    split_ifs at h with h1
    rwa [lengths_get] at h1
  have key : ∀ q : ℕ, q < j → e.child.boundary[q]? = (z.frame.sideList s)[(start (z.frame.sideList s).length j s + dir s * q).toNat]? := by
    intro q hq
    rw [bridgeBoundaries_of k y z e he s j hs]
    cases s with
    | left =>
      simp only [bridgeList]
      rw [List.getElem?_reverse (by simp only [List.length_drop]; omega), List.getElem?_drop, List.length_drop]
      congr 1; simp only [start, dir]; omega
    | right => simp only [bridgeList]; rw [List.getElem?_drop]; congr 1; simp only [start, dir]; omega
  have hlen : e.child.boundary.length = j := by
    rw [bridgeBoundaries_of k y z e he s j hs]
    cases s <;> simp only [bridgeList, List.length_reverse, List.length_drop] <;> omega
  constructor
  · intro H
    obtain ⟨q, rfl, hq⟩ := H.nat
    rw [hlen] at hq
    obtain ⟨v, h1, h2⟩ := rel_nat.1 H
    rw [key q hq] at h1
    refine ⟨⟨?_, by omega⟩, by exact_mod_cast hq⟩
    have := (rel_at (S := S) (d := d) h1).2 h2
    rwa [Int.toNat_of_nonneg (by cases s <;> simp only [start, dir] <;> omega)] at this
  · rintro ⟨⟨H, h1⟩, h2⟩
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    have hq : q < j := by exact_mod_cast h2
    obtain ⟨p, h3, h4⟩ := H.nat
    rw [h3] at H
    obtain ⟨v, h5, h6⟩ := rel_nat.1 H
    refine rel_nat.2 ⟨v, ?_, h6⟩
    rw [key q hq, ← h5]
    congr 1
    omega

end CriticalFK.P1647
