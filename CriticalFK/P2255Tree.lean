import CriticalFK.P2255Far
import CriticalFK.P2253Tree

/-! P2255, part 3, the tree at one finite map. `Line`: a line of children, with the set O of the offsets which may have been added on the way: at each caller 0 or plus or minus the length of its rim. If no offset can vanish by accident at any caller of the line (`Wide`), then two places of two callers are `Far` (`two_places`).
The order in time of the two places plays no role, as in `P2253Tree`. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2255
open I01 S08 S03 P799 P961 P965 P872 P1647
open P873 (child)
open P865 (Under)
open P2253 (Place Born names side_bd side_nodup)

variable {x : PalmSample} {w : ℕ} {S : List ℕ} {O : Set ℤ} {a b g l : S12.Address}

/-- The length of the rim. -/
def rl (x : PalmSample) (g : S12.Address) : ℤ := ((finiteCaller x g).map fun c => (c.disk.boundary.length : ℤ)).getD 0

/-- The caller works. -/
def Busy (x : PalmSample) (g : S12.Address) : Prop := ∃ n c, mosaicCaller x n = some c ∧ finiteCaller x g = some c ∧ 0 < (mosaicTrace x n).length

/-- No offset of O is cancelled by the rim of g. -/
def Wide (w : ℕ) (O : Set ℤ) (L : ℤ) : Prop := (w : ℤ) < L ∧ ∀ c ∈ O, (w : ℤ) < |c + L| ∧ (w : ℤ) < |c - L|

/-- The labels S are old in the disk of g, and far on its rim. -/
def Carry (x : PalmSample) (w : ℕ) (O : Set ℤ) (S : List ℕ) (g : S12.Address) : Prop := ∃ c, finiteCaller x g = some c ∧ OldBoundary S c.disk ∧ Far w O S c.disk.boundary

theorem rim_eq {n : S12.Address} {c} (h1 : mosaicCaller x n = some c) (h2 : finiteCaller x g = some c) : rimLen x n = rl x g := by simp [rimLen, rl, h1, h2]

/-- From the rim to all sides. -/
theorem Carry.side (H : Carry x w O S g) (N : Busy x g) (W : Wide w O (rl x g)) {i : ℕ} {z} (hz : requestState x g i = some z) :
    OldBoundary S z.disk ∧ ∀ s, Far w (grow O (rl x g)) S (z.frame.sideList s) := by
  obtain ⟨n, c, h1, h2, h0⟩ := N
  obtain ⟨c', h2', hS, G⟩ := H
  cases h2.symm.trans h2'
  rw [← P873.state_same (names h1 h2)] at hz
  obtain ⟨z0, R, hd⟩ := rim_of h1 h0
  have hS0 : OldBoundary S z0.disk := hd ▸ hS
  rw [← rim_eq h1 h2] at W ⊢
  refine ⟨old_state h1 (Nat.zero_le _) R.state hz hS0, fun s => side_step h1 h0 (Nat.zero_le _) R.state hz hS0 (G.trans (rim_side R W.1 s) (fun v _ hv => ?_) W.2)⟩
  have := side_bd (valid_state h1 h0 R.state) hv
  rwa [R.bd] at this

/-- **To a child.** -/
theorem Carry.kid (H : Carry x w O S g) (N : Busy x g) (W : Wide w O (rl x g)) {i : ℕ} (B : Born x g i) : Carry x w (grow O (rl x g)) S (child g i) := by
  obtain ⟨c, e, I, b1, b2, b3⟩ := B
  obtain ⟨n, c', h1, h2, -⟩ := id N
  cases h2.symm.trans b1
  have hf := names h1 h2
  rw [← P873.trace_same hf] at b2
  obtain ⟨z, hz, -⟩ := step_data h1 b2
  obtain ⟨k1, k2⟩ := H.side N W (P873.state_same hf I ▸ hz)
  obtain ⟨k3, k4⟩ := side_child h1 hz b2 k1 k2
  exact ⟨_, b3, by rw [P505.detachedCaller_disk]; exact k3, by rw [P505.detachedCaller_disk]; exact k4⟩

/-- A line of children from b, with the offsets O₀, to l, with the offsets O. -/
inductive Line (x : PalmSample) (w : ℕ) (O₀ : Set ℤ) (b : S12.Address) : Set ℤ → S12.Address → Prop
  | refl : Line x w O₀ b O₀ b
  | tail {O : Set ℤ} {g : S12.Address} {i : ℕ} : Line x w O₀ b O g → Busy x g → Wide w O (rl x g) → Born x g i → Line x w O₀ b (grow O (rl x g)) (child g i)

theorem Carry.line {O₀ : Set ℤ} (H : Carry x w O₀ S b) (W : Line x w O₀ b O l) : Carry x w O S l := by
  induction W with
  | refl => exact H
  | tail _ N W B ih => exact ih.kid N W B

theorem Carry.rim {c} (h : finiteCaller x g = some c) (hN : Busy x g) : Carry x w {0} c.disk.boundary g := by
  obtain ⟨n, c', h1, h2, -⟩ := hN
  cases h2.symm.trans h
  have hv := mosaic_valid h1
  exact ⟨c, h, oldBoundary_of_subset hv.1 fun _ h => h, .refl (P656.boundary_nodup _ hv.1)⟩

/-- From a side to all later sides. -/
theorem side_later (N : Busy x g) {i i' : ℕ} (hi : i ≤ i') {z z'} (hz : requestState x g i = some z) (hz' : requestState x g i' = some z') (s : F14.Side) :
    OldBoundary (z.frame.sideList s) z'.disk ∧ ∀ s', Far w {0} (z.frame.sideList s) (z'.frame.sideList s') := by
  obtain ⟨n, c, h1, h2, h0⟩ := N
  rw [← P873.state_same (names h1 h2)] at hz hz'
  have vz := valid_state h1 h0 hz
  have hS : OldBoundary (z.frame.sideList s) z.disk := oldBoundary_of_subset vz.1 fun _ h => side_bd vz h
  refine ⟨old_state h1 hi hz hz' hS, fun s' => side_step h1 h0 hi hz hz' hS ?_⟩
  by_cases h : s = s'
  · subst h; exact .refl (side_nodup vz.2.1 s)
  · refine .none fun v k1 k2 => h ?_
    obtain ⟨_, k1⟩ := List.mem_iff_getElem?.1 k1
    obtain ⟨_, k2⟩ := List.mem_iff_getElem?.1 k2
    exact (side_unique vz.2.1 k1 k2).1

/-- From a side to every child: a child which is born earlier has no dart in common with the disk. -/
theorem Carry.start (N : Busy x g) {i : ℕ} {z} (hz : requestState x g i = some z) (s : F14.Side) {k : ℕ} (B : Born x g k) : Carry x w {0} (z.frame.sideList s) (child g k) := by
  obtain ⟨c, e, I, b1, b2, b3⟩ := B
  obtain ⟨n, c', h1, h2, h0⟩ := id N
  cases h2.symm.trans b1
  have hf := names h1 h2
  rw [← P873.trace_same hf] at b2
  obtain ⟨y, hy, -, -, hsp, hn⟩ := step_data h1 b2
  refine ⟨_, b3, ?_⟩
  rw [P505.detachedCaller_disk]
  rcases le_or_gt i I with hi | hi
  · obtain ⟨k1, k2⟩ := side_later N hi hz (P873.state_same hf I ▸ hy) s
    exact side_child h1 hy b2 k1 k2
  · have hz' := hz
    rw [← P873.state_same hf] at hz'
    have key : ∀ v ∈ z.frame.sideList s, ∀ d, sideNumber (e.child.dart d) = v → False := fun v hv d hd => by
      obtain ⟨d', q1, q2⟩ := slot_of (side_bd (valid_state h1 h0 hz') hv)
      obtain rfl := P656.sideNumber_injective (q2.trans hd.symm)
      exact Set.disjoint_left.1 hsp.disj ⟨d, rfl⟩ ((state_anti h1 hi hn hz').2 q1)
    refine ⟨fun d hd => (key _ hd d rfl).elim, .none fun v h3 h4 => ?_⟩
    obtain ⟨_, ⟨d, rfl⟩, hd⟩ := slot_of h4
    exact key v h3 d hd

theorem Carry.place (H : Carry x w O S g) (N : Busy x g) (W : Wide w O (rl x g)) {Y : List ℕ} (P : Place x g Y) : Far w univ S Y := by
  rcases P with ⟨c, h1, rfl⟩ | ⟨i, z, s, h1, rfl⟩
  · obtain ⟨c', h2, -, G⟩ := H
    cases h1.symm.trans h2; exact G.mono (subset_univ _)
  · exact ((H.side N W h1).2 s).mono (subset_univ _)

/-- One caller. -/
theorem two_same (N : Busy x g) (W : Wide w {0} (rl x g)) {X Y : List ℕ} (P : Place x g X) (P' : Place x g Y) : Far w univ X Y := by
  rcases P with ⟨c, h1, rfl⟩ | ⟨i, z, s, h1, rfl⟩
  · exact (Carry.rim h1 N).place N W P'
  rcases P' with ⟨c, h2, rfl⟩ | ⟨i', z', s', h2, rfl⟩
  · exact ((Carry.rim h2 N).place N W (.inr ⟨i, z, s, h1, rfl⟩)).symm
  rcases le_total i i' with h | h
  · exact ((side_later N h h1 h2 s).2 s').mono (subset_univ _)
  · exact ((side_later N h h2 h1 s').2 s).symm

/-- One caller below the other. -/
theorem two_below (N : Busy x a) (W : Wide w {0} (rl x a)) {i : ℕ} (B : Born x a i) (L : Line x w (grow {0} (rl x a)) (child a i) O l) (N' : Busy x l) (W' : Wide w O (rl x l)) {X Y : List ℕ} (P : Place x a X) (P' : Place x l Y) :
    Far w univ X Y := by
  refine Carry.place (Carry.line ?_ L) N' W' P'
  rcases P with ⟨c, h1, rfl⟩ | ⟨i', z, s, h1, rfl⟩
  · exact (Carry.rim h1 N).kid N W B
  · obtain ⟨c, k1, k2, k3⟩ := Carry.start (w := w) N h1 s B
    exact ⟨c, k1, k2, k3.mono (sub_grow _ _)⟩

theorem place_dart (N : Busy x g) {X : List ℕ} (P : Place x g X) : ∃ c, finiteCaller x g = some c ∧ ∀ v ∈ X, ∃ d ∈ range c.disk.dart, sideNumber d = v := by
  obtain ⟨n, c, h1, h2, h0⟩ := N
  refine ⟨c, h2, fun v hv => ?_⟩
  rcases P with ⟨c', h3, rfl⟩ | ⟨i, z, s, h3, rfl⟩
  · cases h2.symm.trans h3; exact slot_of hv
  · rw [← P873.state_same (names h1 h2)] at h3
    obtain ⟨d, hd, e⟩ := slot_of (side_bd (valid_state h1 h0 h3) hv)
    exact ⟨d, (state_anti h1 (Nat.zero_le _) (P874.requestState_zero h1) h3).2 hd, e⟩

/-- Incomparable callers. -/
theorem two_apart (N : Busy x a) (N' : Busy x l) (h1 : a ≠ l) (h2 : ¬ P594.Above a l) (h3 : ¬ P594.Above l a) {X Y : List ℕ} (P : Place x a X) (P' : Place x l Y) : Far w univ X Y := by
  obtain ⟨c, hc, k1⟩ := place_dart N P
  obtain ⟨c', hc', k2⟩ := place_dart N' P'
  have D : Disjoint (range c.disk.dart) (range c'.disk.dart) := by
    by_cases h : l <+: a
    · by_cases h' : a <+: l
      · exact absurd (h'.eq_of_length_le h.length_le) h1
      · exact (P1158.callers_apart hc' hc h' h3).symm
    · exact P1158.callers_apart hc hc' h h2
  refine .none fun v h h' => ?_
  obtain ⟨d, hd, e⟩ := k1 v h
  obtain ⟨d', hd', e'⟩ := k2 v h'
  obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
  exact Set.disjoint_left.1 D hd hd'

end CriticalFK.P2255
