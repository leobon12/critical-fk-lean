import CriticalFK.P2036Facts

/-! P2036, part 3: births in words of the branch, for one input with its exploration. Nothing here is random. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2036
open I01 P1153 P1374 K13
open P594 (perimOf)
open P560 (LabelFine)
open S07 (sideJump sideLeft sidePath)
open P1552 (sideIx Full Visits Marks)

/-- One input with facts, one exploration with nice callers, and a tour which the tree shows. -/
structure Ready (v : K13.Input) (D : Data) (V : S12.Address → Visit) : Prop where
  facts : TreeFacts v
  tour : P1860.Tour D V v.1

variable {v : K13.Input} {D : Data} {V : S12.Address → Visit}

theorem nodeAt_inr {a : S12.Address} {p : S12.PrimaryNode} (h : K13.nodeAt v a = some p) : v.1 a = .inr p := by
  unfold K13.nodeAt at h
  cases h1 : v.1 a with
  | inl u => rw [h1] at h; cases h
  | inr q => rw [h1] at h; cases h; rfl

namespace Ready

theorem of {w : Full} {V : Visits} (F : TreeFacts w.1.1) (hN : ∀ n, Met w.2.1 n → P1860.NiceFan w.2.1 n) (hT : P1552.Tour w V) : Ready w.1.1 w.2 V :=
  ⟨F, hT.1, hN, fun a => by
    obtain ⟨p, h1, h2⟩ := (hT.2 a).1
    exact ⟨p, nodeAt_inr h1, h2⟩⟩

variable (R : Ready v D V)
include R

theorem at_nd (a : S12.Address) : K13.nodeAt v a = some (nd v a) := by
  unfold K13.nodeAt; rw [R.facts.node a]

theorem shows (a : S12.Address) : (V a).Shows D.1 a (nd v a) := by
  obtain ⟨p, h1, h2⟩ := R.tour.node a
  cases Sum.inr.inj ((R.facts.node a).symm.trans h1)
  exact h2

theorem run (a : S12.Address) : P1860.NiceRun ((V a).branch D.1) := (R.tour.nice a).run _

theorem perim_kid (a : S12.Address) (i : ℕ) : P598.perimOf (nd v (P873.child a i)) = perimOf (v.1 (P873.child a i)) := by
  rw [R.facts.node (P873.child a i)]; rfl

theorem perim_pos (a : S12.Address) (i : ℕ) : 0 < perimOf (v.1 (P873.child a i)) := by
  obtain ⟨τ, h1, h2⟩ := R.facts.kid a i
  rw [h2]; exact abs_pos.2 h1

/-- The child number i is born where the tree jumps by its perimeter. -/
theorem time {a : S12.Address} {i : ℕ} {j : ℝ≥0 × S07.Side} (hj : (V a).Cut D.1 i j) {τ : ℝ≥0} (h0 : G (path (nd v a)) τ ≠ 0)
    (hτ : perimOf (v.1 (P873.child a i)) = |G (path (nd v a)) τ|) : j.1 = (V a).start + τ := by
  refine P1860.cut_time (R.shows a) (R.run a) (R.facts.last a) (R.facts.ties a) (f := fun k => perimOf (v.1 (P873.child a k)))
    (strictAnti_nat_of_succ_lt (R.facts.anti a)) ?_ hj h0 hτ.symm
  ext y
  constructor
  · rintro ⟨k, rfl⟩; exact R.facts.kid a k
  · rintro ⟨τ, h1, rfl⟩; exact R.facts.jump a τ h1

theorem size {a : S12.Address} {j : ℝ≥0 × S07.Side} (hj : (V a).Later D.1 j) : |G (path (nd v a)) (j.1 - (V a).start)| = (V a).size D.1 j :=
  P1860.size_of (R.shows a) (R.run a) hj.2 hj.1.2.2

theorem cut_size {a : S12.Address} {i : ℕ} {j : ℝ≥0 × S07.Side} (hj : (V a).Cut D.1 i j) : (V a).size D.1 j = perimOf (v.1 (P873.child a i)) := by
  obtain ⟨τ, h1, h2⟩ := R.facts.kid a i
  rw [← R.size hj.1, R.time hj h1 h2, add_tsub_cancel_left, h2]

/-- A later jump whose size is the perimeter of the child number i is its birth. -/
theorem cut_of {a : S12.Address} {i : ℕ} {j : ℝ≥0 × S07.Side} (hj : (V a).Later D.1 j) (h : (V a).size D.1 j = perimOf (v.1 (P873.child a i))) :
    (V a).Cut D.1 i j := by
  obtain ⟨j', h1, -⟩ := R.tour.cut a i
  obtain rfl := h1.2.2 j hj (h.trans (R.cut_size h1).symm)
  exact h1

theorem all {a : S12.Address} {j : ℝ≥0 × S07.Side} (hj : (V a).Later D.1 j) : ∃ i, (V a).Cut D.1 i j := by
  have h1 := R.size hj
  have h2 : G (path (nd v a)) (j.1 - (V a).start) ≠ 0 := fun h => by
    rw [h, abs_zero] at h1
    exact hj.1.2.2 (abs_eq_zero.1 h1.symm)
  obtain ⟨k, hk⟩ := R.facts.jump a _ h2
  exact ⟨k, R.cut_of hj (h1.symm.trans hk.symm)⟩

/-- Both sides of the node are the sides of the branch. -/
theorem side (a : S12.Address) (k : Fin 2) (t : ℝ≥0) : P598.sideOf (nd v a) k t = sidePath ((V a).path D.1) (sideIx k) ((V a).start + t) := by
  have := (R.shows a).sides t
  fin_cases k
  · exact this.1
  · exact this.2

theorem side_left (a : S12.Address) (k : Fin 2) {τ : ℝ≥0} :
    Tendsto (P598.sideOf (nd v a) k) (𝓝[<] τ) (𝓝 (sideLeft ((V a).path D.1) (sideIx k) ((V a).start + τ))) := by
  have h1 : Tendsto (fun t => (V a).start + t) (𝓝[<] τ) (𝓝[<] ((V a).start + τ)) :=
    tendsto_nhdsWithin_iff.2 ⟨((show Continuous fun t : ℝ≥0 => (V a).start + t by fun_prop).tendsto τ).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht using add_lt_add_right (show t < τ from ht) _⟩
  exact ((P183.tendsto_sideLeft ((V a).path D.1) (sideIx k) _).comp h1).congr fun t => (R.side a k t).symm

theorem jmp_eq (a : S12.Address) (k : Fin 2) {τ : ℝ≥0} (h0 : 0 < τ) :
    jmp (path (nd v a)) k τ = sideJump ((V a).path D.1) (sideIx k) ((V a).start + τ) := by
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have h1 := tendsto_nhds_unique (P1311.cd_left (path (nd v a)) k τ) (R.side_left a k)
  unfold jmp
  rw [h1]
  exact congrArg (· - _) (R.side a k τ)

theorem alive (a : S12.Address) (τ : ℝ≥0) :
    (τ : ℝ≥0∞) < life (nd v a) ↔ (((V a).start + τ : ℝ≥0) : ℝ≥0∞) < ((V a).branch D.1).exploration.lifetime := by
  rw [P1860.life_eq (R.shows a), lt_tsub_iff_left, ENNReal.coe_add]

theorem positive_iff {a : S12.Address} {i : ℕ} {j : ℝ≥0 × S07.Side} (hj : (V a).Cut D.1 i j) :
    (0 < sideJump ((V a).path D.1) j.2 j.1 → (V (P873.child a i)).positive = true) ∧
    (¬ 0 < sideJump ((V a).path D.1) j.2 j.1 → (V (P873.child a i)).positive = false ∧ (V (P873.child a i)).up = false) := by
  obtain ⟨j', h1, c, -, h2⟩ := R.tour.cut a i
  obtain rfl := cut_unique hj h1
  dsimp only at h2
  split_ifs at h2 with h3 h4
  · obtain ⟨n, -, he⟩ := h2
    exact ⟨fun _ => he.positive, fun h => absurd h3 h⟩
  · rw [h2]; exact ⟨fun h => absurd h h3, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨n, -, he⟩ := h2
    exact ⟨fun h => absurd h h3, fun _ => ⟨he.positive, he.up⟩⟩

theorem signs (a : S12.Address) : (nd v a).2.1 = (V a).positive ∧ (nd v a).2.2.1 = (V a).up := Prod.mk.inj (R.shows a).sign

/-- **The signs of a child.** -/
theorem sign {a : S12.Address} {i : ℕ} {u : ℝ≥0} {s : S07.Side} (hj : (V a).Cut D.1 i (u, s)) :
    ((V (P873.child a i)).positive, (V (P873.child a i)).up) =
      if 0 < sideJump ((V a).path D.1) s u then (true, S07.toBool s) else (false, false) := by
  obtain ⟨h1, h2⟩ := R.positive_iff hj
  split_ifs with h
  swap
  · exact Prod.ext (h2 h).1 (h2 h).2
  refine Prod.ext (h1 h) ?_
  obtain ⟨τ, h3, h4⟩ := R.facts.kid a i
  have h5 : u = (V a).start + τ := R.time hj h3 h4
  have h6 : 0 < τ := pos_iff_ne_zero.2 fun h => h3 (h ▸ G_zero _)
  obtain ⟨s1, s2⟩ := R.signs (P873.child a i)
  have h7 := R.facts.still a i τ (s1.trans (h1 h)) h3 h4
  rw [R.jmp_eq a _ h6, ← h5, s2] at h7
  change (V (P873.child a i)).up = S07.toBool s
  cases s <;> cases hu : (V (P873.child a i)).up <;> simp only [S07.toBool, Bool.true_eq_false, Bool.false_eq_true]
  · rw [hu] at h7; exact h.ne' h7
  · rw [hu] at h7; exact h.ne' h7

/-- **Births.** -/
theorem born (a : S12.Address) (i : ℕ) (k : Fin 2) (τ : ℝ≥0) :
    P598.BornAt v a i k τ ↔ (V a).Cut D.1 i ((V a).start + τ, sideIx k) := by
  have ek : P598.kid a i = P873.child a i := P1860.kid_child a i
  have e1 : P598.nodeAt v a = some (nd v a) := R.at_nd a
  have e2 : P598.nodeAt v (P598.kid a i) = some (nd v (P873.child a i)) := by rw [ek]; exact R.at_nd _
  have hs := (R.signs (P873.child a i)).1
  have hval := R.side a k τ
  constructor
  · rintro ⟨p, c, h1, h2, h3, h4, h5, h6⟩
    cases Option.some.inj (e1.symm.trans h1)
    cases Option.some.inj (e2.symm.trans h2)
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h4⟩
    have h7 := tendsto_nhds_unique h6 (R.side_left a k)
    have h8 : |sideJump ((V a).path D.1) (sideIx k) ((V a).start + τ)| = P598.perimOf (nd v (P873.child a i)) := by
      unfold sideJump
      rw [← h7, ← hval]
      split_ifs
      · rw [show ∀ x y : ℝ, x - (x + -y) = y by intros; ring, abs_of_pos h3]
      · rw [show ∀ x y : ℝ, x - (x + y) = -y by intros; ring, abs_neg, abs_of_pos h3]
    refine R.cut_of ⟨⟨by positivity, (R.alive a τ).1 h5, fun h => ?_⟩, lt_add_of_pos_right _ h4⟩ (h8.trans (R.perim_kid a i))
    rw [h, abs_zero] at h8
    exact h3.ne h8
  · intro hj
    have h4 : 0 < τ := pos_of_lt_add_right hj.1.2
    have h8 : |sideJump ((V a).path D.1) (sideIx k) ((V a).start + τ)| = P598.perimOf (nd v (P873.child a i)) :=
      (R.cut_size hj).trans (R.perim_kid a i).symm
    refine ⟨_, _, e1, e2, by rw [R.perim_kid]; exact R.perim_pos a i, h4, (R.alive a τ).2 hj.1.1.2.1, ?_⟩
    convert R.side_left a k using 2
    have h9 : sideLeft ((V a).path D.1) (sideIx k) ((V a).start + τ) =
        P598.sideOf (nd v a) k τ - sideJump ((V a).path D.1) (sideIx k) ((V a).start + τ) := by unfold sideJump; rw [hval]; ring
    obtain ⟨p1, p2⟩ := R.positive_iff hj
    rw [h9, hs, ← h8]
    by_cases h : 0 < sideJump ((V a).path D.1) (sideIx k) ((V a).start + τ)
    · rw [ite_eq_left (p1 h), abs_of_pos h]; ring
    · rw [ite_eq_right (by rw [(p2 h).1]; exact Bool.false_ne_true), abs_of_nonpos (not_lt.1 h)]; ring

/-- **Sources**: an address which begins later than at time zero goes on with the list of its parent, and only such an address. -/
theorem source (a : S12.Address) : P598.sourceOf (nd v a) = 0 ↔ (V a).start ≠ 0 := by
  have hS : ∀ b, P598.sourceOf (nd v b) = P560.sourceOf (v.1 b) := fun b => by rw [R.facts.node b]; rfl
  rcases P1311.address_cases a with rfl | rfl | ⟨l, s, rfl⟩
  · rw [hS]; exact ⟨fun h => absurd h R.facts.blue, fun h => absurd R.tour.tour.blue.start h⟩
  · rw [hS]; exact ⟨fun h => absurd h R.facts.red, fun h => absurd R.tour.tour.red.start h⟩
  obtain ⟨j, h1, h2⟩ := R.tour.cut l s
  have h3 := P1860.child_met h2 (R.tour.met l)
  constructor
  · intro h h4
    obtain ⟨h5, -⟩ := R.tour.inherits R.facts.labels (a := l) (k := s) ⟨by rw [R.facts.node]; rfl, by rw [← hS]; exact h⟩
    obtain ⟨c, -, h2⟩ := h2
    dsimp only at h2
    split_ifs at h2
    · obtain ⟨n, -, he⟩ := h2; rw [he.fresh] at h5; cases h5
    · rw [h2] at h4
      exact absurd h4 (zero_le.trans_lt h1.1.2).ne'
    · obtain ⟨n, -, he⟩ := h2; rw [he.fresh] at h5; cases h5
  · intro h
    have h5 : (V (P873.child l s)).fresh = false := by
      by_contra hf
      exact h (h3.2.2 (by simpa using hf)).1
    rw [hS, R.tour.source]
    unfold Visit.sourceNumber
    rw [h5]; rfl

end Ready
end CriticalFK.P2036
#print axioms CriticalFK.P2036.Ready.born
#print axioms CriticalFK.P2036.Ready.source
#print axioms CriticalFK.P2036.Ready.sign
