import CriticalFK.P1986Atoms

/-! P1986. Births of the callers in a run, the slices which are read from inside at a caller (`ins`), and the lengths of the rims. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut BornAt jumpAt rimLen)
open P865 (isRing firstAt outerAt innerAt rings centrals)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b : S12.Address}

/-! One chart. -/

/-- The caller b leaves its parent at the jump of request number i. -/
structure By (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (b : S12.Address) (i : ℕ) (r : MosaicRequest) : Prop where
  get : (requests c)[i]? = some r
  jump : r.isJump = true
  addr : r.address = b.dropLast
  step : childStep x b = designatedStep x P (requests c) m b.dropLast i

theorem by_ex (h : Draft c P m x) (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : ∃ i r, By c P m x b i r := by
  obtain ⟨l, e, h3, h4, h5, h6⟩ := P1921.born_at (st' h) hb h1 h2
  obtain ⟨i, r, g1, g2, g3, g4⟩ := ((st' h).entered_iff h6).1 (P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩)
  refine ⟨i, r, g1, g2, g3, ?_⟩
  rw [h3, ← g3]
  exact ((P1921.piece_desig (st' h) g1 g2).trans (congrArg some g4)).symm

theorem first_stp (h : Draft c P m x) {i r} (hr : (requests c)[i]? = some r) (hj : r.isJump = true) :
    firstAt x P m (requests c) i = stp c P m x r.address (.beforeJump i) := by
  rw [P865.firstAt_eq hr]; exact (jump_stp h hr hj).1.symm

/-- What is seen of a designated jump. -/
theorem jump_see (h : Draft c P m x) {i r} (hr : (requests c)[i]? = some r) (hj : r.isJump = true) :
    ∃ z e, jumpAt x P c.key.requests m r.address i z e ∧ (pcs c P m x i r).events = [e] ∧
      (if P1923.isUp r then ∃ s runs, e.step = .face s runs else ∃ s k, e.step = .bridge s k) := by
  obtain ⟨e, h1, -, h3, h4⟩ := P1960.jump_get (real' h) hr hj
  have h5 : stp c P m x r.address (.beforeJump i) = (pcs c P m x i r).first := (jump_stp h hr hj).1
  obtain ⟨d, hd⟩ := P1118.caller_of_trace h3
  obtain ⟨z, hz, -⟩ := P872.step_data hd h3
  exact ⟨z, e, ⟨(congrArg (mosaicState x r.address) h5).trans hz, (congrArg (fun l => (mosaicTrace x r.address)[l]?) h5).trans h3⟩, h1, h4⟩

theorem by_born (h : Draft c P m x) (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) {i r} (B : By c P m x b i r) :
    ∃ z e, BornAt x P c.key.requests m b.dropLast b i z e ∧ (pcs c P m x i r).events = [e] ∧
      (if P1923.isUp r then ∃ s runs, e.step = .face s runs else ∃ s k, e.step = .bridge s k) := by
  obtain ⟨z, e, h3, h4, h5⟩ := jump_see h B.get B.jump
  rw [B.addr] at h3
  obtain ⟨d, l, e', g1, g2, g3, g4⟩ := P1920.child_some (whole' h) hb h1 h2
  have g5 : designatedStep x P (requests c) m b.dropLast i = some l := B.step ▸ g2
  have g6 : requestStep x P (mosaicRequests c.key.requests) m b.dropLast (.beforeJump i) = l := by
    have g5 : designatedStep x P (mosaicRequests c.key.requests) m b.dropLast i = some l := g5
    simp [requestStep, g5]
  have g7 : e' = e := by
    have h6 := h3.2
    rw [g6, mosaicTrace, g1] at h6
    exact Option.some.inj (g3.symm.trans h6)
  subst g7
  exact ⟨z, e', ⟨h3, d, g1, g4⟩, h4, h5⟩

theorem ring_up {r : MosaicRequest} (h : r.isJump = true) (hu : P1923.isUp r = true) : isRing r = true := by
  cases r <;> simp_all [MosaicRequest.isJump, P1923.isUp, isRing]

theorem not_up {r : MosaicRequest} (h : r.isJump = true) (hu : P1923.isUp r = false) : ∃ n ε, r = .bridge n ε := by
  cases r <;> simp_all [MosaicRequest.isJump, P1923.isUp]

/-- The slices of the ring of request number i. -/
def ringSet (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : S12.Address) (i : ℕ) : Finset ℕ :=
  (rings (requests c) n).filter fun i' => firstAt x P m (requests c) i' = firstAt x P m (requests c) i

/-- The two lengths of the ring of a designated jump. -/
theorem ring_two (h : Draft c P m x) {i r z e s runs} (hr : (requests c)[i]? = some r) (hj : r.isJump = true)
    (hu : isRing r = true) (he : jumpAt x P c.key.requests m r.address i z e) (hs : e.step = .face s runs) :
    ∑ i' ∈ ringSet c P m x r.address i, outerAt x P m (requests c) i' = runs.length ∧
      ∑ i' ∈ ringSet c P m x r.address i, innerAt x P m (requests c) i' = runs.sum :=
  P865.ring_lengths (adm' h) (P865.mem_rings.2 ⟨r, hr, hu, rfl⟩) (by rw [first_stp h hr hj]; exact he.2) hs

theorem self_ring {i r} (hr : (requests c)[i]? = some r) (hu : isRing r = true) : i ∈ ringSet c P m x r.address i :=
  Finset.mem_filter.2 ⟨P865.mem_rings.2 ⟨r, hr, hu, rfl⟩, rfl⟩

/-- Slices which are counted from inside at the caller b: those of the ring around b, or around the last caller above b which is no
child of a bridge. -/
def ins (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (b : S12.Address) : Set ℕ :=
  if _h : b = [] then ∅ else if b = [0] then (chunkRank (requests c)) '' (centrals (requests c) : Set ℕ)
  else if ∃ i n ε, By c P m x b i (.bridge n ε) then ins c P m x b.dropLast
  else {k | ∃ i r, By c P m x b i r ∧ r.isChunk = true ∧ k = chunkRank (requests c) i}
termination_by b.length
decreasing_by rw [List.length_dropLast]; have := List.length_pos_of_ne_nil _h; omega

theorem ins_nil : ins c P m x [] = ∅ := by rw [ins]; simp
theorem ins_red : ins c P m x [0] = (chunkRank (requests c)) '' (centrals (requests c) : Set ℕ) := by rw [ins]; simp
theorem ins_bridge (h1 : b ≠ []) (h2 : b ≠ [0]) {i n ε} (B : By c P m x b i (.bridge n ε)) : ins c P m x b = ins c P m x b.dropLast := by
  rw [ins, dite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨i, n, ε, B⟩]

/-- One child is not born both by a bridge and by a ring. -/
theorem by_kind (h : Draft c P m x) (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) {i r i' r'} (B : By c P m x b i r) (B' : By c P m x b i' r') :
    P1923.isUp r = P1923.isUp r' := by
  obtain ⟨z, e, ⟨⟨-, g1⟩, -⟩, -, g2⟩ := by_born h hb h1 h2 B
  obtain ⟨z', e', ⟨⟨-, g1'⟩, -⟩, -, g2'⟩ := by_born h hb h1 h2 B'
  have h3 : ∀ {i r}, By c P m x b i r → requestStep x P (mosaicRequests c.key.requests) m b.dropLast (.beforeJump i) = (childStep x b).getD 0 := fun {i r} B => by
    rw [B.step]; rfl
  rw [h3 B] at g1
  rw [h3 B'] at g1'
  obtain rfl := Option.some.inj (g1.symm.trans g1')
  cases hu : P1923.isUp r <;> cases hu' : P1923.isUp r' <;> simp only [hu, hu', ite_true, Bool.false_eq_true, ite_false] at g2 g2' ⊢
  · obtain ⟨s, k, g⟩ := g2; obtain ⟨s', k', g'⟩ := g2'; rw [g] at g'; cases g'
  · obtain ⟨s, k, g⟩ := g2; obtain ⟨s', k', g'⟩ := g2'; rw [g] at g'; cases g'

theorem ins_ring (h : Draft c P m x) (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) {i r} (B : By c P m x b i r) (hu : isRing r = true) :
    ins c P m x b = {k | ∃ i r, By c P m x b i r ∧ r.isChunk = true ∧ k = chunkRank (requests c) i} := by
  rw [ins, dite_eq_right h1, ite_eq_right h2, ite_eq_right]
  rintro ⟨i', n, ε, B'⟩
  have := by_kind h hb h1 h2 B B'
  cases r <;> simp_all [P1923.isUp, isRing]

/-- The slices of `ins b` are cut out above b, or central. -/
theorem ins_above : ∀ (L : ℕ) (b : S12.Address), b.length = L → ∀ k ∈ ins c P m x b, ∃ i r, (requests c)[i]? = some r ∧ r.isChunk = true ∧
    k = chunkRank (requests c) i ∧ ((∃ t u, r = .central t u) ∨ r.address.length < b.length) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro b hL k hk
    by_cases h1 : b = []
    · subst h1; rw [ins_nil] at hk; cases hk
    have hl := List.length_pos_of_ne_nil h1
    by_cases h2 : b = [0]
    · subst h2
      rw [ins_red] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      obtain ⟨t, u, hi⟩ := P865.mem_centrals.1 hi
      exact ⟨i, _, hi, rfl, rfl, .inl ⟨t, u, rfl⟩⟩
    rw [ins, dite_eq_right h1, ite_eq_right h2] at hk
    split_ifs at hk
    · obtain ⟨i, r, h3, h4, h5, h6⟩ := ih b.dropLast.length (by rw [List.length_dropLast]; omega) _ rfl k hk
      refine ⟨i, r, h3, h4, h5, h6.imp_right fun h => h.trans ?_⟩
      rw [List.length_dropLast]; omega
    · obtain ⟨i, r, B, h3, h4⟩ := hk
      refine ⟨i, r, B.get, h3, h4, .inr ?_⟩
      rw [B.addr, List.length_dropLast]; omega

/-- A slice which is cut out of a itself is counted from outside at a. -/
theorem ins_own {i r} (hi : (requests c)[i]? = some r) (hu : isRing r = true) (ha : r.address = a) : chunkRank (requests c) i ∉ ins c P m x a := by
  intro h
  obtain ⟨i', r', h1, h2, h3, h4⟩ := ins_above _ a rfl _ h
  have h5 := P881.rank_inj _ _ hi (P865.chunk_of_ring hu) h1 h2 h3
  subst h5
  obtain rfl := Option.some.inj (hi.symm.trans h1)
  rcases h4 with ⟨t, u, rfl⟩ | h4
  · simp [isRing] at hu
  · rw [ha] at h4; omega

theorem ringSet_mem {n : S12.Address} {i i' : ℕ} (h : i' ∈ ringSet c P m x n i) : ∃ r, (requests c)[i']? = some r ∧ isRing r = true ∧ r.address = n ∧
    firstAt x P m (requests c) i' = firstAt x P m (requests c) i := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  obtain ⟨r, h3, h4, h5⟩ := P865.mem_rings.1 h1
  exact ⟨r, h3, h4, h5, h2⟩

theorem jump_of_ring {r : MosaicRequest} (hu : isRing r = true) : r.isJump = true := (P865.ring_jump hu).1

/-- The slices of the ring around b are counted from inside at b. -/
theorem ringSet_ins (h : Draft c P m x) (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) {i r} (B : By c P m x b i r) (hu : isRing r = true)
    {i'} (hi' : i' ∈ ringSet c P m x b.dropLast i) : chunkRank (requests c) i' ∈ ins c P m x b := by
  obtain ⟨r', h3, h4, h5, h6⟩ := ringSet_mem hi'
  rw [ins_ring h hb h1 h2 B hu]
  refine ⟨i', r', ⟨h3, jump_of_ring h4, h5, ?_⟩, P865.chunk_of_ring h4, rfl⟩
  have e1 := P1921.piece_desig (st' h) B.get B.jump
  have e2 := P1921.piece_desig (st' h) h3 (jump_of_ring h4)
  rw [B.addr] at e1
  rw [h5] at e2
  rw [P865.firstAt_eq h3, P865.firstAt_eq B.get] at h6
  exact B.step.trans (e1.trans ((congrArg some h6).symm.trans e2.symm))

/-! Runs. -/

variable {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {A : Set ℕ} {E : Set BirthMark}

namespace Run
variable (H : Run c Q M X s)
include H

theorem lt_iff (ha : a ∈ callers c) {t u} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) (i j : ℕ) :
    stp c (Q i) (M i) (X i) a t < stp c (Q i) (M i) (X i) a u ↔ stp c (Q j) (M j) (X j) a t < stp c (Q j) (M j) (X j) a u :=
  (H.kind j i).order a ha t u ht hu
theorem le_iff (ha : a ∈ callers c) {t u} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) (i j : ℕ) :
    stp c (Q i) (M i) (X i) a t ≤ stp c (Q i) (M i) (X i) a u ↔ stp c (Q j) (M j) (X j) a t ≤ stp c (Q j) (M j) (X j) a u := by
  rw [← not_lt, ← not_lt, H.lt_iff ha hu ht i j]
theorem eq_iff (ha : a ∈ callers c) {t u} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) (i j : ℕ) :
    stp c (Q i) (M i) (X i) a t = stp c (Q i) (M i) (X i) a u ↔ stp c (Q j) (M j) (X j) a t = stp c (Q j) (M j) (X j) a u := by
  rw [le_antisymm_iff, le_antisymm_iff, H.le_iff ha ht hu i j, H.le_iff ha hu ht i j]

theorem jump_mem {i : ℕ} {r : MosaicRequest} (hr : (requests c)[i]? = some r) (hj : r.isJump = true) : r.address ∈ callers c := by
  obtain ⟨-, -, -, -, -, h⟩ := (st' (H.draft 0)).jump_data hr hj; exact h

theorem ringSet_eq {i : ℕ} {r : MosaicRequest} (hr : (requests c)[i]? = some r) (hj : r.isJump = true) (j j' : ℕ) :
    ringSet c (Q j) (M j) (X j) r.address i = ringSet c (Q j') (M j') (X j') r.address i := by
  refine Finset.filter_congr fun i' hi' => ?_
  obtain ⟨r', h1, h2, h3⟩ := P865.mem_rings.1 hi'
  rw [first_stp (H.draft j) hr hj, first_stp (H.draft j') hr hj, first_stp (H.draft j) h1 (jump_of_ring h2), first_stp (H.draft j') h1 (jump_of_ring h2), h3]
  exact H.eq_iff (H.jump_mem hr hj) (.before h1 h3 (jump_of_ring h2)) (.before hr rfl hj) j j'

theorem by_all {i : ℕ} {r : MosaicRequest} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) {j : ℕ} (B : By c (Q j) (M j) (X j) b i r) (j' : ℕ) : By c (Q j') (M j') (X j') b i r :=
  ⟨B.get, B.jump, B.addr, ((H.kind j j').child b hb h1 h2 i (List.getElem?_eq_some_iff.1 B.get).1).2 B.step⟩

end Run
end CriticalFK.P1986
