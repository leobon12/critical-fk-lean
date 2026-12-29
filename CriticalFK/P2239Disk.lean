import CriticalFK.P2238Run

/-! P2239: one disk. A disk without triangles has a short rim (`hollow`). A set of glued slots with few exits is small (`few`): every slot of it reaches an exit in less than m steps.
A base which a peeling step loses is the active edge (`lost_active`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2239
open I01 S03 S08 P1856 P2051 P2129 P2133 P656 P2238

section disk
variable {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}

theorem op_op (t : ST1.Flag n) : bs M (op M (op M t)) = bs M t := by
  rw [← flip_bs, ← flip_bs, P70.tutteFlip_involutive]

/-- Both sides of a base without triangles are at slots. -/
theorem both_rim (f : P1118.Fit D) {t} (h : bs M t ∈ range D.dart) (h1 : .inl t ∉ range D.dart) (h2 : .inl (op M t) ∉ range D.dart) :
    sideNumber (bs M t) ∈ D.boundary ∧ sideNumber (bs M (op M t)) ∈ D.boundary :=
  ⟨(bd_iff f.exact f.injective).2 ⟨h, h1⟩, (bd_iff f.exact f.injective).2 ⟨by rw [← flip_bs]; exact flip_mem f.exact h, h2⟩⟩

/-- **A disk without triangles has a short rim.** -/
theorem hollow (f : P1118.Fit D) {m : ℕ} (hm : 0 < m) (hT : D.filling ∉ TreeRun m) (h : ∀ t, .inl t ∉ range D.dart) : D.boundary.length < m := by
  rw [boundary_length]
  by_contra hn
  refine hT (run_of (i := 0) f (by omega) (by omega) fun r hr => ?_)
  have hr' : (r + 0) % D.filling.1 < D.boundary.length := by rw [boundary_length]; exact Nat.mod_lt _ (by omega)
  obtain ⟨t, ht⟩ := rim_base f.exact (List.getElem_mem hr')
  have h1 := (bd_iff f.exact f.injective).1 (by rw [ht]; exact List.getElem_mem hr')
  exact ⟨t, by rw [List.getElem?_eq_getElem hr', ht], (both_rim f h1.1 h1.2 (h _)).2⟩

/-- **Few exits, few slots.** -/
theorem few (f : P1118.Fit D) {m : ℕ} (hm : 0 < m) (hT : D.filling ∉ TreeRun m) (G : Set ℕ) (X : Finset ℕ)
    (h1 : ∀ v ∈ G, v ∈ D.boundary ∧ ∃ t, v = sideNumber (bs M t) ∧ sideNumber (bs M (op M t)) ∈ D.boundary)
    (h2 : ∀ j v v', j < D.filling.1 → D.boundary[j]? = some v → D.boundary[(j+1) % D.filling.1]? = some v' → v ∈ G → v' ∉ G → v' ∈ X) :
    G.encard ≤ ((X.card + 1) * m : ℕ) := by
  have hG : G ⊆ (D.boundary.toFinset : Set ℕ) := fun v hv => by simpa using (h1 v hv).1
  have hc : D.boundary.toFinset.card ≤ D.filling.1 := (List.toFinset_card_le _).trans (boundary_length D).le
  rcases Nat.lt_or_ge D.filling.1 m with hN | hN
  · refine (encard_le_encard hG).trans ?_
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast hc.trans (hN.le.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos _)))
  set N := D.filling.1 with hNd
  have hN0 : 0 < N := by omega
  have get : ∀ j, ∃ v, D.boundary[j % N]? = some v := fun j => ⟨_, List.getElem?_eq_getElem (by rw [boundary_length]; exact Nat.mod_lt _ hN0)⟩
  -- every slot of G reaches an exit
  have key : ∀ v, ∃ q : ℕ × ℕ, v ∈ G → q.1 ∈ X ∧ q.2 < m ∧ ∃ j < N, D.boundary[j]? = some v ∧ D.boundary[(j + q.2 + 1) % N]? = some q.1 := fun v => by
    by_cases hv : v ∈ G
    swap
    · exact ⟨(0,0), fun h => absurd h hv⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (h1 v hv).1
    have hjN : j < N := by have := (List.getElem?_eq_some_iff.1 hj).1; rwa [boundary_length] at this
    have hex : ∃ r, ∃ w, D.boundary[(j + r) % N]? = some w ∧ w ∉ G ∧ r ≤ m := by
      by_contra hno
      push Not at hno
      refine hT (run_of (i := j) f hN0 hN fun r hr => ?_)
      obtain ⟨w, hw⟩ := get (j + r)
      have hwG : w ∈ G := by
        by_contra hw'
        exact absurd (hno r w hw hw') (by omega)
      obtain ⟨-, t, rfl, ht⟩ := h1 w hwG
      exact ⟨t, by rw [Nat.add_comm r j]; exact hw, ht⟩
    obtain ⟨w, g1, g2, g3⟩ := Nat.find_spec hex
    set r := Nat.find hex with hr
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hjN, hj] at g1
      exact g2 (Option.some.inj g1 ▸ hv)
    obtain ⟨u, hu⟩ := get (j + (r - 1))
    have huG : u ∈ G := by
      by_contra hu'
      exact Nat.find_min hex (show r - 1 < r by omega) ⟨u, hu, hu', by omega⟩
    refine ⟨(w, r - 1), fun _ => ⟨?_, by dsimp only; omega, j, hjN, hj, ?_⟩⟩
    · refine h2 _ u w (Nat.mod_lt _ hN0) hu ?_ huG g2
      rw [Nat.mod_add_mod, show j + (r-1) + 1 = j + r by omega]; exact g1
    · dsimp only; rw [show j + (r-1) + 1 = j + r by omega]; exact g1
  choose q hq using key
  have nd : D.boundary.Nodup := P656.boundary_nodup D f.injective
  have hinj : InjOn q G := by
    intro v hv v' hv' e
    obtain ⟨-, -, j, a1, a2, a3⟩ := hq v hv
    obtain ⟨-, -, j', b1, b2, b3⟩ := hq v' hv'
    rw [← e] at b3
    have e1 := same_place nd a3 b3
    have e2 : j ≡ j' [MOD N] := Nat.ModEq.add_right_cancel' ((q v).2 + 1) (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact e1)
    have e3 : j = j' := by have := e2; rwa [Nat.ModEq, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1] at this
    subst e3
    exact Option.some.inj (a2.symm.trans b2)
  have hmaps : q '' G ⊆ ((X ×ˢ Finset.range m : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a1, a2, -⟩ := hq v hv
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨a1, Finset.mem_range.2 a2⟩)
  rw [← hinj.encard_image]
  refine (encard_le_encard hmaps).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Finset.card_product, Finset.card_range]
  exact_mod_cast Nat.mul_le_mul_right m (Nat.le_succ _)
end disk

section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}

/-- **A base which is lost at a step is the active edge.** -/
theorem lost_active (hx : P872.Exact z.disk) (h : IsPeelEvent x z e) {q} (hd : .inr q ∈ range z.disk.dart) (hc : .inr q ∉ range e.child.dart)
    (ha : .inr q ∉ range e.after.disk.dart) : sideNumber (M := ST1.representative x.1.1) (.inr q) = z.frame.active ∨
      sideNumber (tutteFlip (ST1.representative x.1.1) (.inr q)) = z.frame.active := by
  obtain ⟨a, haq⟩ := hd
  have hcr : ¬ diskCrossed z.disk.filling.2 a := fun h => by obtain ⟨t, ht⟩ := (hx.2.1 a).1 h; rw [haq] at ht; cases ht
  have fl : ∀ {b : DiskDart z.disk.filling.2}, sideNumber (z.disk.dart b) = z.frame.active → a = b ∨ a = diskFlip z.disk.filling.2 b →
      sideNumber (M := ST1.representative x.1.1) (.inr q) = z.frame.active ∨ sideNumber (tutteFlip (ST1.representative x.1.1) (.inr q)) = z.frame.active := by
    rintro b hb (rfl | rfl)
    · rw [haq] at hb; exact .inl hb
    · rw [hx.1 b] at haq
      right; rw [← haq, P70.tutteFlip_involutive]; exact hb
  have h5 := h.2.2.2.2
  rcases e with ⟨st, ins, C, W⟩
  dsimp only at hc ha h5
  cases st with
  | bridge s j =>
    cases ins with
    | face => exact h5.elim
    | bridge s' j' p =>
      obtain ⟨-, -, -, h6, -⟩ := h5
      have key : ∀ A B : EmbeddedDisk (ST1.representative x.1.1), EmbeddedBridge z A B → .inr q ∉ range A.dart → .inr q ∉ range B.dart →
          sideNumber (M := ST1.representative x.1.1) (.inr q) = z.frame.active ∨ sideNumber (tutteFlip (ST1.representative x.1.1) (.inr q)) = z.frame.active := by
        rintro A B ⟨g, ⟨g1, -, -, g4⟩, g5, g6, -⟩ hA hB
        obtain ⟨b, rfl⟩ := g.surjective a
        rcases b with (b | b) | b
        · exact absurd ⟨b, (g5 b).trans haq⟩ hA
        · exact absurd ⟨b, (g6 b).trans haq⟩ hB
        · refine fl g4 ?_
          cases b
          · exact .inl rfl
          · exact .inr (g1 (.inr false))
      split_ifs at h6
      · exact key _ _ h6 hc ha
      · exact key _ _ h6 ha hc
  | face s runs =>
    cases ins with
    | bridge => exact h5.elim
    | face s' d' rep co =>
      obtain ⟨-, -, ⟨-, -, -, g, ⟨g1, -, g3, g4⟩, g5, g6, -⟩, -⟩ := h5
      obtain ⟨b, rfl⟩ := g.surjective a
      rcases b with ((b | b) | b) | b
      · exact absurd ⟨b, (g5 b).trans haq⟩ hc
      · exact absurd ⟨b, (g6 b).trans haq⟩ ha
      · refine fl g4 ?_
        cases b
        · exact .inl rfl
        · exact .inr (g1 (.inl (.inr false)))
      · exact absurd ((g3 (.inr b)).1 trivial) hcr
end step

/-- **Neighbours on the rim**, in the lists of a state. -/
theorem next_cases {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (hz : z.Valid) {j v v' : ℕ} (hj : j < z.disk.filling.1) (h : z.disk.boundary[j]? = some v)
    (h' : z.disk.boundary[(j+1) % z.disk.filling.1]? = some v') :
    v' = z.frame.active ∨ v' = z.frame.target ∨ (∃ y, z.frame.left[y]? = some v' ∧ (y + 1 = z.frame.left.length ∨ z.frame.left[y+1]? = some v)) ∨
      ∃ y, z.frame.right[y]? = some v' ∧ ((y = 0 ∧ v = z.frame.target) ∨ ∃ w, y = w + 1 ∧ z.frame.right[w]? = some v) := by
  obtain ⟨i₀, hi⟩ := valid_frameRim hz
  set N := z.disk.filling.1 with hN
  have hl : (frameRim z.frame).length = N := by rw [← hi, List.length_rotate, boundary_length]
  have hN2 : N = z.frame.left.length + z.frame.right.length + 2 := by rw [← hl]; simp [frameRim]; omega
  -- the place of j in the turned list
  obtain ⟨p, hp, hpj⟩ : ∃ p < N, (p + i₀) % N = j := by
    refine ⟨(j + (N - i₀ % N)) % N, Nat.mod_lt _ (by omega), ?_⟩
    have h3 := Nat.mod_lt i₀ (show 0 < N by omega)
    have h4 := Nat.div_add_mod i₀ N
    rw [Nat.mod_add_mod, show j + (N - i₀ % N) + i₀ = j + N * (i₀ / N + 1) by rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have get : ∀ q < N, (frameRim z.frame)[q]? = z.disk.boundary[(q + i₀) % N]? := fun q hq => by
    rw [← hi, List.getElem?_rotate (by rwa [boundary_length]), boundary_length]
  have g1 : (frameRim z.frame)[p]? = some v := by rw [get p hp, hpj]; exact h
  have g2 : (frameRim z.frame)[(p+1) % N]? = some v' := by
    rw [get _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod, show p + 1 + i₀ = p + i₀ + 1 by omega, ← Nat.mod_add_mod, hpj]; exact h'
  unfold frameRim at g1 g2
  rcases Nat.lt_or_ge (p+1) N with h1 | h1
  swap
  · rw [show p + 1 = N by omega, Nat.mod_self] at g2
    exact .inl (Option.some.inj g2).symm
  rw [Nat.mod_eq_of_lt h1, List.getElem?_cons_succ] at g2
  rcases Nat.lt_trichotomy p z.frame.left.length with h2 | h2 | h2
  · rw [List.getElem?_append_left (by rwa [List.length_reverse]), List.getElem?_reverse h2] at g2
    refine .inr (.inr (.inl ⟨_, g2, ?_⟩))
    rcases p with _ | p
    · left; omega
    · right
      rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [List.length_reverse]; omega), List.getElem?_reverse (by omega)] at g1
      rw [← g1]; congr 1; omega
  · rw [List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse, h2, Nat.sub_self] at g2
    exact .inr (.inl (Option.some.inj g2).symm)
  · obtain ⟨y, rfl⟩ : ∃ y, p = z.frame.left.length + 1 + y := ⟨p - z.frame.left.length - 1, by omega⟩
    rw [List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse,
      show z.frame.left.length + 1 + y - z.frame.left.length = y + 1 by omega, List.getElem?_cons_succ] at g2
    refine .inr (.inr (.inr ⟨y, g2, ?_⟩))
    rw [show z.frame.left.length + 1 + y = z.frame.left.length + y + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse, Nat.add_sub_cancel_left] at g1
    rcases y with _ | w
    · exact .inl ⟨rfl, (Option.some.inj g1).symm⟩
    · exact .inr ⟨w, rfl, g1⟩
end CriticalFK.P2239
