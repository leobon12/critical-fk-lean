import CriticalFK.P1987Main
import CriticalFK.P1984Jumps

/-! P2091: ranks along a row. A list of steps w "shows" the pieces L of a caller with the data of the key k (`Show`). If the sizes of k lie on the
prescribed sides of the cutoff θ (`Near`), the number of steps beyond θ before each piece is a sum which does not depend on k. So two such lists
have the same ranks at corresponding jumps (`rank_same`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2091
open I01 P1402 P1893 P1987 P1923
open P1751 (requests)
open P1752 (durOf sweepSet outerOf)
open P1984 (Counts jumps)

/-! ## Lists -/

theorem filter_range {n : ℕ} {p : ℕ → Prop} [DecidablePred p] {r l : ℕ} : ((List.range n).filter fun i => decide (p i))[r]? = some l ↔
    l < n ∧ p l ∧ ((List.range l).filter fun i => decide (p i)).length = r := by
  have key : l < n → p l → ((List.range n).filter fun i => decide (p i))[((List.range l).filter fun i => decide (p i)).length]? = some l := by
    intro h1 h2
    have := P865.filter_get (fun i => decide (p i)) (List.range n) (i := l) (r := l) (by simp [h1]) (by simpa using h2)
    rwa [List.take_range, min_eq_left h1.le] at this
  constructor
  · intro h
    have h1 := List.mem_filter.1 (List.mem_of_getElem? h)
    have h2 := List.mem_range.1 h1.1
    have h3 : p l := by simpa using h1.2
    refine ⟨h2, h3, ?_⟩
    have h4 := key h2 h3
    have hn : ((List.range n).filter fun i => decide (p i)).Nodup := List.nodup_range.filter _
    obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨g3, g4⟩ := List.getElem?_eq_some_iff.1 h4
    exact (hn.getElem_inj_iff.1 (g4.trans g2.symm))
  · rintro ⟨h1, h2, rfl⟩
    exact key h1 h2

/-- Number of steps beyond θ among the first n. -/
def cnt (w : List F14.Step) (f : Bool) (θ : ℝ) (n : ℕ) : ℕ := (w.take n).countP fun s => decide (Counts s f θ)

theorem cnt_range (w : List F14.Step) (f : Bool) (θ : ℝ) : ∀ l ≤ w.length,
    ((List.range l).filter fun i => decide (∃ s, w[i]? = some s ∧ Counts s f θ)).length = cnt w f θ l := by
  intro l
  induction l with
  | zero => simp [cnt]
  | succ l ih =>
    intro h
    have hl : l < w.length := h
    rw [List.range_succ, List.filter_append, List.length_append, ih hl.le, cnt, cnt, List.take_succ_eq_append_getElem hl, List.countP_append]
    congr 1
    by_cases hc : Counts w[l] f θ <;> simp [hc, List.getElem?_eq_getElem hl]

theorem jumps_iff {w : List F14.Step} {f : Bool} {θ : ℝ} {r l : ℕ} :
    (jumps w f θ)[r]? = some l ↔ (∃ s, w[l]? = some s ∧ Counts s f θ) ∧ cnt w f θ l = r := by
  unfold jumps
  refine (filter_range (p := fun i => ∃ s, w[i]? = some s ∧ Counts s f θ)).trans ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [← cnt_range w f θ l h1.le]; convert h3⟩
  · rintro ⟨h2, h3⟩
    have h1 : l < w.length := by obtain ⟨s, hs, -⟩ := h2; exact (List.getElem?_eq_some_iff.1 hs).1
    exact ⟨h1, h2, by rw [← h3, ← cnt_range w f θ l h1.le]; congr!⟩

/-- Steps beyond θ against the moves of the word. -/
theorem count_between {V : List F14.Step} {f : Bool} {θ D : ℝ} (h0 : 0 ≤ θ) (hD : 0 ≤ D)
    (hV : ∀ e ∈ V, ∀ s runs, e = .face s runs → |(runs.sum : ℝ) - runs.length| ≤ D) :
    bigMoves (V.map S08.forgetStep) f (θ + 2) ≤ V.countP (fun s => decide (Counts s f θ)) ∧
      V.countP (fun s => decide (Counts s f θ)) ≤ bigMoves (V.map S08.forgetStep) f (θ - D - 2) := by
  unfold bigMoves
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map, List.countP_map]
  constructor <;> refine List.countP_mono_left fun e he h => ?_
  · rcases e with ⟨s, k⟩ | ⟨s, runs⟩ <;> cases f <;> simp [S08.forgetStep, Counts, F14.Step.increment] at h ⊢ <;> first | linarith | skip
    exact .inl (by linarith)
  · rcases e with ⟨s, k⟩ | ⟨s, runs⟩ <;> cases f <;> simp [S08.forgetStep, Counts, F14.Step.increment] at h ⊢
    · linarith
    · have h2 := abs_le.1 (hV _ he s runs rfl)
      push_cast at h2
      rcases h with h | h <;> linarith

/-! ## A list of steps along a row -/

variable {c : FiniteChartCode}

/-- The steps w show the pieces L with the data of k. `S j`: the slices of the ring at which the request j lies. -/
structure Show (c : FiniteChartCode) (k : RawChartKey c) (Q : ℝ) (L : List ℕ) (S : ℕ → Finset ℕ) (w : List F14.Step) : Prop where
  pos : 0 < Q
  sweep : ∀ q j r, L[q]? = some j → (requests c)[j]? = some r → r.isSweep = true →
    ((w.drop (width c k (L.take q))).take (durOf c k j)).map S08.forgetStep = keyWord c k (sweepRank (requests c) j)
  bridge : ∀ q j a ε, L[q]? = some j → (requests c)[j]? = some (.bridge a ε) → ∃ s n, w[width c k (L.take q)]? = some (.bridge s n) ∧
    (n : ℤ) = val c k (.bridge j)
  ring : ∀ q j r, L[q]? = some j → (requests c)[j]? = some r → P865.isRing r = true → ∃ s runs, w[width c k (L.take q)]? = some (.face s runs) ∧
    runs.length = ∑ i ∈ S j, outerOf c k i
  even : ∀ t < width c k L, ∀ s runs, w[t]? = some (.face s runs) → |(runs.sum : ℝ) - runs.length| ≤ Q ^ (3/4 : ℝ)

/-- The sizes of the key k against the cutoff θ: N the numbers of large moves of the sweeps, Br the large bridges, Ri the large rings. -/
structure Near (c : FiniteChartCode) (k : RawChartKey c) (Q θ : ℝ) (N : ℕ → Bool → ℕ) (Br : ℕ → Prop) (Ri : Finset ℕ → Prop) : Prop where
  pos : 0 ≤ θ
  word : ∀ i < c.key.schema.sweeps, ∀ f, bigMoves (keyWord c k i) f (θ + 2) = N i f ∧ bigMoves (keyWord c k i) f (θ - Q ^ (3/4 : ℝ) - 2) = N i f
  bridge : ∀ j a ε, (requests c)[j]? = some (.bridge a ε) → (θ < (val c k (.bridge j) : ℝ) ↔ Br j)
  ring : ∀ S : Finset ℕ, S.Nonempty → (∀ i ∈ S, ∃ r, (requests c)[i]? = some r ∧ P865.isRing r = true) → ∀ z : ℝ,
    |z - (∑ i ∈ S, outerOf c k i : ℕ)| ≤ Q ^ (3/4 : ℝ) → (θ < max ((∑ i ∈ S, outerOf c k i : ℕ) : ℝ) z ↔ Ri S)

/-- What the piece j adds to a rank. -/
def gain (c : FiniteChartCode) (N : ℕ → Bool → ℕ) (Br : ℕ → Prop) (Ri : Finset ℕ → Prop) (S : ℕ → Finset ℕ) (f : Bool) (j : ℕ) : ℕ :=
  match (requests c)[j]? with
  | some (.sweep _ _ _) => N (sweepRank (requests c) j) f
  | some (.bridge _ _) => if f = false ∧ Br j then 1 else 0
  | some (.face _ _) | some (.chunk _ _ _ _) => if f = true ∧ Ri (S j) then 1 else 0
  | _ => 0

/-- The list L consists of sweeps and jumps, and S j is a ring. -/
structure Fair (c : FiniteChartCode) (L : List ℕ) (S : ℕ → Finset ℕ) : Prop where
  kind : ∀ j ∈ L, ∃ r, (requests c)[j]? = some r ∧ (r.isSweep = true ∨ r.isJump = true)
  ring : ∀ j ∈ L, ∀ r, (requests c)[j]? = some r → P865.isRing r = true →
    (S j).Nonempty ∧ ∀ i ∈ S j, ∃ r, (requests c)[i]? = some r ∧ P865.isRing r = true

theorem width_take (k : RawChartKey c) {L : List ℕ} {q j : ℕ} (h : L[q]? = some j) :
    width c k (L.take (q+1)) = width c k (L.take q) + wide c k j := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.take_succ_eq_append_getElem h1, width_snoc]

theorem width_le (k : RawChartKey c) (L : List ℕ) (q : ℕ) : width c k (L.take q) ≤ width c k L := by
  have h : width c k L = width c k (L.take q) + width c k (L.drop q) := by
    unfold width
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

theorem wide_jump (k : RawChartKey c) {j : ℕ} {r} (h : (requests c)[j]? = some r) (hr : r.isJump = true) : wide c k j = 1 := by
  refine ite_eq_right fun hs => ?_
  obtain ⟨s, g1, g2⟩ := P1752.mem_sweepSet.1 hs
  rw [h, Option.some.injEq] at g1
  subst g1
  exact not_both hr g2

theorem wide_sweep (k : RawChartKey c) {j : ℕ} {r} (h : (requests c)[j]? = some r) (hr : r.isSweep = true) : wide c k j = durOf c k j :=
  ite_eq_left (P1752.mem_sweepSet.2 ⟨r, h, hr⟩)

theorem rank_sweep {j : ℕ} {r} (h : (requests c)[j]? = some r) (hr : r.isSweep = true) : sweepRank (requests c) j < c.key.schema.sweeps :=
  (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isSweep _ h hr)).1

variable {k k' : RawChartKey c} {Q Q' θ θ' : ℝ} {L : List ℕ} {S : ℕ → Finset ℕ} {w w' : List F14.Step} {N : ℕ → Bool → ℕ} {Br : ℕ → Prop}
  {Ri : Finset ℕ → Prop}

/-- A designated jump counts, or does not, by its size in the key. -/
theorem jump_step (H : Show c k Q L S w) (K : Near c k Q θ N Br Ri) (F : Fair c L S) (f : Bool) {q j : ℕ} {r} (hq : L[q]? = some j)
    (hj : (requests c)[j]? = some r) (hr : r.isJump = true) :
    ∃ s, w[width c k (L.take q)]? = some s ∧ gain c N Br Ri S f j = if Counts s f θ then 1 else 0 := by
  have ring : P865.isRing r = true → (gain c N Br Ri S f j = if f = true ∧ Ri (S j) then 1 else 0) →
      ∃ s, w[width c k (L.take q)]? = some s ∧ gain c N Br Ri S f j = if Counts s f θ then 1 else 0 := by
    intro h1 h2
    obtain ⟨s, runs, g1, g2⟩ := H.ring q j r hq hj h1
    obtain ⟨g3, g4⟩ := F.ring j (List.mem_of_getElem? hq) r hj h1
    have hlt : width c k (L.take q) < width c k L := by
      have h3 := width_le k L (q+1)
      rw [width_take k hq, wide_jump k hj hr] at h3
      omega
    have g5 := H.even _ hlt s runs g1
    refine ⟨_, g1, ?_⟩
    rw [h2]
    have g6 := K.ring (S j) g3 g4 runs.sum (by rw [← g2]; exact g5)
    rw [← g2] at g6
    refine if_congr ?_ rfl rfl
    unfold Counts
    dsimp only
    rw [Nat.cast_max, g6]
  cases r with
  | bridge a ε =>
    obtain ⟨s, n, g1, g2⟩ := H.bridge q j a ε hq hj
    have g3 := K.bridge j a ε hj
    refine ⟨_, g1, ?_⟩
    rw [← g2, Int.cast_natCast] at g3
    simp only [gain, hj]
    refine if_congr ?_ rfl rfl
    unfold Counts
    dsimp only
    rw [g3]; simp
  | face a ε => exact ring rfl (by simp only [gain, hj])
  | chunk a ε t u => exact ring rfl (by simp only [gain, hj])
  | _ => cases hr

/-- One piece more. -/
theorem cnt_step (H : Show c k Q L S w) (K : Near c k Q θ N Br Ri) (F : Fair c L S) (f : Bool) {q j : ℕ} (hq : L[q]? = some j) :
    cnt w f θ (width c k (L.take (q+1))) = cnt w f θ (width c k (L.take q)) + gain c N Br Ri S f j := by
  obtain ⟨r, hj, hr⟩ := F.kind j (List.mem_of_getElem? hq)
  rw [width_take k hq]
  rcases hr with hr | hr
  · have hw := H.sweep q j r hq hj hr
    obtain ⟨V, hV⟩ : ∃ V, V = (w.drop (width c k (L.take q))).take (durOf c k j) := ⟨_, rfl⟩
    rw [← hV] at hw
    have hD : 0 ≤ Q ^ (3/4 : ℝ) := Real.rpow_nonneg H.pos.le _
    have hle := width_le k L (q+1)
    rw [width_take k hq, wide_sweep k hj hr] at hle
    have h1 := count_between (V := V) (f := f) K.pos hD fun e he s runs h2 => by
      rw [hV] at he
      obtain ⟨t, h3, h4⟩ := List.getElem_of_mem he
      rw [List.length_take] at h3
      rw [List.getElem_take, List.getElem_drop] at h4
      refine H.even (width c k (L.take q) + t) (by omega) s runs ?_
      rw [← h2, ← h4, List.getElem?_eq_getElem]
    rw [hw] at h1
    have h5 := K.word _ (rank_sweep hj hr) f
    rw [h5.1, h5.2] at h1
    have h6 : gain c N Br Ri S f j = N (sweepRank (requests c) j) f := by
      cases r <;> simp_all [gain, MosaicRequest.isSweep]
    rw [wide_sweep k hj hr, cnt, List.take_add, List.countP_append, ← hV, h6]
    exact congrArg _ (le_antisymm h1.2 h1.1)
  · obtain ⟨s, h1, h2⟩ := jump_step H K F f hq hj hr
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
    rw [wide_jump k hj hr, cnt, List.take_succ_eq_append_getElem h3, List.countP_append, h2, h4]
    by_cases hc : Counts s f θ <;> simp [hc, cnt]

theorem cnt_same (H : Show c k Q L S w) (K : Near c k Q θ N Br Ri) (H' : Show c k' Q' L S w') (K' : Near c k' Q' θ' N Br Ri) (F : Fair c L S)
    (f : Bool) : ∀ q ≤ L.length, cnt w f θ (width c k (L.take q)) = cnt w' f θ' (width c k' (L.take q)) := by
  intro q
  induction q with
  | zero => simp [cnt, width]
  | succ q ih =>
    intro hq
    have h := List.getElem?_eq_getElem (l := L) (i := q) hq
    rw [cnt_step H K F f h, cnt_step H' K' F f h, ih (by omega)]

/-- **Corresponding jumps have the same rank.** -/
theorem rank_same (H : Show c k Q L S w) (K : Near c k Q θ N Br Ri) (H' : Show c k' Q' L S w') (K' : Near c k' Q' θ' N Br Ri) (F : Fair c L S)
    {f : Bool} {q j rank : ℕ} {r} (hq : L[q]? = some j) (hj : (requests c)[j]? = some r) (hr : r.isJump = true)
    (h : (jumps w f θ)[rank]? = some (width c k (L.take q))) : (jumps w' f θ')[rank]? = some (width c k' (L.take q)) := by
  obtain ⟨⟨s, h1, h2⟩, h3⟩ := jumps_iff.1 h
  obtain ⟨s₁, g1, g2⟩ := jump_step H K F f hq hj hr
  obtain ⟨s', g3, g4⟩ := jump_step H' K' F f hq hj hr
  rw [h1, Option.some.injEq] at g1
  subst g1
  rw [ite_eq_left h2] at g2
  refine jumps_iff.2 ⟨⟨s', g3, ?_⟩, ?_⟩
  · by_contra hn
    rw [ite_eq_right hn, g2] at g4
    exact one_ne_zero g4
  · rw [← cnt_same H K H' K' F f q (List.getElem?_eq_some_iff.1 hq).1.le]; exact h3

end CriticalFK.P2091
