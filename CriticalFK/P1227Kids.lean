import CriticalFK.P1227Fibre

/-! P1227: the numbers of a child, read back: they are the numbers which its fan needs (`Reads`) and which `P909.Sub` asks for. -/
noncomputable section
open Set
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P909 P652

/-- The numbers of a child with the rim `c`: `x` the list of the root, `M` the numbers below the child, `U` a spare list. -/
def kidMarks (c : Coord) (x : ℕ → ℝ) (M : P660.Marks) (U : ℕ → ℝ) : P660.Marks := g2 c (M, keep c x U)

theorem kidMarks_below (c : Coord) (x : ℕ → ℝ) (M : P660.Marks) (U : ℕ → ℝ) {b : List ℕ} (hb : b ≠ []) : kidMarks c x M U b = M b := by
  unfold kidMarks g2; split_ifs
  · exact Function.update_of_ne hb _ _
  · rfl

theorem kidMarks_zero (c : Coord) (x : ℕ → ℝ) (M : P660.Marks) (U : ℕ → ℝ) : kidMarks c x M U [] 0 = M [] 0 := by
  unfold kidMarks g2; split_ifs
  · simp [row, front]
  · rfl

theorem kidMarks_fresh {c : Coord} (hc : c.1 ≠ []) (x : ℕ → ℝ) (M : P660.Marks) (U : ℕ → ℝ) : kidMarks c x M U = M := by
  unfold kidMarks g2; rw [ite_eq_right hc]

theorem kidMarks_kept {c : Coord} (hc : c.1 = []) (x : ℕ → ℝ) (M : P660.Marks) (U : ℕ → ℝ) (k : ℕ) : kidMarks c x M U [] (k + 1) = keep c x U k := by
  unfold kidMarks g2; rw [ite_eq_left hc]; simp [row, front]

section keep
variable {c : Coord} (hr : 0 < c.2.2.2.2) (h0 : 0 ≤ c.2.1) (h1 : c.2.1 < c.2.2.1) (h2 : c.2.2.1 ≤ 1) {x U : ℕ → ℝ} (hx : Dense' x)
include hr h0 h1 h2 hx

theorem keep_in (k : ℕ) : keep c x U k ∈ Ioo (ownC c c.2.1) (ownC c c.2.2.1) ↔ U k ∈ Ioo (ownC c c.2.1) (ownC c c.2.2.1) := by
  unfold keep
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    have hi := hx.infinite h0 h1 h2
    rw [slot_eq hi]
    have h3 := Nat.nth_mem_of_infinite hi (cnt (fun j => U j ∈ Ioo (ownC c c.2.1) (ownC c c.2.2.1)) k)
    exact ⟨(ownC_lt hr).2 h3.1, (ownC_lt hr).2 h3.2⟩
  · exact ⟨fun h' => absurd h' h, fun h' => absurd h' h⟩

omit hr in
theorem keep_at (hU : {k | U k ∈ Ioo (ownC c c.2.1) (ownC c c.2.2.1)}.Infinite) (n : ℕ) :
    keep c x U (Nat.nth (fun k => U k ∈ Ioo (ownC c c.2.1) (ownC c c.2.2.1)) n) = ownC c (x (Nat.nth (fun j => x j ∈ Ioo c.2.1 c.2.2.1) n)) := by
  have h3 := Nat.nth_mem_of_infinite hU n
  unfold keep
  rw [ite_eq_left h3, cnt_nth hU, slot_eq (hx.infinite h0 h1 h2)]

/-- The first entry of a smaller window. -/
theorem keep_lead (hU : {k | U k ∈ Ioo (ownC c c.2.1) (ownC c c.2.2.1)}.Infinite) {lo hi : ℝ} (g0 : c.2.1 ≤ lo) (g1 : lo < hi) (g2 : hi ≤ c.2.2.1) :
    keep c x U (lead (ownC c lo) (ownC c hi) (keep c x U)) = ownC c (x (lead lo hi x)) := by
  have hp := hx.infinite h0 h1 h2
  set p : ℕ → Prop := fun j => x j ∈ Ioo c.2.1 c.2.2.1
  set q : ℕ → Prop := fun k => U k ∈ Ioo (ownC c c.2.1) (ownC c c.2.2.1)
  have hn : {n | x n ∈ Ioo lo hi}.Nonempty := hx lo hi (h0.trans g0) g1 (g2.trans h2)
  have ha : x (lead lo hi x) ∈ Ioo lo hi := Nat.sInf_mem hn
  have hpa : p (lead lo hi x) := ⟨g0.trans_lt ha.1, ha.2.trans_le g2⟩
  obtain ⟨n, hna⟩ : ∃ n, Nat.nth p n = lead lo hi x := ⟨_, nth_cnt hpa⟩
  have hb : keep c x U (Nat.nth q n) = ownC c (x (lead lo hi x)) := by rw [keep_at h0 h1 h2 hx hU n, ← hna]
  have hbi : keep c x U (Nat.nth q n) ∈ Ioo (ownC c lo) (ownC c hi) := by rw [hb]; exact ⟨(ownC_lt hr).2 ha.1, (ownC_lt hr).2 ha.2⟩
  have hl : lead (ownC c lo) (ownC c hi) (keep c x U) = Nat.nth q n := by
    refine le_antisymm (Nat.sInf_le hbi) (le_csInf ⟨_, hbi⟩ fun k hk => not_lt.1 fun hlt => ?_)
    have hk' : keep c x U k ∈ Ioo (ownC c lo) (ownC c hi) := hk
    have hmono : ∀ {s t : ℝ}, s ≤ t → ownC c s ≤ ownC c t := fun h => not_lt.1 fun h' => absurd ((ownC_lt hr).1 h') (not_lt.2 h)
    have hqk : q k := (keep_in hr h0 h1 h2 hx k).1 ⟨(hmono g0).trans_lt hk'.1, hk'.2.trans_le (hmono g2)⟩
    have hkn : Nat.nth q (cnt q k) = k := nth_cnt hqk
    have hlt' : cnt q k < n := by
      rw [← hkn] at hlt; exact (Nat.nth_lt_nth hU).1 hlt
    rw [← hkn, keep_at h0 h1 h2 hx hU] at hk'
    have h3 : x (Nat.nth p (cnt q k)) ∈ Ioo lo hi := ⟨(ownC_lt hr).1 hk'.1, (ownC_lt hr).1 hk'.2⟩
    have h4 : Nat.nth p (cnt q k) < lead lo hi x := by rw [← hna]; exact (Nat.nth_lt_nth hp).2 hlt'
    exact Nat.notMem_of_lt_sInf h4 h3
  rw [hl, hb]

end keep

theorem aim_lead (lo hi : ℝ) (q : ℝ × ℝ) (m : P660.Marks) :
    aim ([], lo, hi, q) m = m [] (lead lo hi (fun k => m [] (k + 1)) + 1) := by
  unfold aim lead
  rw [sInf_eq]
  rfl

/-- **The child reads the numbers of the parent.** -/
theorem kid_reads {c : ℕ → Coord} {lo hi u : ℝ} (hc : Board c lo hi u) (i : ℕ) (m : P660.Marks) {U : ℕ → ℝ}
    (hx : Dense' fun k => m [] (k + 1)) (hU : Dense' U) : Reads i (c i) m (kidMarks (c i) (fun k => m [] (k + 1)) (fun b => m (i :: b)) U) where
  below b hb k := by rw [kidMarks_below _ _ _ _ hb]
  fresh h k := by rw [kidMarks_fresh h]
  kept h lo' hi' g0 g1 g2 q q' := by
    obtain ⟨k0, k1, k2⟩ := kid_valid hc i h
    rw [aim_lead, aim_lead]
    simp only [kidMarks_kept h]
    exact keep_lead (hc.rate i h) (hc.pos i h) (hc.lt i h) (hc.le i h) hx (hU.infinite k0 k1 k2) g0 g1 g2

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- **The child is a sample below the parent.** -/
theorem kid_sub (Φ : FanSpace T Z) (z : Z) (i : ℕ) {lo hi u : ℝ} (hc : Board (kid Φ.start (Φ.path z [])) lo hi u) {U : ℕ → ℝ}
    (hx : Dense' fun k => Φ.marks z [] (k + 1)) (hU : Dense' U) :
    Sub Φ z i (fun b => Φ.node z (i :: b), kidMarks (kid Φ.start (Φ.path z []) i) (fun k => Φ.marks z [] (k + 1)) (fun b => Φ.marks z (i :: b)) U) := by
  refine ⟨fun b => rfl, fun b hb k => ?_, ?_, fun h k => ?_, fun h => ?_⟩
  · change _ = kidMarks _ _ _ _ b k; rw [kidMarks_below _ _ _ _ hb]
  · change _ = kidMarks _ _ _ _ [] 0; rw [kidMarks_zero]
  · change _ = kidMarks _ _ _ _ [] k; rw [kidMarks_fresh h]
  · have h' : (P909.kid Φ.start (Φ.path z []) i).1 = [] := h
    obtain ⟨k0, k1, k2⟩ := kid_valid hc i h'
    have hr := hc.rate i h'
    have hp := hx.infinite (hc.pos i h') (hc.lt i h') (hc.le i h')
    have hU' := hU.infinite k0 k1 k2
    have e : (fun j => kidMarks (P909.kid Φ.start (Φ.path z []) i) (fun k => Φ.marks z [] (k + 1)) (fun b => Φ.marks z (i :: b)) U [] (j + 1) ∈
        Ioo (ownC (P909.kid Φ.start (Φ.path z []) i) (P909.kid Φ.start (Φ.path z []) i).2.1) (ownC (P909.kid Φ.start (Φ.path z []) i) (P909.kid Φ.start (Φ.path z []) i).2.2.1)) =
        fun j => U j ∈ Ioo (ownC (P909.kid Φ.start (Φ.path z []) i) (P909.kid Φ.start (Φ.path z []) i).2.1) (ownC (P909.kid Φ.start (Φ.path z []) i) (P909.kid Φ.start (Φ.path z []) i).2.2.1) := by
      funext j; rw [kidMarks_kept h']; exact propext (keep_in hr (hc.pos i h') (hc.lt i h') (hc.le i h') hx j)
    have h3 : {j | (fun j => kidMarks (P909.kid Φ.start (Φ.path z []) i) (fun k => Φ.marks z [] (k + 1)) (fun b => Φ.marks z (i :: b)) U [] (j + 1) ∈
        Ioo (ownC (P909.kid Φ.start (Φ.path z []) i) (P909.kid Φ.start (Φ.path z []) i).2.1) (ownC (P909.kid Φ.start (Φ.path z []) i) (P909.kid Φ.start (Φ.path z []) i).2.2.1)) j}.Infinite := by
      rw [e]; exact hU'
    have h4 : ∀ n, ownC (P909.kid Φ.start (Φ.path z []) i) (Φ.marks z [] (Nat.nth (fun j => Φ.marks z [] (j + 1) ∈ Ioo (P909.kid Φ.start (Φ.path z []) i).2.1 (P909.kid Φ.start (Φ.path z []) i).2.2.1) n + 1)) =
        kidMarks (P909.kid Φ.start (Φ.path z []) i) (fun k => Φ.marks z [] (k + 1)) (fun b => Φ.marks z (i :: b)) U []
          (Nat.nth (fun j => kidMarks (P909.kid Φ.start (Φ.path z []) i) (fun k => Φ.marks z [] (k + 1)) (fun b => Φ.marks z (i :: b)) U [] (j + 1) ∈
            Ioo (ownC (P909.kid Φ.start (Φ.path z []) i) (P909.kid Φ.start (Φ.path z []) i).2.1) (ownC (P909.kid Φ.start (Φ.path z []) i) (P909.kid Φ.start (Φ.path z []) i).2.2.1)) n + 1) := fun n => by
      rw [e, kidMarks_kept h', keep_at (hc.pos i h') (hc.lt i h') (hc.le i h') hx hU' n]
    exact ⟨hp, h3, h4⟩

end CriticalFK.P1227
#print axioms CriticalFK.P1227.kid_sub
#print axioms CriticalFK.P1227.kid_reads
