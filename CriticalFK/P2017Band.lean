import CriticalFK.P2017Low

/-! P2017. The places which a caller may take are an interval of its rim; its distances to the two ends of the rim, one generation after the other. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2017
open I01 S03 S08 P965 P873 P1893 P1920 P1649 P1988
open P1986 (Run Comb RR ins Outside Move)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P1514 (birthStep)

/-- The allowed places are the interval from u to the length of the rim minus v. -/
def SlackAt (x : PalmSample) (n : S12.Address) (u v : ℤ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ ∀ p : ℕ, (p : ℤ) < rimLen x n → (Band x n p ↔ u ≤ p ∧ (p : ℤ) < rimLen x n - v)

section one
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n : S12.Address} {s : ℕ}

theorem slack_fresh (D : Draft c P m x) (hn : n ∈ callers c) (hf : poolBirth x n = n) : SlackAt x n 0 0 := by
  refine ⟨le_rfl, le_rfl, fun p hp => ?_⟩
  obtain ⟨v, hv⟩ := P1988.rim_ex hp
  exact iff_of_true ⟨v, hv, elig_fresh D hn hf p v hv⟩ ⟨by omega, by omega⟩

/-- The place of the target of a reader is allowed. -/
theorem target_band (H : Alive x n) {R T S : ℕ} (F : Start x n R T S) : Band x n T := by
  obtain ⟨⟨d, hd⟩, h0⟩ := H
  have ht : (d.target x.2.1).isSome := by
    by_contra hn
    have : d.target x.2.1 = none := by simpa using hn
    rw [mosaicTrace, hd] at h0
    simp only [Option.map_some, Option.getD_some, callerTrace, this] at h0
    simp at h0
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
  have h1 := (P656.target_spec ht).1
  have h2 := target_isT ⟨⟨d, hd⟩, h0⟩ hd ht
  exact ⟨t, (F.tgt t).1 h2, d, hd, h1⟩

/-- **From the parent to a child which inherits.** -/
theorem slack_child (D : Draft c P m x) (hs : child n s ∈ callers c) (hf : poolBirth x (child n s) ≠ child n s) {u v : ℤ} (H : SlackAt x n u v)
    (h0 : poolBirth x n ≠ n → sourceAt x n = 0) (h1 : poolBirth x n = n → u = 0 ∧ v = 0)
    {e} {σ : F14.Side} {k : ℕ} (he : (mosaicTrace x n)[birthStep x n s]? = some e) (hst : e.step = .bridge σ k) :
    SlackAt x (child n s) (if σ = .left then max ((sideLen x n (birthStep x n s) σ : ℤ) - P965.low x n 0 (birthStep x n s) σ)
        (u + sideLen x n (birthStep x n s) σ - sideLen x n 0 .left - 1) else 0)
      (if σ = .left then 0 else max ((sideLen x n (birthStep x n s) σ : ℤ) - P965.low x n 0 (birthStep x n s) σ)
        (sideLen x n (birthStep x n s) σ - sideLen x n 0 .right + v)) := by
  have al := reader_alive D (P1981.kid_reads D hs)
  obtain ⟨R, T, S, F⟩ := start_of al caller_valid
  obtain ⟨d, hd⟩ := P1981.caller D hs
  obtain ⟨e', h1', -, -, h4⟩ := child_rel al ⟨d, hd⟩
  cases he.symm.trans h1'
  obtain ⟨h5, -, h6, -⟩ := h4 σ k hst
  have hk : rimLen x (child n s) = k := by simp [rimLen, hd, h6 d hd]
  have l1 : P965.low x n 0 (birthStep x n s) σ ≤ sideLen x n (birthStep x n s) σ := P1649.low_le (Nat.zero_le _) le_rfl σ
  have l2 : P965.low x n 0 (birthStep x n s) σ ≤ sideLen x n 0 σ := P1649.low_le le_rfl (Nat.zero_le _) σ
  obtain ⟨H1, H2, H3⟩ := H
  have hT := F.hT; have hL := F.len; have cyc := F.cyc; have hS := F.hS
  have tb := (H3 T (by rw [F.rim_eq]; exact_mod_cast hT)).1 (target_band al F)
  rw [F.rim_eq] at tb
  refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, fun p hp => ?_⟩
  rw [hk] at hp ⊢
  have hp : p < k := by exact_mod_cast hp
  obtain ⟨g, -, g1, g2, g3⟩ := band_child D hs hf F he hst hp
  rw [g3]
  set q := (if σ = .left then (T + R - 1 - g) % R else (T + 1 + g) % R) with hq
  have hqR : q < R := by rw [hq]; split_ifs <;> exact Nat.mod_lt _ (by omega)
  rw [H3 q (by rw [F.rim_eq]; exact_mod_cast hqR), F.rim_eq]
  by_cases hb : poolBirth x n = n
  · obtain ⟨rfl, rfl⟩ := h1 hb
    cases σ with
    | left => simp only [ite_true]; have := g1 rfl; constructor <;> intro <;> omega
    | right => simp only [reduceCtorEq, ite_false]; have := g2 rfl; constructor <;> intro <;> omega
  · have hS0 := h0 hb
    rw [F.src_eq] at hS0
    by_cases hl : g < P965.low x n 0 (birthStep x n s) σ
    swap
    · refine iff_of_false (fun h => hl h.1) fun h => ?_
      cases σ with
      | left => simp only [ite_true] at h; have := g1 rfl; omega
      | right => simp only [reduceCtorEq, ite_false] at h; have := g2 rfl; omega
    cases σ with
    | left =>
      have : q = T - 1 - g := by
        rw [hq]; simp only [ite_true]
        rw [show T + R - 1 - g = (T - 1 - g) + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [ite_true]; have := g1 rfl; constructor <;> intro <;> omega
    | right =>
      have : q = T + 1 + g := by
        rw [hq]; simp only [reduceCtorEq, ite_false]
        rw [Nat.mod_eq_of_lt (by omega)]
      simp only [reduceCtorEq, ite_false]; have := g2 rfl; constructor <;> intro <;> omega

/-- A caller which inherits may take something, or its active slot. -/
theorem elig_ex (D : Draft c P m x) (hs : child n s ∈ callers c) (hf : poolBirth x (child n s) ≠ child n s) : ∃ v, Elig x (child n s) v := by
  obtain ⟨d, hd⟩ := P1981.caller D hs
  have hfr : d.fresh = false := by
    cases h : d.fresh with
    | false => rfl
    | true => exact absurd ((P1921.fresh_iff (P1986.st' D) hs hd).1 h) hf
  obtain ⟨d', l, e, -, -, -, h3⟩ := P1920.child_some (P1986.whole' D) hs (P1596.child_ne n s).1 (P1596.child_ne n s).2
  cases hd.symm.trans h3
  unfold detachedCaller at hfr hd
  cases hst : e.step with
  | face => simp [hst, freshCaller] at hfr
  | bridge =>
    simp only [hst] at hfr hd
    split_ifs at hfr hd with h
    · simp [freshCaller] at hfr
    · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨t, _, hd, ht⟩

/-- A caller which inherits leaves its parent at a bridge. -/
theorem by_bridge (D : Draft c P m x) (hs : child n s ∈ callers c) (hf : poolBirth x (child n s) ≠ child n s) {i r}
    (K : P1981.Kid c P m x n s i r) : ∃ n' ε, r = .bridge n' ε := by
  obtain ⟨-, e', σ, k, h1, h2, -⟩ := elig_child D hs hf
  obtain ⟨z, e, h3, h4⟩ := K.born
  have h5 := h3.1.2
  rw [show requestStep x P (mosaicRequests c.key.requests) m n (.beforeJump i) = birthStep x n s from K.step] at h5
  cases h1.symm.trans h5
  refine P1986.not_up K.jump ?_
  cases hu : P1923.isUp r with
  | false => rfl
  | true =>
    simp only [hu, ite_true] at h4
    obtain ⟨σ', runs, h4⟩ := h4
    rw [h2] at h4; cases h4

theorem ins_child (D : Draft c P m x) (hs : child n s ∈ callers c) (hf : poolBirth x (child n s) ≠ child n s) :
    ins c P m x (child n s) = ins c P m x n := by
  obtain ⟨h1, h2⟩ := P1596.child_ne n s
  obtain ⟨i, r, B⟩ := P1986.by_ex D hs h1 h2
  obtain ⟨n', ε, rfl⟩ := by_bridge D hs hf (P1981.kid_by D hs ⟨B.get, B.jump, B.addr, B.step⟩)
  rw [P1986.ins_bridge h1 h2 B, P1596.child_drop]
end one

end CriticalFK.P2017
