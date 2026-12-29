import CriticalFK.P1988Elig

/-! P1988: finitely many readings cut out the slots which a caller may still take. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P965 P873 P1893 P1920 P1649
open P1302 (callers childStep readsTarget)
open P1514 (birthStep)

/-- Lower bounds U and upper bounds V of the places of the slots which may still be taken. -/
def Cuts (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (a : S12.Address) (U V : List (ℕ → ℤ)) : Prop :=
  (∀ r ∈ U, Seen c Q M X a r) ∧ (∀ r ∈ V, Seen c Q M X a r) ∧ ∀ᶠ j in atTop, ∀ p : ℕ, (p : ℤ) < P965.rimLen (X j) a →
    (Band (X j) a p ↔ (∀ r ∈ U, r j ≤ p) ∧ ∀ r ∈ V, p < r j)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address}

theorem rim_ex {x : PalmSample} {a : S12.Address} {p : ℕ} (h : (p : ℤ) < P965.rimLen x a) : ∃ v, Rim x a p v := by
  unfold P965.rimLen at h
  cases hc : mosaicCaller x a with
  | none => rw [hc] at h; simp at h; omega
  | some c =>
    rw [hc] at h
    simp only [Option.map_some, Option.getD_some] at h
    exact ⟨_, c, hc, List.getElem?_eq_getElem (by exact_mod_cast h)⟩

theorem rim_lt {x : PalmSample} {a : S12.Address} {p v : ℕ} (h : Rim x a p v) : (p : ℤ) < P965.rimLen x a := by
  obtain ⟨c, hc, h⟩ := h
  have := (List.getElem?_eq_some_iff.1 h).1
  simp only [P965.rimLen, hc, Option.map_some, Option.getD_some]; exact_mod_cast this

variable (E : Firm c Q M X)
include E

theorem cuts_fresh (hn : n ∈ callers c) (hf : poolBirth (X 0) n = n) : Cuts c Q M X n [] [] := by
  refine ⟨by simp, by simp, .of_forall fun j p hp => ?_⟩
  obtain ⟨v, hv⟩ := rim_ex hp
  have hf' : poolBirth (X j) n = n := by rw [(E.alike 0 j).birth _ hn]; exact hf
  simp only [List.not_mem_nil, false_imp_iff, implies_true, and_self, iff_true]
  exact ⟨v, hv, elig_fresh (E.draft j).2 hn hf' p v hv⟩

/-- **One generation.** -/
theorem cuts_child {s : ℕ} (hs : child n s ∈ callers c) (hf : poolBirth (X 0) (child n s) ≠ child n s) {U V : List (ℕ → ℤ)}
    (H : Cuts c Q M X n U V) (h0 : poolBirth (X 0) n ≠ n → ∀ j, sourceAt (X j) n = 0) (h1 : poolBirth (X 0) n = n → U = [] ∧ V = []) :
    ∃ U' V', Cuts c Q M X (child n s) U' V' := by
  obtain ⟨i, r, σ, K, B⟩ := bridge_at E hs hf
  have hn := P1981.kid_reads (E.draft 0).2 hs
  obtain ⟨HU, HV, HE⟩ := H
  have cb : IsCut c.key.requests n (.beforeJump i) := .before (K 0).get (K 0).addr (K 0).jump
  have ca : IsCut c.key.requests n (.afterJump i) := .after (K 0).get (K 0).addr (K 0).jump
  have up : ∀ {y}, Seen c Q M X n y → Seen c Q M X (child n s) y := fun h =>
    h.up (B.mono fun j ⟨z, e, k, h1, h2, h3, h4, h5⟩ => ⟨z, e, σ, k, h1, h3⟩)
  have sT := seen_target E hn
  have sL : Seen c Q M X n fun j => (P965.low (X j) n (stp c (Q j) (M j) (X j) n .start) (stp c (Q j) (M j) (X j) n (.beforeJump i)) σ : ℤ) := .low σ hn .start cb
  have sB := seen_len (Q := Q) (M := M) (X := X) hn cb σ
  have sA := seen_len (Q := Q) (M := M) (X := X) hn ca σ
  have hf' : ∀ j, poolBirth (X j) (child n s) ≠ child n s := fun j => by rw [(E.alike 0 j).birth _ hs]; exact hf
  -- one stage
  have key : ∀ᶠ j in atTop, ∀ p : ℕ, (p : ℤ) < P965.rimLen (X j) (child n s) → ∃ g : ℕ,
      (σ = .left → (g : ℤ) + p + 1 = sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) σ) ∧
      (σ = .right → (g : ℤ) = sideLen (X j) n (stp c (Q j) (M j) (X j) n (.afterJump i)) σ + 2 + p) ∧
      (Band (X j) (child n s) p ↔ (g : ℤ) < P965.low (X j) n (stp c (Q j) (M j) (X j) n .start) (stp c (Q j) (M j) (X j) n (.beforeJump i)) σ ∧
        (∀ r ∈ U, r j ≤ (if σ = .left then targetAt (X j) n - 1 - g else targetAt (X j) n + 1 + g)) ∧
        ∀ r ∈ V, (if σ = .left then targetAt (X j) n - 1 - g else targetAt (X j) n + 1 + g) < r j) := by
    filter_upwards [B, HE] with j ⟨z, e, k, b1, b2, b3, b4, b5⟩ HE p hp
    obtain ⟨H, R, T, S, F⟩ := firm_start E hn j
    have D := (E.draft j).2
    have hpk : p < k := by omega
    obtain ⟨g, -, g1, g2, g3⟩ := band_child D hs (hf' j) F b2 b3 hpk
    obtain ⟨e', h1', -, -, h6⟩ := child_rel H (caller_ex D hs)
    cases b2.symm.trans h1'
    obtain ⟨h7, h8, -⟩ := h6 σ k b3
    have e0 : stp c (Q j) (M j) (X j) n .start = 0 := rfl
    have e1 : stp c (Q j) (M j) (X j) n (.beforeJump i) = birthStep (X j) n s := (K j).step
    rw [e0, e1, b4, h8]
    refine ⟨g, fun h => ?_, fun h => ?_, ?_⟩
    · subst h; exact_mod_cast g1 rfl
    · subst h; have := g2 rfl; push_cast [show k + 2 ≤ sideLen (X j) n (birthStep (X j) n s) .right from h7]; omega
    rw [g3]
    have hlow : (g : ℤ) < P965.low (X j) n 0 (birthStep (X j) n s) σ ↔ g < P965.low (X j) n 0 (birthStep (X j) n s) σ := by exact_mod_cast Iff.rfl
    rw [hlow]
    refine and_congr_right fun hl => ?_
    have hl0 : g < sideLen (X j) n 0 σ := lt_of_lt_of_le hl (low_le le_rfl (Nat.zero_le _) σ)
    have hR : 0 < R := by have := F.hT; omega
    set q := (if σ = .left then (T + R - 1 - g) % R else (T + 1 + g) % R) with hq
    have hqR : q < R := by rw [hq]; split_ifs <;> exact Nat.mod_lt _ hR
    rw [HE q (by rw [F.rim_eq]; exact_mod_cast hqR)]
    by_cases hb : poolBirth (X 0) n = n
    · obtain ⟨rfl, rfl⟩ := h1 hb
      simp
    · have hS := h0 hb j
      rw [F.src_eq] at hS
      have hS : S = 0 := by exact_mod_cast hS
      have h9 := F.len; have h10 := F.cyc; have h11 := F.hT
      have : (q : ℤ) = if σ = .left then targetAt (X j) n - 1 - g else targetAt (X j) n + 1 + g := by
        rw [F.tgt_eq, hq]
        cases σ with
        | left =>
          simp only [ite_true]
          rw [show T + R - 1 - g = (T - 1 - g) + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        | right =>
          simp only [reduceCtorEq, ite_false]
          rw [Nat.mod_eq_of_lt (by omega)]
          push_cast; ring
      rw [this]
  cases σ with
  | left =>
    refine ⟨(fun j => (sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) .left : ℤ) -
        P965.low (X j) n (stp c (Q j) (M j) (X j) n .start) (stp c (Q j) (M j) (X j) n (.beforeJump i)) .left) ::
        U.map fun r j => r j - targetAt (X j) n + sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) .left,
      V.map fun r j => r j - targetAt (X j) n + sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) .left, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact up (sB.sub sL)
      · obtain ⟨r, hr0, rfl⟩ := List.mem_map.1 hr
        exact up (seen_plus ((HU r hr0).sub sT) sB)
    · intro r hr
      obtain ⟨r, hr0, rfl⟩ := List.mem_map.1 hr
      exact up (seen_plus ((HV r hr0).sub sT) sB)
    · filter_upwards [key] with j key p hp
      obtain ⟨g, g1, -, g3⟩ := key p hp
      have g1 := g1 rfl
      rw [g3]
      simp only [ite_true, List.forall_mem_cons, List.forall_mem_map, and_assoc]
      refine and_congr (by constructor <;> intro <;> omega) (and_congr (forall₂_congr fun r _ => ?_) (forall₂_congr fun r _ => ?_)) <;>
        constructor <;> intro <;> omega
  | right =>
    refine ⟨U.map fun r j => r j - targetAt (X j) n - sideLen (X j) n (stp c (Q j) (M j) (X j) n (.afterJump i)) .right + (-3),
      (fun j => (P965.low (X j) n (stp c (Q j) (M j) (X j) n .start) (stp c (Q j) (M j) (X j) n (.beforeJump i)) .right : ℤ) -
        sideLen (X j) n (stp c (Q j) (M j) (X j) n (.afterJump i)) .right + (-2)) ::
      V.map fun r j => r j - targetAt (X j) n - sideLen (X j) n (stp c (Q j) (M j) (X j) n (.afterJump i)) .right + (-3), ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨r, hr0, rfl⟩ := List.mem_map.1 hr
      exact up (seen_add (((HU r hr0).sub sT).sub sA) _)
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact up (seen_add (sL.sub sA) _)
      · obtain ⟨r, hr0, rfl⟩ := List.mem_map.1 hr
        exact up (seen_add (((HV r hr0).sub sT).sub sA) _)
    · filter_upwards [key] with j key p hp
      obtain ⟨g, -, g1, g3⟩ := key p hp
      have g1 := g1 rfl
      rw [g3]
      simp only [reduceCtorEq, ite_false, List.forall_mem_cons, List.forall_mem_map]
      rw [and_left_comm]
      refine and_congr (forall₂_congr fun r _ => ?_) (and_congr (by constructor <;> intro <;> omega) (forall₂_congr fun r _ => ?_)) <;>
        constructor <;> intro <;> omega

/-- **The slots which a caller may still take, by finitely many readings.** -/
theorem cuts_all : ∀ (k : ℕ) (a : S12.Address), a.length = k → a ∈ callers c → ∃ U V, Cuts c Q M X a U V ∧
    (poolBirth (X 0) a ≠ a → ∀ j, sourceAt (X j) a = 0) ∧ (poolBirth (X 0) a = a → U = [] ∧ V = []) := by
  intro k
  induction k with
  | zero =>
    intro a h ha
    obtain rfl := List.eq_nil_of_length_eq_zero h
    have hf : poolBirth (X 0) [] = [] := by
      by_contra hf
      exact (birth_parent (E.draft 0).2 ha hf).1 rfl
    exact ⟨[], [], cuts_fresh E ha hf, fun h => absurd hf h, fun _ => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    intro a h ha
    by_cases hf : poolBirth (X 0) a = a
    · exact ⟨[], [], cuts_fresh E ha hf, fun h => absurd hf h, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨p1, p2, -⟩ := birth_parent (E.draft 0).2 ha hf
    obtain ⟨s, hs⟩ := P1596.child_of p1 p2
    obtain ⟨U, V, h1, h2, h3⟩ := ih a.dropLast (by rw [List.length_dropLast]; omega) (P1596.drop_mem ha p1 p2)
    rw [hs] at ha hf ⊢
    obtain ⟨U', V', h4⟩ := cuts_child E ha hf h1 h2 h3
    refine ⟨U', V', h4, fun _ j => ?_, fun h => absurd h hf⟩
    exact (elig_child (E.draft j).2 ha (by rw [(E.alike 0 j).birth _ ha]; exact hf)).1

end CriticalFK.P1988
