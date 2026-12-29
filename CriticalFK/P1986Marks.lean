import CriticalFK.P1986Rim
import CriticalFK.P1923Birth
import CriticalFK.P1649Loc

/-! P1986. The marks of the readers on one chart: source and target, the target in the rim of the birth, different readers with one birth have
different targets, and the place of a slot which passes to the child of a bridge. -/
noncomputable section
open Set
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1649 hiding stp
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut BornAt jumpAt rimLen sideLen sourceAt targetAt)
open P865 (Under)
open P873 (child)
open P1514 (birthStep)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b n : S12.Address}

/-- The slot which the caller a aims at. -/
def Tgt (x : PalmSample) (a : S12.Address) (v : ℕ) : Prop := ∃ d, mosaicCaller x a = some d ∧ d.target x.2.1 = some v

theorem reads_mem (hr : readsTarget c a) : a ∈ callers c := P1923.reads_mem hr

theorem reads_occurs (hr : readsTarget c a) : P865.Occurs (requests c) a := by
  obtain ⟨q, h1, rfl, -, h2⟩ := hr
  exact ⟨q, h1, fun ⟨t, u, h⟩ => h2 t u h, .refl⟩

theorem reads_alive (h : Draft c P m x) (hr : readsTarget c a) : Alive x a := by
  obtain ⟨d, hd, h1⟩ := P1923.read_caller (real' h) hr
  exact ⟨⟨d, hd⟩, List.length_pos_iff.2 h1⟩

theorem start_at (H : Alive x a) : ∃ R T S, Start x a R T S := start_of H caller_valid

/-- Source and target of a reader, and its two marks. -/
theorem reader_data (h : Draft c P m x) (hr : readsTarget c a) : ∃ v ι, Tgt x a v ∧ targetPoolIndex x a = some ι ∧ IsT x a 0 v ∧
    ∃ p, Rim x (poolBirth x a) p v ∧ (p : ℤ) = (birthMarkValue x (poolBirth x a, ι + 1) + sourceAt x (poolBirth x a)) % rimLen x (poolBirth x a) := by
  have hx := real' h
  have H := reads_alive h hr
  obtain ⟨d, hd, -⟩ := P1923.read_caller hx hr
  obtain ⟨ι, hι⟩ := P1923.index_some hx hr
  have hval := caller_valid d hd
  obtain ⟨t, ht⟩ : ∃ t, d.target x.2.1 = some t ∧ d.targetAt x.2.1 ι = some t := by
    unfold targetPoolIndex at hι
    rw [hd] at hι
    dsimp only at hι
    split_ifs at hι with h3
    have h4 := Option.some.inj hι
    obtain ⟨t, h5, -⟩ := Nat.find_spec h3
    refine ⟨t, ?_, by rw [← h4]; exact h5⟩
    unfold FanCaller.target
    rw [dite_eq_left h3]; exact h5
  obtain ⟨h1, h2⟩ := P656.target_spec ht.1
  have hm := hval.2.1 t h1
  refine ⟨t, ι, ⟨d, hd, ht.1⟩, hι, ?_, ?_⟩
  · obtain ⟨R, T, S, B⟩ := start_at H
    refine (B.tgt t).2 ⟨d, hd, ?_⟩
    have h3 : (T : ℤ) = d.disk.boundary.idxOf t := by rw [← B.tgt_eq]; simp [targetAt, hd, ht.1]
    rw [show T = d.disk.boundary.idxOf t by exact_mod_cast h3, List.getElem?_idxOf hm]
  · obtain ⟨-, D, e, g1, g2, g3⟩ := P1598.birth_data hx (reads_mem hr) hd
    have hval' := caller_valid _ g1
    have g4 := P1598.target_value hx (reads_mem hr) hd ι
    rw [ht.2, Option.map_some, Option.getD_some, g3] at g4
    have h5 : t ∈ (freshCaller x.2.1 D e).originalRim := by
      obtain ⟨i, -, h6⟩ := Option.bind_eq_some_iff.1 (show d.targetAt x.2.1 ι = some t from ht.2)
      rw [← g3]; exact List.mem_of_getElem? h6
    have h6 := List.getElem?_idxOf h5
    have h7 : (freshCaller x.2.1 D e).originalRim.idxOf t < D.boundary.length := by
      have := List.idxOf_lt_length_iff.2 h5
      simpa [freshCaller] using this
    have h8 : (freshCaller x.2.1 D e).originalRim = D.boundary.rotate (freshCaller x.2.1 D e).sourceIndex := rfl
    have h9 : D.boundary[((freshCaller x.2.1 D e).originalRim.idxOf t + (freshCaller x.2.1 D e).sourceIndex) % D.boundary.length]? = some t := by
      rw [← List.getElem?_rotate h7, ← h8]; exact h6
    refine ⟨_, ⟨_, g1, h9⟩, ?_⟩
    rw [← g4]
    have e1 : sourceAt x (poolBirth x a) = (freshCaller x.2.1 D e).sourceIndex := by simp [sourceAt, g1]
    have e2 : rimLen x (poolBirth x a) = D.boundary.length := by simp [rimLen, g1, freshCaller]
    rw [e1, e2]; push_cast; rfl

theorem source_mark (b : S12.Address) : birthMarkValue x (b, 0) = sourceAt x b := by
  unfold birthMarkValue sourceAt
  cases mosaicCaller x b <;> rfl

/-- A caller which inherits its list starts at the slot 0. -/
theorem source_zero (h : Draft c P m x) (ha : a ∈ callers c) (hb : poolBirth x a ≠ a) : sourceAt x a = 0 ∧ a ≠ [] ∧ a ≠ [0] := by
  have hf : P1920.freshAt x a = false := by
    cases hf : P1920.freshAt x a with
    | false => rfl
    | true => exact absurd ((P1920.birth_iff (whole' h) ha).1 hf) hb
  obtain ⟨h1, h2, -⟩ := P1920.birth_up (whole' h) ha hf
  refine ⟨?_, h1, h2⟩
  obtain ⟨d, l, e, -, -, -, h3⟩ := P1920.child_some (whole' h) ha h1 h2
  rw [P1920.freshAt_eq h3] at hf
  rcases P1595.detached_cases (x := x.2.1) d e with ⟨b', h4⟩ | h4
  · rw [h4] at hf; cases hf
  · simp [sourceAt, h3, h4]

theorem birth_parent (h : Draft c P m x) (ha : a ∈ callers c) (hb : poolBirth x a ≠ a) : poolBirth x a = poolBirth x a.dropLast := by
  have hf : P1920.freshAt x a = false := by
    cases hf : P1920.freshAt x a with
    | false => rfl
    | true => exact absurd ((P1920.birth_iff (whole' h) ha).1 hf) hb
  exact (P1920.birth_up (whole' h) ha hf).2.2

/-! Children. -/

theorem birth_child {s l : ℕ} (h : childStep x (child n s) = some l) : birthStep x n s = l := by
  have h1 : (child n s).dropLast = n := P1596.child_drop n s
  have h2 : (child n s).getLast? = some (if n = [] then s + 1 else s) := by unfold child; split_ifs <;> simp
  unfold childStep at h
  simp only [h1, h2, Option.bind_eq_bind, Option.bind_some] at h
  have h3 : (if n = [] then (if n = [] then s + 1 else s) - 1 else (if n = [] then s + 1 else s)) = s := by split_ifs <;> rfl
  rw [h3] at h
  obtain ⟨⟨f, κ, r⟩, h4, h5⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h5
  split_ifs at h5
  simp [birthStep, h4, h5]

/-- The target of a caller is no slot of a child. -/
theorem target_out {s v : ℕ} (H : Alive x n) (hc : ∃ d, mosaicCaller x (child n s) = some d) (hv : IsT x n 0 v) : ¬ Lies x (child n s) v := by
  intro hL
  obtain ⟨e, he, h1, -⟩ := child_rel H hc
  have hl := (List.getElem?_eq_some_iff.1 he).1
  refine (h1 v hL).2 (birthStep x n s + 1) (Nat.lt_succ_self _) ?_
  exact IsT.bd H ((isT_iff H (state_some H (Nat.zero_le _)) (state_some H hl)).1 hv)

theorem tgt_lies (H : Alive x n) {v} (hv : IsT x n 0 v) : Lies x n v := (hv.bd H).lies H

/-- **Different readers aim at different slots.** -/
theorem target_inj (h : Draft c P m x) {a a' : S12.Address} (hr : readsTarget c a) (hr' : readsTarget c a') {v} (hv : IsT x a 0 v) (hv' : IsT x a' 0 v) : a = a' := by
  have key : ∀ {a a'}, readsTarget c a → readsTarget c a' → IsT x a 0 v → IsT x a' 0 v → Under a a' → a = a' := by
    intro a a' hr hr' hv hv' hu
    rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨w, ⟨s, rfl⟩, hw⟩
    · rfl
    · exfalso
      obtain ⟨d', hd'⟩ := (reads_alive h hr').1
      obtain ⟨c', hc', hs⟩ := P865.under_some hw hd'
      obtain ⟨t, ht, hte⟩ := tgt_lies (reads_alive h hr') hv'
      exact target_out (reads_alive h hr) ⟨c', hc'⟩ hv ⟨t, hs ht, hte⟩
  obtain ⟨d, hd⟩ := (reads_alive h hr).1
  obtain ⟨d', hd'⟩ := (reads_alive h hr').1
  rcases P865.nest (adm' h).unique (reads_occurs hr) (reads_occurs hr') hd hd' with h1 | h1 | h1
  · exact key hr hr' hv hv' h1
  · exact (key hr' hr hv' hv h1).symm
  · obtain ⟨t, ht, hte⟩ := tgt_lies (reads_alive h hr) hv
    obtain ⟨t', ht', hte'⟩ := tgt_lies (reads_alive h hr') hv'
    obtain rfl := P656.sideNumber_injective (hte.trans hte'.symm)
    exact absurd ht' (disjoint_left.1 h1 ht)

/-- **A slot which passes to the child of a bridge.** -/
theorem pass (h : Draft c P m x) (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) {i r} (B : By c P m x b i r) {z e σ k}
    (hB : BornAt x P c.key.requests m b.dropLast b i z e) (hs : e.step = .bridge σ k) (H : Alive x b.dropLast) {p v : ℕ} (hp : Rim x b.dropLast p v) (hv : Lies x b v) :
    ∃ p', Rim x b p' v ∧ (p' : ℤ) = if σ = .left then
        (sideLen x b.dropLast (stp c P m x b.dropLast (.beforeJump i)) .left : ℤ) - 1 - ((targetAt x b.dropLast - 1 - p) % rimLen x b.dropLast)
      else ((p : ℤ) - targetAt x b.dropLast - 1) % rimLen x b.dropLast - sideLen x b.dropLast (stp c P m x b.dropLast (.beforeJump i)) .right + rimLen x b := by
  obtain ⟨u, hu⟩ := P1596.child_of h1 h2
  obtain ⟨d, l, e', g1, g2, g3, g4⟩ := P1920.child_some (whole' h) hb h1 h2
  have hstep : birthStep x b.dropLast u = stp c P m x b.dropLast (.beforeJump i) := by
    rw [birth_child (by rw [← hu]; exact g2)]
    have h3 := B.step
    rw [g2] at h3
    simp only [stp, requestStep, ← h3, Option.getD_some]
  have hc : ∃ d, mosaicCaller x (child b.dropLast u) = some d := ⟨_, by rw [← hu]; exact g4⟩
  obtain ⟨e2, he2, k1, -, k2⟩ := child_rel H hc
  rw [hstep] at he2 k1 k2
  obtain rfl := Option.some.inj (he2.symm.trans hB.1.2)
  obtain ⟨q1, q2, q3, q4⟩ := k2 σ k hs
  rw [← hu] at k1 q3 q4
  obtain ⟨R, T, S, St⟩ := start_at H
  have hb0 : Bd x b.dropLast 0 v := by
    have hpR := St.lt hp
    by_cases e0 : p = S
    · exact ((St.act v).2 (e0 ▸ hp)).bd H
    by_cases e1 : p = T
    · exact ((St.tgt v).2 (e1 ▸ hp)).bd H
    obtain ⟨d', hd', hq⟩ := hp
    exact ⟨_, P874.requestState_zero hd', List.mem_of_getElem? hq⟩
  obtain ⟨hbl, p', hp'⟩ := (k1 v hv).1 0 (Nat.zero_le _) hb0
  obtain ⟨hk, hon⟩ := (q4 p' v).1 hp'
  obtain ⟨o1, o2⟩ := hon.old H (Nat.zero_le _) (state_some H (Nat.zero_le _))
  have hon0 := o2 (o1.1 hb0)
  have hlen := hon.len
  have hlen0 := hon0.len
  have hR : (R : ℤ) = rimLen x b.dropLast := St.rim_eq.symm
  have hT : (T : ℤ) = targetAt x b.dropLast := St.tgt_eq.symm
  have hrim : rimLen x b = k := by
    have := (born_rim hB).1 σ k hs; exact this
  refine ⟨p', hp', ?_⟩
  have hTR := St.hT
  have hpR := St.lt hp
  have hlt := St.len
  rw [← hR, ← hT, hrim]
  cases σ with
  | left =>
    simp only [ite_true] at hon0 hon hlen hlen0 q1 ⊢
    obtain ⟨-, w⟩ := (St.left _ _).1 hon0
    have w := St.inj hp w
    set g := sideLen x b.dropLast (stp c P m x b.dropLast (.beforeJump i)) .left - 1 - p' with hg
    have e1 : ((T : ℤ) - 1 - p) % R = g := by
      have e2 : (p : ℤ) = (T + R - 1 - g) % R := by
        rw [w]; push_cast [show 1 ≤ T + R by omega, show g ≤ T + R - 1 by omega]; rfl
      rw [e2, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod, show (T : ℤ) - 1 - (T + R - 1 - g) = g + R * (-1) by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by omega)
    rw [e1]; omega
  | right =>
    simp only [reduceCtorEq, ite_false] at hon0 hon hlen hlen0 q1 ⊢
    obtain ⟨-, w⟩ := (St.right _ _).1 hon0
    have w := St.inj hp w
    set g := sideLen x b.dropLast (stp c P m x b.dropLast (.beforeJump i)) .right - k + p' with hg
    have e1 : ((p : ℤ) - T - 1) % R = g := by
      have e2 : (p : ℤ) = (T + 1 + g) % R := by rw [w]; push_cast; rfl
      rw [e2, sub_sub, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod, show (T : ℤ) + 1 + g - (T + 1) = g by ring]
      exact Int.emod_eq_of_lt (by positivity) (by omega)
    rw [e1]; omega

end CriticalFK.P1986
