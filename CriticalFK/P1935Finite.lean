import CriticalFK.P1885Plan
import CriticalFK.P1933Line

/-! P1935 (`P1885.Gap4`), one sample: the place of an end on the rim of its caller, read as a height at the step 0 (`at_zero`, `spot`), and the
place of a slot of the rim on the rim of a bridge child (`kid_low`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1935
open I01 S08 P1649 P872 P873 P1514 P1801 P1884 P1885
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen low sourceAt rimLen)
open P1800 (labels)
open P865 (firstAt firstAt_eq isRing Under Occurs)
open P1793 (sd)

variable {c : FiniteChartCode} {n b : S12.Address} {i e u : ℕ} {r : MosaicRequest} {x : PalmSample}

/-- Shift between the height of a slot and the difference of places. -/
def off (σ : F14.Side) : ℤ := match σ with | .left => 1 | .right => 0

/-- Place `y` on the rim, seen from the side `σ` at the step 0; `ε = true`: once around the rim. -/
def edg (x : PalmSample) (n : S12.Address) (σ : F14.Side) (ε : Bool) (y : ℤ) : ℤ := match σ with
  | .left => sourceAt x n + sideLen x n 0 .left + 1 - (if ε then rimLen x n else 0) - y
  | .right => y - sourceAt x n - sideLen x n 0 .left - 2 + (if ε then rimLen x n else 0)

theorem spot {R T S q g v : ℕ} (F : Start x n R T S) {σ : F14.Side} (h : On x n 0 σ g v) (hq : Rim x n q v) :
    ∃ ε : Bool, (sourceAt x n = 0 → ε = false) ∧ (g : ℤ) + off σ = edg x n σ ε q := by
  have := F.hT; have := F.hS; have := F.len; have h1 := F.cyc; have e1 := F.src_eq; have e2 := F.rim_eq
  have := F.lt hq
  cases σ with
  | left =>
    obtain ⟨p, h2, h3, h4⟩ := left_pos F h
    obtain rfl := F.inj h2 hq
    by_cases hh : S + sideLen x n 0 .left < g + p
    · omega
    by_cases hh : S + sideLen x n 0 .left = g + p
    · exact ⟨false, fun _ => rfl, by simp only [off, edg, e1]; simp; omega⟩
    · refine ⟨true, fun h => ?_, by simp only [off, edg, e1, e2]; simp; omega⟩
      omega
  | right =>
    obtain ⟨p, h2, h3, h4⟩ := right_pos F h
    obtain rfl := F.inj h2 hq
    by_cases hh : p = S + sideLen x n 0 .left + 2 + g
    · exact ⟨false, fun _ => rfl, by simp only [off, edg, e1]; simp; omega⟩
    · refine ⟨true, fun h => ?_, by simp only [off, edg, e1, e2]; simp; omega⟩
      omega

theorem spot_tgt {R T S q v : ℕ} (F : Start x n R T S) (h : IsT x n 0 v) (hq : Rim x n q v) : ∃ ε : Bool, (sourceAt x n = 0 → ε = false) ∧ edg x n .left ε q = 0 := by
  have := F.hT; have := F.hS; have := F.len; have h1 := F.cyc; have e1 := F.src_eq; have e2 := F.rim_eq
  obtain rfl := F.inj ((F.tgt v).1 h) hq
  rcases h1 with h1 | h1
  · exact ⟨false, fun _ => rfl, by simp only [edg, e1]; simp; omega⟩
  · refine ⟨true, fun h => ?_, by simp only [edg, e1, e2]; simp; omega⟩
    omega

/-- Heights which the operation `i` gives. -/
def hgt (A : Smp c) (n : S12.Address) (i : ℕ) (k : Fin 4) (σ : F14.Side) : ℕ := match k with
  | 0 => low A.x n (A.T i) (A.U i) σ
  | 1 => sideLen A.x n (A.U i) σ + 1
  | 2 => sideLen A.x n (A.T i) σ
  | 3 => 0

/-- An operation whose heights are read. -/
def Reads (A : Smp c) (n : S12.Address) (i : ℕ) (k : Fin 4) : Prop := ∃ r, Work c A.x i r n ∧ (k = 0 ∨ k = 1 → Op c n i r)

/-- Where an end of the caller which lies on the rim stands at the step 0. -/
inductive Zro (A : Smp c) (n : S12.Address) (e : ℕ) : Prop
  | src (h : IsA A.x n 0 e) (h1 : freshAt A.x n = some false → Ty c A.x A.P A.m e false)
  | tgt (h : IsT A.x n 0 e)
  | side (i : Fin (P865.reqs c).length) (k : Fin 4) (σ : Bool) (h : Reads A n i k) (h1 : On A.x n 0 (if σ then .left else .right) (hgt A n i k (if σ then .left else .right)) e)
  | first (h : Rim A.x n 0 e) (h1 : Ty c A.x A.P A.m e false)
  | last (h : ∃ q, Rim A.x n q e ∧ (q : ℤ) + 1 = rimLen A.x n) (h1 : Ty c A.x A.P A.m e true)

theorem Zro.side' {A : Smp c} (k : Fin 4) (σ : F14.Side) (h : ∃ r, Work c A.x i r n ∧ (k = 0 ∨ k = 1 → Op c n i r)) (h1 : On A.x n 0 σ (hgt A n i k σ) e) : Zro A n e := by
  have hi : i < (P865.reqs c).length := by obtain ⟨r, hr, -⟩ := h; exact (List.getElem?_eq_some_iff.1 hr.1).1
  cases σ
  · exact .side ⟨i, hi⟩ k true h h1
  · exact .side ⟨i, hi⟩ k false h h1

/-- The active slot at the begin of an operation is the first label of a port. -/
theorem head_ex (A : Smp c) (h : Work c A.x i r n) : ∃ j rj, Work c A.x j rj n ∧ A.T j = A.T i ∧ ∃ v, endOf (A.L (j, false, 0)) false = some v := by
  rcases P1803.moves_cases h.2.2.1 with h1 | h1 | ⟨a, t, rfl⟩
  · obtain ⟨j, rj, hj, hT, -, hv⟩ := root A ⟨h.1, h.2.1, .inl h1⟩
    exact ⟨j, rj, hj.work, hT, hv 0 (.inl rfl)⟩
  · obtain ⟨j, rj, hj, hT, -, hv⟩ := root A ⟨h.1, h.2.1, .inr h1⟩
    exact ⟨j, rj, hj.work, hT, hv 0 (.inl rfl)⟩
  · obtain rfl : a = n := h.2.1
    obtain ⟨z, -, hL⟩ := stop_last A h
    exact ⟨i, _, h, rfl, z.frame.active, by rw [hL]; rfl⟩

theorem source_ty (A : Smp c) (h : Work c A.x i r n) (h0 : A.T i = 0) (hA : IsA A.x n 0 e) (hf : freshAt A.x n = some false) : Ty c A.x A.P A.m e false := by
  obtain ⟨j, rj, hj, hT, v, hv⟩ := head_ex A h
  have h1 := head_act A hj (.inl rfl) hv
  rw [hT, h0] at h1
  obtain rfl := h1.val hA
  exact .source hj.1 hj.2.2.1 (hT.trans h0) (by rw [hj.2.1]; exact hf) (.inl rfl) hv

/-- A slot of the rim on a side at an operation has the same height at the step 0. -/
theorem old0 (hS : Steady c) (A : Smp c) (h : Work c A.x i r n) {σ : F14.Side} {g : ℕ} (hg : On A.x n (A.T i) σ g e) (he : e ∈ rim A.x n) : On A.x n 0 σ g e := by
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · rwa [h0] at hg
  · have H := alive_pos hS h h0
    obtain ⟨d, hd⟩ := H.1
    obtain ⟨h1, h2⟩ := hg.old H (Nat.zero_le _) ⟨_, P874.requestState_zero hd⟩
    exact h2 (h1.1 (P1805.rim_bd he))

theorem act0 (hS : Steady c) (A : Smp c) (h : Work c A.x i r n) (hA : IsA A.x n (A.T i) e) (he : e ∈ rim A.x n) : Zro A n e := by
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · rw [h0] at hA; exact .src hA (source_ty A h h0 hA)
  · obtain ⟨σ, hs⟩ := hA.old (alive_pos hS h h0) h0 (P1805.rim_bd he)
    exact .side' 2 σ ⟨r, h, by rintro (h | h) <;> cases h⟩ hs

theorem tgt0 (hS : Steady c) (A : Smp c) (h : Work c A.x i r n) (hA : IsT A.x n (A.T i) e) : IsT A.x n 0 e := by
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · rwa [h0] at hA
  · have H := alive_pos hS h h0
    obtain ⟨d, hd⟩ := H.1
    exact (isT_iff H ⟨_, P874.requestState_zero hd⟩ (hA.imp fun _ h => h.1)).2 hA

theorem at_zero (hS : Steady c) (A : Smp c) (h : Plc A n e) (he : e ∈ rim A.x n) : Zro A n e := by
  cases h with
  | act h hA => exact act0 hS A h hA he
  | @low i r k h hr hk h1 h2 => exact .side' 0 (sd k) ⟨r, h.work, fun _ => h⟩ (old0 hS A h.work h1 he)
  | @paired i ε k h hk h1 h2 h3 => exact .side' 1 (sd k) ⟨_, h.work, fun _ => h⟩ (old0 hS A h.work h1 he)
  | target h h1 h2 => exact .tgt (tgt0 hS A h h1)
  | bottom h h1 => exact .side' 3 .right ⟨_, h, by rintro (h | h) <;> cases h⟩ (old0 hS A h h1 he)
  | first hi hf h1 h2 => exact .first h2 (.first hi hf h1)
  | last hi hf h1 h2 h3 =>
    refine .last ⟨_, h2, ?_⟩ (.last hi hf h1)
    obtain ⟨d, hd, -⟩ := id h2
    rw [P1804.rim_eq hd] at h3
    simp only [rimLen, hd, Option.map_some, Option.getD_some]
    exact_mod_cast h3

/-- An end belongs to a caller which occurs. -/
theorem plc_occ {A : Smp c} (h : Plc A n e) : Occurs (P865.reqs c) n := by
  have T : ∀ {i t}, (P865.reqs c)[i]? = some (MosaicRequest.terminal n t) → Occurs (P865.reqs c) n := fun hi => P1514.occurs_of hi (by rintro ⟨_, _, h⟩; cases h)
  cases h with
  | act h hA => exact P1884.Work.occ h
  | low h hr hk h1 h2 => exact h.occ
  | paired h hk h1 h2 h3 => exact h.occ
  | target h h1 h2 => exact P1884.Work.occ h
  | bottom h h1 => exact P1884.Work.occ h
  | first hi hf h1 h2 => exact T hi
  | last hi hf h1 h2 h3 => exact T hi

/-- It lives there. -/
theorem plc_liv {A : Smp c} (H : Alive A.x n) (h : Plc A n e) : Liv c A.x A.P A.m n e := by
  cases h with
  | act h hA => exact .inr ⟨_, _, h, hA.bd H⟩
  | low h hr hk h1 h2 => exact .inr ⟨_, _, h.work, h1.bd H⟩
  | paired h hk h1 h2 h3 => exact .inr ⟨_, _, h.work, h1.bd H⟩
  | target h h1 h2 => exact .inr ⟨_, _, h, h1.bd H⟩
  | bottom h h1 => exact .inr ⟨_, _, h, h1.bd H⟩
  | first hi hf h1 h2 => exact .inl (P1805.rim_place h2).1
  | last hi hf h1 h2 h3 => exact .inl (P1805.rim_place h2).1

/-- **From the rim of a caller to the rim of a bridge child**: heights at the step 0 and places on the child. Behind a ring all slots are new. -/
theorem kid_low (hS : Steady c) (A : Smp c) (h : Op c n i r) (hr : r.isJump = true) (hd : ∃ d, mosaicCaller A.x (child n u) = some d) (hT : A.T i = birthStep A.x n u)
    (he : e ∈ rim A.x n) (hc : e ∈ rim A.x (child n u)) : isRing r = false ∧
    ∃ (σ : Bool) (g q : ℕ), On A.x n 0 (if σ then .left else .right) g e ∧ Rim A.x (child n u) q e ∧ (q : ℤ) < rimLen A.x (child n u) ∧
      rimLen A.x (child n u) = sideLen A.x n (A.T i) (if σ then .left else .right) - sideLen A.x n (A.U i) (if σ then .left else .right) - 2 ∧
      (q : ℤ) = if σ then (sideLen A.x n (A.T i) .left : ℤ) - 1 - g else g - sideLen A.x n (A.U i) .right - 2 := by
  have H := (h.states A).1
  obtain ⟨d, hd'⟩ := hd
  obtain ⟨e1, h1, -, -, h2⟩ := child_rel H ⟨d, hd'⟩
  rw [← hT] at h1 h2
  rcases P865.jump_kind A.adm h.1 hr h.2.1 h1 with ⟨⟨σ, k, hs⟩, -, hb⟩ | ⟨-, -, hb⟩
  · refine ⟨hb, ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := h2 σ k hs
    obtain ⟨q, hq⟩ := P1805.place_rim hc
    obtain ⟨h3, h4⟩ := (g4 _ _).1 hq
    have h5 := old0 hS A h.work h4 he
    have hU : A.U i = A.T i + 1 := jump_U A h hr
    have hk : rimLen A.x (child n u) = k := by
      simp only [rimLen, hd', Option.map_some, Option.getD_some]; exact_mod_cast g3 d hd'
    rw [← hU] at g2
    cases σ with
    | left =>
      refine ⟨true, _, q, h5, hq, by omega, ?_, ?_⟩
      · rw [hk]; simp only [ite_true]; omega
      · simp only [ite_true]; omega
    | right =>
      refine ⟨false, _, q, h5, hq, by omega, ?_, ?_⟩
      · rw [hk]; simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [Bool.false_eq_true, ite_false, reduceCtorEq]; omega
  · exfalso
    obtain ⟨z, e2, s, runs, k1, k2, -, k4, -⟩ := inner_slot A h.1 hb
    rw [h.2.1] at k1 k2
    cases h1.symm.trans k2
    obtain ⟨e', _, -, l1, l2, -⟩ := birth_data hd'
    rw [← hT, k2] at l1
    cases l1
    have hc' : e ∈ e1.child.boundary := by rw [P1804.rim_eq hd', l2] at hc; exact hc
    exact (inner_off k1 k2 hc' (k4 _ hc')).1 n List.prefix_rfl he

end CriticalFK.P1935
#print axioms CriticalFK.P1935.kid_low
#print axioms CriticalFK.P1935.at_zero
