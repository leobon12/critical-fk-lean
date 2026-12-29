import CriticalFK.P1801Walk
import CriticalFK.P1804Start
import CriticalFK.P1803Side
import CriticalFK.P1793Source

/-! P1884: `P1801.Gap2`, two realizations walk in step. This file: one sample as a bundle (`Smp`), ends and twins, and the maker of a new slot
(`made`): a slot of a source interface which appears on the caller `n` during one operation belongs to a port of this operation. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 S08 P866 P1649 P872 P873 P1514 P1801
open P965 (allEnds endOf sideLen)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing)

/-- A realization of the code, with labels once. -/
structure Smp (c : FiniteChartCode) where
  x : PalmSample
  P : ℝ
  m : MosaicMarks
  hx : c.Realized x P m
  once : OnceAll c x P m

variable {c : FiniteChartCode} {A B : Smp c} {v v' w w' e e' : ℕ} {n : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

abbrev Smp.I (A : Smp c) (s : BoundaryPort) : List (ℕ × ℕ) := chartInterface A.x A.P c.key.requests A.m s
abbrev Smp.L (A : Smp c) (s : BoundaryPort) : List ℕ := labels A.x A.P c.key.requests A.m s
/-- First and last step of an operation. -/
abbrev Smp.T (A : Smp c) (i : ℕ) : ℕ := firstAt A.x A.P A.m (P865.reqs c) i
abbrev Smp.U (A : Smp c) (i : ℕ) : ℕ := lastAt A.x A.P A.m (P865.reqs c) i
abbrev Tw (A B : Smp c) (v v' : ℕ) : Prop := Twin c A.x A.P A.m B.x B.P B.m v v'
abbrev End (A : Smp c) (v : ℕ) : Prop := IsEnd c A.x A.P A.m v
abbrev Sm (A B : Smp c) (n : S12.Address) (T T' : ℕ) : Prop := SameAt c A.x A.P A.m B.x B.P B.m n T T'

theorem Smp.adm (A : Smp c) : P865.Adm A.x A.P (P865.reqs c) A.m := adm_of A.hx.1
theorem Smp.valid (A : Smp c) (hi : (P865.reqs c)[i]? = some r) :
    MosaicPiece.Valid A.P (P865.reqs c) A.m (readMosaicPiece A.x A.P (P865.reqs c) A.m i r) := A.adm.valid i r hi

theorem mem_prts (A : Smp c) (h : A.I s ≠ []) : s ∈ prts c := by
  by_contra h'; exact h (A.once.other s h')

theorem lab {δ : ℕ} (h : (v, δ) ∈ A.I s) : v ∈ A.L s := List.mem_map.2 ⟨_, h, rfl⟩
theorem unlab (h : v ∈ A.L s) : ∃ δ, (v, δ) ∈ A.I s := by obtain ⟨⟨_, δ⟩, h', rfl⟩ := List.mem_map.1 h; exact ⟨δ, h'⟩

theorem tw_end (h : Tw A B v v') (he : End A v) : End B v' := let ⟨q, hq, l, hl⟩ := he; ⟨q, hq, l, twin_end A.once B.once h hl⟩

/-- The twin of an end is unique. -/
theorem tw_uniq (h : Tw A B e e') (he : End A e) (h' : Tw A B v v') : v = e ↔ v' = e' := by
  obtain ⟨q, hq, l, hl⟩ := id he
  constructor
  · rintro rfl
    exact Option.some.inj ((twin_end A.once B.once h' hl).symm.trans (twin_end A.once B.once h hl))
  · rintro rfl
    exact Option.some.inj ((twin_end B.once A.once h'.symm (twin_end A.once B.once h hl)).symm.trans hl)

theorem ex_tw (B : Smp c) (he : End A e) (h : ∃ s ∈ prts c, s.2.1 = true ∧ e ∈ A.L s) : ∃ e', Tw A B e e' := by
  obtain ⟨q, hq, l, hl⟩ := he
  obtain ⟨s, h1, h2, h3⟩ := h
  obtain ⟨e', h4, -⟩ := end_twin A.hx B.hx A.once B.once h1 h2 h3 hq hl
  exact ⟨e', h4⟩

/-- The order of positions in one source port, against an end, passes to the twins. -/
theorem near_lt (hs : s ∈ prts c) {δ δ' ε ε' : ℕ} (he : End A e) (h1 : (e, ε) ∈ A.I s) (h1' : (e', ε') ∈ B.I s) (h : Tw A B e e')
    (hN : Near c s A.x A.P A.m δ B.x B.P B.m δ') : (ε < δ ↔ ε' < δ') ∧ (δ < ε ↔ δ' < ε') := by
  obtain ⟨q, hq, l, hl⟩ := he
  have hl' := twin_end A.once B.once h hl
  have h3 := hN q l
  unfold endAt at h3
  unfold labels at hl hl'
  rw [hl, hl', Option.bind_some, Option.bind_some, find_mem (A.once.nodup s hs) h1, find_mem (B.once.nodup s hs) h1'] at h3
  simp only [Option.map_some, Option.some.injEq] at h3
  exact ⟨by rw [← compare_lt_iff_lt, h3, compare_lt_iff_lt], by rw [← compare_gt_iff_gt (a := ε), h3, compare_gt_iff_gt]⟩

/-! ### Operations -/

/-- A slot new at `n` between two steps is on no rim at or above `n`. -/
theorem off_new {x : PalmSample} {T U : ℕ} (H : Alive x n) (hTU : T ≤ U) (hT : ∃ z, mosaicState x n T = some z) (hU : Bd x n U v) (hv : ¬ Bd x n T v) :
    ∀ a, a <+: n → v ∉ rim x a := by
  intro a ha hr
  obtain ⟨z, hz⟩ := hT
  obtain ⟨w, hw, hwv⟩ := hU
  obtain ⟨c', hc'⟩ := H.1
  obtain ⟨d, h1, h2⟩ := P1647.slot_of hwv
  have hd := (state_anti hc' hTU hz hw).2 h1
  have hn : v ∉ z.disk.boundary := fun h => hv ⟨z, hz, h⟩
  by_cases h0 : a = []
  · subst h0
    rcases P865.under_root n with h | h
    · exact P1804.not_above hz hd h2 hn hr h hc'
    · exact Set.disjoint_left.1 (P1804.roots_disjoint hc') (P1804.dart_of_rim hr h2) ((P865.under_some h hc').choose_spec.2 (st_sub hc' _ ⟨w, hw, h1⟩))
  · exact P1804.not_above hz hd h2 hn hr (P1804.under_of_prefix ha h0) hc'

/-- A sweep or a jump. -/
abbrev Op (c : FiniteChartCode) (n : S12.Address) (i : ℕ) (r : MosaicRequest) : Prop := P1683.Moves (P865.reqs c) n i r

theorem Op.moves (h : Op c n i r) : moves r = true := P1803.moves_of h.2.2
theorem Op.work {x : PalmSample} (h : Op c n i r) : Work c x i r n :=
  ⟨h.1, h.2.1, h.moves, fun h' => by have := h.2.2; rw [h'.1] at this; rcases this with h | h <;> cases h⟩
theorem Op.occ (h : Op c n i r) : P865.Occurs (P865.reqs c) n :=
  ⟨r, List.mem_of_getElem? h.1, by rintro ⟨t, u, rfl⟩; rcases h.2.2 with h' | h' <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, P1683.Moves] , h.2.1 ▸ .refl⟩

theorem Op.states (h : Op c n i r) (A : Smp c) : Alive A.x n ∧ A.T i < A.U i ∧ (∃ z, mosaicState A.x n (A.T i) = some z) ∧ ∃ z, mosaicState A.x n (A.U i) = some z := by
  have hlt := P1803.moves_lt A.adm h
  obtain ⟨hi, rfl, hk⟩ := h
  rcases hk with hk | hk
  · have hv := A.valid hi
    cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at hk
    rename_i a t u
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv.2.2.1
    have e1 : A.T i = requestStep A.x A.P (P865.reqs c) A.m a t := firstAt_eq hi
    have e2 : A.U i = requestStep A.x A.P (P865.reqs c) A.m a u := lastAt_eq hi
    have hz : mosaicState A.x a (A.T i) = some z := by rw [e1]; exact hz
    have hw : mosaicState A.x a (A.U i) = some w := by rw [e2]; exact hw
    have hlen := P1374.state_length (by rw [hw]; rfl : (mosaicState A.x a (A.U i)).isSome)
    exact ⟨P1793.alive_step (List.getElem?_eq_getElem (hlt.trans_le hlen)), hlt, ⟨z, hz⟩, w, hw⟩
  · obtain ⟨d, z, e, h1, h2, h3, -, -, h4⟩ := P1683.jump_data A.adm hi rfl hk
    exact ⟨P1793.alive_step h3, hlt, ⟨z, h2⟩, e.after, by rw [show A.U i = A.T i + 1 from h4]; exact P874.requestState_succ h1 h3⟩

end CriticalFK.P1884
