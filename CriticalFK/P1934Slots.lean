import CriticalFK.P1885Plan
import CriticalFK.P1884Birth

/-! P1934, first part, for `P1885.Gap3`: the type of a forced end passes to another realization (`ty_pass`); the active slot at the begin of an operation is an end
(`act_end`), and at the end of an operation another one begins (`next_work`); reading the places `Cd` of the slots of a caller (`Apart`, `cd_left`, `at_left`, `lower`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1934
open I01 S08 P1649 P872 P873 P1514 P1801 P1884 P1885
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen low sourceAt)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v w e k : ℕ} {n : S12.Address} {i j b : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample} {δ : Bool}

/-! ### The type passes to another realization -/

theorem ty_pass (hS : Steady c) (A B : Smp c) {e e' : ℕ} (h : Ty c A.x A.P A.m e δ) (M : Match c A.x A.P A.m e B.x B.P B.m e') : Ty c B.x B.P B.m e' δ := by
  have fwd : ∀ {q l}, endOf (A.L q) l = some e → endOf (B.L q) l = some e' := fun {q l} h => by
    have hq : q ∈ prts c := mem_prts A fun h0 => by
      unfold Smp.L labels at h; rw [show chartInterface A.x A.P c.key.requests A.m q = [] from h0] at h; cases l <;> cases h
    exact match_end A.hx B.hx hq (A.once.nodup q hq) (B.once.nodup q hq) M h
  have bwd : ∀ {q l}, endOf (B.L q) l = some e' → endOf (A.L q) l = some e := fun {q l} h => by
    have hq : q ∈ prts c := mem_prts B fun h0 => by
      unfold Smp.L labels at h; rw [show chartInterface B.x B.P c.key.requests B.m q = [] from h0] at h; cases l <;> cases h
    exact match_end B.hx A.hx hq (B.once.nodup q hq) (A.once.nodup q hq) M.symm h
  have fr : ∀ {i : ℕ} {r : MosaicRequest} (a : S12.Address), (P865.reqs c)[i]? = some r → r.address = a → P866.freshAt A.x a = P866.freshAt B.x a :=
    fun a h ha => (walk hS A B).fresh _ ⟨_, List.mem_of_getElem? h, ha ▸ List.prefix_rfl⟩
  cases h with
  | paired hi hk h1 h2 => exact .paired hi hk (fwd h1) fun h => h2 (bwd h)
  | @target i n t e hi hf h => exact .target hi (by rw [← fr n hi rfl]; exact hf) (fwd h)
  | source hi hm h0 hf hk h =>
    refine .source hi hm (zero_time (A := A) hS ⟨hi, rfl, hm, fun h' => ?_⟩ h0 B) (by rw [← fr _ hi rfl]; exact hf) hk (fwd h)
    rw [hf] at h'; cases h'.2
  | @first i n e hi hf h => exact .first hi (by rw [← fr n hi rfl]; exact hf) (fwd h)
  | @last i n e hi hf h => exact .last hi (by rw [← fr n hi rfl]; exact hf) (fwd h)

/-! ### Slots which are ends -/

/-- The active slot at the begin of an operation is an end. -/
theorem act_end (hS : Steady c) (hC : Cover c) (h : Work c A.x i r n) (hv : IsA A.x n (A.T i) v) : End A v := by
  obtain ⟨e, -, h1, -, h2, -⟩ := act_tw hS hC h A
  rw [hv.val h2]; exact h1

/-- At the end of an operation another one begins. -/
theorem next_work (hS : Steady c) (hN : P865.Chains c) (h : Op c n i r) : ∃ j rj, Work c A.x j rj n ∧ A.T j = A.U i := by
  obtain ⟨i0, t, h0⟩ := terminal_work (A := A) hN h.work
  have hi : i ≠ i0 := by rintro rfl; cases h.1.symm.trans h0.1; rcases h.2.2 with h | h <;> cases h
  have hle : A.U i ≤ A.T i0 := by
    have hs := A.adm.separate i r i0 _ h.1 h0.1 hi
    rw [show A.T i0 = _ from firstAt_eq h0.1, show A.U i = _ from lastAt_eq h.1]
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    have h1 := h.2.1; have h2 := h.2.2
    cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address]
  rcases hle.eq_or_lt with h1 | h1
  · exact ⟨i0, _, h0, h1.symm⟩
  obtain ⟨j, rj, hj, h2, h3⟩ := op_over hS A h0 h1
  refine ⟨j, rj, hj.work, ?_⟩
  have hlt := op_lt A h
  have hij : i ≠ j := by rintro rfl; omega
  rcases op_apart A h hj hij with g | g | ⟨g, g1, g2⟩
  · omega
  · omega
  · have := jump_U A h g1; have := jump_U A hj g2; omega

/-! ### Places on the boundary -/

/-- The four kinds of slots of a caller are different, at the begin of an operation. -/
structure Apart (x : PalmSample) (n : S12.Address) (T : ℕ) : Prop where
  ta : ∀ v, IsT x n T v → ¬ IsA x n T v
  ts : ∀ v σ g, IsT x n T v → ¬ On x n T σ g v
  as : ∀ v σ g, IsA x n T v → ¬ On x n T σ g v
  ss : ∀ v σ g τ h, On x n T σ g v → On x n T τ h v → σ = τ ∧ g = h

theorem apart (hS : Steady c) (hN : P865.Chains c) (h : Work c A.x i r n) : Apart A.x n (A.T i) := by
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · rw [h0]
    obtain ⟨R, T, S, F⟩ := start_ex hS hN h
    have f1 := F.hT; have f2 := F.hS; have f3 := F.len; have f4 := F.cyc
    have pos : ∀ {v σ g}, On A.x n 0 σ g v → ∃ p, Rim A.x n p v ∧ p < R ∧ g < sideLen A.x n 0 σ ∧ (σ = .left ∧ (p < T ∧ g + p + 1 = T ∨ T < p ∧ g + p + 1 = R + T) ∨
        σ = .right ∧ (T < p ∧ p = T + 1 + g ∨ p < T ∧ p + R = T + 1 + g)) := fun {v σ g} h => by
      cases σ with
      | left => obtain ⟨p, h1, h2, h3⟩ := left_pos F h; exact ⟨p, h1, F.lt h1, h2, .inl ⟨rfl, h3⟩⟩
      | right => obtain ⟨p, h1, h2, h3⟩ := right_pos F h; exact ⟨p, h1, F.lt h1, h2, .inr ⟨rfl, h3⟩⟩
    refine ⟨fun v h1 h2 => ?_, fun v σ g h1 h2 => ?_, fun v σ g h1 h2 => ?_, fun v σ g τ h h1 h2 => ?_⟩
    · have := F.inj ((F.tgt v).1 h1) ((F.act v).1 h2); omega
    · obtain ⟨p, h3, h4, h5, h6⟩ := pos h2
      have := F.inj ((F.tgt v).1 h1) h3; omega
    · obtain ⟨p, h3, h4, h5, h6⟩ := pos h2
      have := F.inj ((F.act v).1 h1) h3
      rcases h6 with ⟨rfl, h6⟩ | ⟨rfl, h6⟩ <;> omega
    · obtain ⟨p, h3, h4, h5, h6⟩ := pos h1
      obtain ⟨q, k3, k4, k5, k6⟩ := pos h2
      have := F.inj h3 k3
      rcases h6 with ⟨rfl, h6⟩ | ⟨rfl, h6⟩ <;> rcases k6 with ⟨rfl, k6⟩ | ⟨rfl, k6⟩
      · exact ⟨rfl, by omega⟩
      · omega
      · omega
      · exact ⟨rfl, by omega⟩
  · have H := alive_pos hS h h0
    exact ⟨fun v h1 h2 => h2.not_t H h1, fun v σ g h1 h2 => h2.not_t H h1, fun v σ g h1 h2 => h2.not_a H h1, fun v σ g τ h h1 h2 => h1.uniq H h2⟩

section cd
variable {T g : ℕ} {y : ℤ}

theorem cd_left (H : Apart x n T) (h : On x n T .left g v) (hy : Cd x n T y v) : y = -(g + 1) := by
  rcases hy with ⟨-, h1⟩ | ⟨g', h1, rfl⟩ | ⟨g', h1, -⟩ | ⟨h1, -⟩
  · exact (H.ts _ _ _ h1 h).elim
  · rw [(H.ss _ _ _ _ _ h h1).2]
  · cases (H.ss _ _ _ _ _ h h1).1
  · exact (H.as _ _ _ h1 h).elim

theorem cd_right (H : Apart x n T) (h : On x n T .right g v) (hy : Cd x n T y v) : y = g + 1 := by
  rcases hy with ⟨-, h1⟩ | ⟨g', h1, -⟩ | ⟨g', h1, rfl⟩ | ⟨h1, -⟩
  · exact (H.ts _ _ _ h1 h).elim
  · cases (H.ss _ _ _ _ _ h h1).1
  · rw [(H.ss _ _ _ _ _ h h1).2]
  · exact (H.as _ _ _ h1 h).elim

theorem cd_target (H : Apart x n T) (h : IsT x n T v) (hy : Cd x n T y v) : y = 0 := by
  rcases hy with ⟨h1, -⟩ | ⟨g', h1, -⟩ | ⟨g', h1, -⟩ | ⟨h1, -⟩
  · exact h1
  · exact (H.ts _ _ _ h h1).elim
  · exact (H.ts _ _ _ h h1).elim
  · exact (H.ta _ h h1).elim

/-- What stands at a place of the left side. -/
theorem at_left (hg : g < sideLen x n T .left) (hy : Cd x n T (-(g + 1)) v) : On x n T .left g v := by
  rcases hy with ⟨h1, -⟩ | ⟨g', h1, h2⟩ | ⟨g', -, h2⟩ | ⟨-, h2 | h2⟩
  · omega
  · rwa [show g = g' by omega]
  · omega
  · omega
  · omega
theorem at_right (hg : g < sideLen x n T .right) (hy : Cd x n T (g + 1) v) : On x n T .right g v := by
  rcases hy with ⟨h1, -⟩ | ⟨g', -, h2⟩ | ⟨g', h1, h2⟩ | ⟨-, h2 | h2⟩
  · omega
  · omega
  · rwa [show g = g' by omega]
  · omega
  · omega
end cd

/-- One place further from the active slot, in the direction of the target: `δ` says on which side. -/
theorem lower {T g : ℕ} (H : Apart x n T) (hk : k = 0 ∨ k = 1) (h : On x n T (sd k) (g + 1) e) (hA : if k = 0 then Adj x n T e w else Adj x n T w e) : On x n T (sd k) g w := by
  have hl := h.len
  rcases hk with rfl | rfl
  · obtain ⟨y, h1, h2⟩ := hA
    have := cd_left H h h1
    exact at_left (by change g + 1 < sideLen x n T .left at hl; omega) (by rwa [show (-(g + 1) : ℤ) = y + 1 by push_cast at this; omega])
  · obtain ⟨y, h1, h2⟩ := hA
    have := cd_right H h h2
    exact at_right (by change g + 1 < sideLen x n T .right at hl; omega) (by rwa [show ((g : ℤ) + 1) = y by push_cast at this; omega])

end CriticalFK.P1934
