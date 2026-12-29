import CriticalFK.P1937Low
import CriticalFK.P1933Tree

/-! P1937, one sample: an end `z` of the caller `a` and its neighbour `t` in a source, an end of a caller below the child `u` of `a` (`pair_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1937
open I01 S08 P1649 P872 P873 P1514 P1801 P1884 P1885
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen low rimLen)
open P1800 (labels labels_mem port_mem)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump Under Occurs)

variable {c : FiniteChartCode} {A : Smp c} {z t u : ℕ} {n a b : S12.Address} {i i0 : ℕ} {r r0 : MosaicRequest} {s : BoundaryPort}

/-- An end of a consumer of `n` lives on `n`. -/
theorem liv_of (hS : Steady c) (hN : P865.Chains c) (hp : Plc A n z) : Liv c A.x A.P A.m n z := by
  have key : ∀ {i r}, Work c A.x i r n → (IsA A.x n (A.T i) z ∨ IsT A.x n (A.T i) z ∨ ∃ σ g, On A.x n (A.T i) σ g z) → Liv c A.x A.P A.m n z := by
    intro i r h h1
    rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
    · obtain ⟨R, T, S, F⟩ := start_ex hS hN h
      rw [h0] at h1
      rcases h1 with h1 | h1 | ⟨σ, g, h1⟩
      · exact .inl (P1805.rim_place ((F.act _).1 h1)).1
      · exact .inl (P1805.rim_place ((F.tgt _).1 h1)).1
      · cases σ
        · exact .inl (P1805.rim_place ((F.left _ _).1 h1).2).1
        · exact .inl (P1805.rim_place ((F.right _ _).1 h1).2).1
    · exact .inr ⟨i, r, h, (bd_iff (alive_pos hS h h0)).2 h1⟩
  cases hp with
  | act h hA => exact key h (.inl hA)
  | low h _ _ h1 => exact key h.work (.inr (.inr ⟨_, _, h1⟩))
  | paired h _ h1 => exact key h.work (.inr (.inr ⟨_, _, h1⟩))
  | target h h1 => exact key h (.inr (.inl h1))
  | bottom h h1 => exact key h (.inr (.inr ⟨_, _, h1⟩))
  | first _ _ _ h2 => exact .inl (P1805.rim_place h2).1
  | last _ _ _ h2 => exact .inl (P1805.rim_place h2).1

theorem occ_of {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : CEnd c x P m n z) : Occurs (P865.reqs c) n := by
  obtain ⟨i, r, k, l, hi, ha, hq, he⟩ := h
  refine ⟨r, List.mem_of_getElem? hi, ?_, ha ▸ .refl⟩
  rintro ⟨q, q', rfl⟩
  have hin : chartInterface x P c.key.requests m (i, false, k) = [] := by
    rw [P1647.interface_eq x P hi]
    simp only [Bool.false_eq_true, ite_false]
    unfold MosaicPiece.inputs; rw [request_eq]; simp
  unfold labels at he; rw [hin] at he; cases l <;> cases he

/-- The neighbour goes into the child of a bridge. -/
theorem goes (hS : Steady c) (hN : P865.Chains c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hz : z ∈ A.L s) (ht : t ∈ A.L s) (pz : Plc A a z) (pt : Plc A b t)
    (hb : Occurs (P865.reqs c) b) (hu : Under (child a u) b) (hop : Op c a i0 r0) (hd : ∃ d, mosaicCaller A.x (child a u) = some d) (hT : A.T i0 = birthStep A.x a u) :
    ¬ isRing r0 = true ∧ t ∈ rim A.x (child a u) ∧ Bd A.x a (A.T i0) t := by
  have H := (hop.states A).1
  have lz := liv_of hS hN pz
  have lt := liv_of hS hN pt
  obtain ⟨h, G⟩ := P1933.home hS A hs ho hz hop.occ lz
  have rt := P1933.down_of hS A hs ho hz ht hb hu lz lt
  obtain ⟨⟨db, hdb⟩, ll⟩ := P1933.liv_lies hS A lt
  have hab : Under a b := .head ⟨u, rfl⟩ hu
  obtain ⟨da, hda⟩ := H.1
  obtain ⟨-, l, hl⟩ := G.below ht (G.under z hz a hop.occ lz) hda (P1933.lies_up hab hdb ll)
  obtain ⟨e', h1, h5, h2, -⟩ := child_rel H hd
  obtain ⟨h6, h7⟩ := h5 t (P1933.rim_caller rt).2
  refine ⟨fun hr => ?_, rt, by rw [hT]; exact (h6 l (not_lt.1 fun h8 => h7 l h8 hl) hl).1⟩
  obtain ⟨z', e, σ, runs, -, k2, k3, -⟩ := inner_slot A hop.1 hr
  rw [hop.2.1] at k2
  rw [← hT, k2] at h1
  cases h1
  exact h2 _ _ k3 _ _ (P1933.rim_caller rt).2 hl

/-- **The pair**: `z` is before `t` for `dir = true`, after `t` for `dir = false`. -/
theorem pair_of (hS : Steady c) (hN : P865.Chains c) (hK : Keep c) (hs : s ∈ prts c) (ho : s.2.1 = true) {dir : Bool}
    (hzt : if dir = true then Suc c A.x A.P A.m s z t else Suc c A.x A.P A.m s t z) (pz : Plc A a z) (pt : Plc A b t)
    (hb : Occurs (P865.reqs c) b) (hu : Under (child a u) b) (hop : Op c a i0 r0) (hr : r0.isJump = true) (hd : ∃ d, mosaicCaller A.x (child a u) = some d)
    (hT : A.T i0 = birthStep A.x a u) :
    ∃ σ k, Kid A a u i0 r0 σ k ∧ (Ty c A.x A.P A.m z dir ∨ (∃ p, Rim A.x (child a u) p t ∧ if dir = true then p = 0 else p + 1 = k) ∨
      ∃ p i r o, Op c a i r ∧ Rim A.x (child a u) p t ∧
        if dir = true then σ = .left ∧ p + Lv A a i .left o = sideLen A.x a (A.T i0) .left else σ = .right ∧ p + sideLen A.x a (A.U i0) .right + 3 = Lv A a i .right o) := by
  obtain ⟨hz, ht⟩ : z ∈ A.L s ∧ t ∈ A.L s := by
    cases dir
    · exact (P1933.suc_mem hzt).symm
    · exact P1933.suc_mem hzt
  obtain ⟨hb', rt, bt⟩ := goes hS hN hs ho hz ht pz pt hb hu hop hd hT
  obtain ⟨σ, k, K⟩ := kid_of hop hr hb' hT hd
  refine ⟨σ, k, K, ?_⟩
  have side : ∀ {i r}, Op c a i r → Bd A.x a (A.T i) z → Bd A.x a (A.T i) t → Side A a dir (A.T i) z t := by
    intro i r h h1 h2
    cases dir
    · exact (hK.ops _ _ _ A.hx s hs ho _ _ hzt i r a h.work).2.2 h2 h1
    · exact (hK.ops _ _ _ A.hx s hs ho _ _ hzt i r a h.work).2.2 h1 h2
  by_cases hbz : Bd A.x a (A.T i0) z
  · exact .inr (.inl (K.now pz rt (side hop hbz bt)))
  have hE := early hop hr pz fun i r hw h1 => by
    by_contra h2
    exact hbz (P1933.same_of hS A hs ho ht hz hop.work hw (not_le.1 h2).le bt h1)
  rcases K.past hE hbz rt fun i r h hlt h1 => by
      have h2 := P1933.same_of hS A hs ho hz ht h.work hop.work hlt.le h1 bt
      exact ⟨h2, side h h1 h2⟩ with h | h
  · exact .inl h
  · exact .inr (.inr h)

end CriticalFK.P1937
