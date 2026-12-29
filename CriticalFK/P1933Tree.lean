import CriticalFK.P1933Line

/-! P1933: the callers of two neighbours stand in one line (`tree_of`). If they part at a caller, one of the two slots goes first, into the child of a bridge; it stands strictly above the
paired slot, so its neighbour (`P1885.Keep.ops`) goes at the same operation: contradiction. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1933
open I01 S08 P1649 P872 P873 P1514 P1801 P1884 P1885
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen)
open P1800 (labels labels_mem port_mem)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump Under Occurs)

variable {c : FiniteChartCode} {A : Smp c} {v w δ k : ℕ} {n a b h : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample}

theorem suc_mem (h : Suc c A.x A.P A.m s v w) : v ∈ A.L s ∧ w ∈ A.L s := by
  unfold Suc at h
  split_ifs at h
  · obtain ⟨_, _, h1, h2, -⟩ := h; exact ⟨lab h1, lab h2⟩
  · obtain ⟨_, _, h1, h2, -⟩ := h; exact ⟨lab h2, lab h1⟩

/-- The neighbour of a slot which is not one of the two lowest on its side. -/
theorem adj_on (H : Alive x n) {T : ℕ} {σ : F14.Side} {g : ℕ} (hg : 2 ≤ g) (h : On x n T σ g v) (hA : Adj x n T v w ∨ Adj x n T w v) :
    IsA x n T w ∨ ∃ g', On x n T σ g' w ∧ g ≤ g' + 1 := by
  have hy : ∀ {y}, Cd x n T y v → y = if σ = .left then -((g : ℤ) + 1) else (g : ℤ) + 1 := by
    rintro y (⟨-, h1⟩ | ⟨g', h1, h2⟩ | ⟨g', h1, h2⟩ | ⟨h1, -⟩)
    · exact (h.not_t H h1).elim
    · obtain ⟨rfl, rfl⟩ := h.uniq H h1; rw [ite_eq_left rfl]; exact h2
    · obtain ⟨rfl, rfl⟩ := h.uniq H h1; rw [ite_eq_right (by simp)]; exact h2
    · exact (h.not_a H h1).elim
  obtain ⟨y, y', hv, hw, hyy⟩ : ∃ y y', Cd x n T y v ∧ Cd x n T y' w ∧ (y' = y + 1 ∨ y = y' + 1) := by
    rcases hA with ⟨y, h1, h2⟩ | ⟨y, h1, h2⟩
    · exact ⟨y, _, h1, h2, .inl rfl⟩
    · exact ⟨_, y, h2, h1, .inr rfl⟩
  have h0 := hy hv
  rcases hw with ⟨h1, -⟩ | ⟨g', h1, h2⟩ | ⟨g', h1, h2⟩ | ⟨h1, -⟩
  · split_ifs at h0 <;> omega
  · cases σ
    · rw [ite_eq_left rfl] at h0; exact .inr ⟨g', h1, by omega⟩
    · rw [ite_eq_right (by simp)] at h0; omega
  · cases σ
    · rw [ite_eq_left rfl] at h0; omega
    · rw [ite_eq_right (by simp)] at h0; exact .inr ⟨g', h1, by omega⟩
  · exact .inl h1

/-- **What a bridge gives to a child, it takes together with its neighbours.** -/
theorem gone_too (hop : Op c n i r) (hr : r.isJump = true) {p : ℕ} (hd : ∃ d, mosaicCaller A.x (child n p) = some d) (hT : A.T i = birthStep A.x n p)
    (hv : v ∈ rim A.x (child n p)) (hbv : Bd A.x n (A.T i) v) (hA : Adj A.x n (A.T i) v w ∨ Adj A.x n (A.T i) w v) : ¬ Bd A.x n (A.U i) w := by
  obtain ⟨H, hlt, -, hU⟩ := hop.states A
  have hring : ¬ isRing r = true := by
    intro hr'
    obtain ⟨z, e, σ, runs, -, k2, k3, -⟩ := inner_slot A hop.1 hr'
    rw [hop.2.1] at k2
    obtain ⟨e', h1, -, h2, -⟩ := child_rel H hd
    rw [← hT, k2] at h1
    cases h1
    exact h2 _ _ k3 _ _ (rim_caller hv).2 hbv
  obtain ⟨e, σ, k, -, -, g1, g2, -, u, u1, u2⟩ := bridge_low A hop hT hd hr hring
  obtain ⟨p0, hp0⟩ := P1805.place_rim hv
  obtain ⟨h1, h2⟩ := (g2 _ _).1 hp0
  intro hw
  rcases adj_on H (by split_ifs <;> omega) h2 hA with h3 | ⟨g', h3, h4⟩
  · exact h3.gone H hlt hw
  · have := u1.order H hlt.le hU h3 u2 hw
    split_ifs at h4 <;> omega

/-- The two neighbours do not go into two children of one caller. -/
theorem no_part (hS : Steady c) (hK : Keep c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true)
    (hvw : Suc c A.x A.P A.m s v w ∨ Suc c A.x A.P A.m s w v) {p : ℕ} (hop : Op c n i r) (hr : r.isJump = true) (hop' : Op c n j r')
    (hd : ∃ d, mosaicCaller A.x (child n p) = some d) (hT : A.T i = birthStep A.x n p) (hlt : A.T i < A.T j)
    (hv : v ∈ rim A.x (child n p)) (hbv : Bd A.x n (A.T i) v) (hbw : Bd A.x n (A.T j) w) : False := by
  obtain ⟨H, hl, -, -⟩ := hop.states A
  have hm : v ∈ A.L s ∧ w ∈ A.L s := hvw.elim suc_mem fun h => (suc_mem h).symm
  have hbw' := same_of hS A hs ho hm.1 hm.2 hop.work hop'.work hlt.le hbv hbw
  have hA : Adj A.x n (A.T i) v w ∨ Adj A.x n (A.T i) w v :=
    hvw.imp (fun h => (hK.ops _ _ _ A.hx s hs ho _ _ h i r n hop.work).2.2 hbv hbw') fun h => (hK.ops _ _ _ A.hx s hs ho _ _ h i r n hop.work).2.2 hbw' hbv
  exact gone_too hop hr hd hT hv hbv hA (Bd.mid H hl.le (last_le A hop hop'.work hlt) hbw' hbw)

theorem tree_of (hN : P865.Chains c) (hS : Steady c) (hK : Keep c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true)
    (hvw : Suc c A.x A.P A.m s v w) (ha : Occurs (P865.reqs c) a) (hb : Occurs (P865.reqs c) b)
    (hLv : Liv c A.x A.P A.m a v) (hLw : Liv c A.x A.P A.m b w) : Under a b ∨ Under b a := by
  obtain ⟨hv, hw⟩ := suc_mem hvw
  obtain ⟨h, G⟩ := home hS A hs ho hv ha hLv
  have h1 := G.under v hv a ha hLv
  have h2 := G.under w hw b hb hLw
  by_contra hne
  push Not at hne
  -- the place where they part
  obtain ⟨n, p, q, hpq, hn, h3, h4⟩ : ∃ n p q, p ≠ q ∧ Under h n ∧ Under (child n p) a ∧ Under (child n q) b := by
    clear hLv hLw ha hb
    induction h1 with
    | refl => exact (hne.1 h2).elim
    | @tail u v hu hv ih =>
      obtain ⟨p, rfl⟩ := hv
      by_cases h5 : Under u b
      · rcases under_strict h5 with rfl | ⟨q, hq⟩
        · exact (hne.2 (.single ⟨p, rfl⟩)).elim
        · exact ⟨u, p, q, fun h => hne.1 (h ▸ hq), hu, .refl, hq⟩
      · obtain ⟨n, p', q, g1, g2, g3, g4⟩ := ih ⟨h5, fun h => hne.2 (h.tail ⟨p, rfl⟩)⟩
        exact ⟨n, p', q, g1, g2, g3.tail ⟨p, rfl⟩, g4⟩
  obtain ⟨⟨da, hda⟩, la⟩ := liv_lies hS A hLv
  obtain ⟨⟨db, hdb⟩, lb⟩ := liv_lies hS A hLw
  have op := ha.up h3
  have oq := hb.up h4
  have on : Occurs (P865.reqs c) n := op.up (.single ⟨p, rfl⟩)
  obtain ⟨i, r, hi, hri, hBi⟩ := born_op hS hN op on A
  obtain ⟨j, r', hj, hrj, hBj⟩ := born_op hS hN oq on A
  obtain ⟨⟨dp, hdp⟩, Ti⟩ := hBi A
  obtain ⟨⟨dq, hdq⟩, Tj⟩ := hBj A
  have H := alive_child hdp
  obtain ⟨dn, hdn⟩ := H.1
  have np : Under n a := .head ⟨p, rfl⟩ h3
  have nq : Under n b := .head ⟨q, rfl⟩ h4
  have bv := (G.below hv hn hdn (lies_up np hda la)).2
  have bw := (G.below hw hn hdn (lies_up nq hdb lb)).2
  have rv := pass_child h3 hda la bv
  have rw' := pass_child h4 hdb lb bw
  have birth : ∀ {p v}, (∃ d, mosaicCaller A.x (child n p) = some d) → v ∈ rim A.x (child n p) → (∃ j, Bd A.x n j v) → Bd A.x n (birthStep A.x n p) v := by
    rintro p v hd hv ⟨l, hl⟩
    obtain ⟨-, -, h5, -⟩ := child_rel H hd
    obtain ⟨h6, h7⟩ := h5 v (rim_caller hv).2
    exact (h6 l (not_lt.1 fun h8 => h7 l h8 hl) hl).1
  have bv := birth ⟨_, hdp⟩ rv bv
  have bw := birth ⟨_, hdq⟩ rw' bw
  rw [← Ti] at bv
  rw [← Tj] at bw
  rcases lt_trichotomy (A.T i) (A.T j) with h5 | h5 | h5
  · exact no_part hS hK A hs ho (.inl hvw) hi hri hj ⟨_, hdp⟩ Ti h5 rv bv bw
  · obtain ⟨e, _, _, e1, e2, -⟩ := birth_data hdp
    obtain ⟨e', _, _, e3, e4, -⟩ := birth_data hdq
    rw [← Ti, h5, Tj, e3] at e1
    cases e1
    exact hpq (P865.child_inj (A.adm.unique _ _ op oq _ _ hdp hdq (by rw [e2, e4])))
  · exact no_part hS hK A hs ho (.inr hvw) hj hrj hi ⟨_, hdq⟩ Tj h5 rw' bw bv

end CriticalFK.P1933
