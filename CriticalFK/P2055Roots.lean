import CriticalFK.P2055Sharp

/-! P2055, part 6: **the two sides of the central loop go to the two sides of the central loop** (`root_mate`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open S10 S11
open K13 (Slice Data Met caller quantum IsRoot rootCaller)
open P1897 (bk)
open P231 (swp Fair)

variable {z a : ℂ} {t : ℝ} {σ σ' : Slice}

/-- A caller sits at the slot of its own number. -/
theorem own_slot (h : P2056.Own σ.1.1) {n : ℕ} (hn : Met σ n) : ∃ s x V, P223.CallerAt K13.depth σ.1.1 σ.1.2.2.1 (callerIndex n).1 s x V ∧
    caller σ n = callerFrom K13.depth σ.1.1 σ.1.2.2.1 (callerIndex n).1 s x := by
  obtain ⟨L, h1, h2⟩ := h
  have hB : P223.GoodB L (K13.alone σ).1 := ⟨fun _ => h1, fun _ => h2⟩
  obtain ⟨c1, c2, c3, c4⟩ := (P223.cand_iff (d := K13.depth) hB (0, n)).1 hn.1.1
  obtain ⟨V, hV⟩ := Option.ne_none_iff_exists'.1 c1
  have e : P223.cwall ((K13.alone σ).1.scalar 0) (callerIndex n).1 = V := by simp only [P223.cwall, selectedWall]; rw [hV]; rfl
  rw [e] at c2 c3
  have em := P223.model_eq (J := (K13.alone σ).1.scalar 0) K13.depth h2 hV ((K13.alone σ).1.roots 0)
    (if (callerIndex n).2.1 then Side.left else Side.right) (callerIndex n).2.2
  exact ⟨_, _, V, ⟨hV, c2, c3, (congrArg (fun C : UnroutedCaller => C.node.present) em).symm.trans c4⟩, rfl⟩

/-- Callers with one domain and one kind sit at one slot. -/
theorem address_one {J : AuxiliaryField} (hJ : Fair J) {r n₁ n₂ : ℕ} {s₁ s₂ : Side} {a₁ a₂ : List ℕ} {W₁ W₂ : S10.Wall} (hR : P1896.Rooted J r)
    (h₁ : P223.CallerAt K13.depth J r n₁ s₁ a₁ W₁) (h₂ : P223.CallerAt K13.depth J r n₂ s₂ a₂ W₂)
    (hD : (callerFrom K13.depth J r n₁ s₁ a₁).node.domain = (callerFrom K13.depth J r n₂ s₂ a₂).node.domain)
    (hk : (callerFrom K13.depth J r n₁ s₁ a₁).kind = (callerFrom K13.depth J r n₂ s₂ a₂).kind) : n₁ = n₂ ∧ s₁ = s₂ ∧ a₁ = a₂ := by
  obtain ⟨R, hR, hRp⟩ := hR
  obtain ⟨y, hy⟩ := P1896.exists_frontier hJ h₁
  obtain ⟨i, hi, -⟩ := P201.exists_bl isOpen_univ (mem_univ y)
  exact P1896.address_inj hJ.good hR hRp h₁ h₂ (i := i) (y := y) (by rw [hD]) hy hi (P231.kind_eq hk).1

theorem kind_nil {J : AuxiliaryField} {r n : ℕ} {s : Side} {x : List ℕ} (h : (callerFrom K13.depth J r n s x).kind = 0) : x = [] := by
  by_contra k
  have : (callerFrom K13.depth J r n s x).kind = if Even x.length then 2 else 1 := by show (if x = [] then 0 else _) = _; rw [ite_eq_right k]
  rw [this] at h
  split_ifs at h <;> exact absurd h (by decide)

/-- The central walls correspond. -/
theorem central_mate (ha : a ≠ 0) (h : Fields z a σ.1.1 σ'.1.1) (C : Centre z a σ σ') {W X : S10.Wall} (M : Mated z ha σ.1.1 σ'.1.1 W X) :
    comparisonWalls σ.1.1 σ.1.2.2.1 = some W ↔ comparisonWalls σ'.1.1 σ'.1.2.2.1 = some X := by
  have tr := C.trace
  rw [← symm_image z ha] at tr
  constructor
  · intro hm
    obtain ⟨R, h1, h2⟩ := C.right
    rw [trace_at h1, trace_at hm, ← M.trace] at tr
    rw [h1, wall_one h.nice' (P231.occurs_of h.fair' h1 h2) M.occ' tr]
  · intro hm
    obtain ⟨R, h1, h2⟩ := C.left
    rw [trace_at h1, trace_at hm, M.trace] at tr
    rw [h1, wall_one h.nice (P231.occurs_of h.fair h1 h2) M.occ ((P1917.aff z a ha).symm.injective.image_injective tr.symm)]

theorem mated_window (ha : a ≠ 0) (h : Fields z a σ.1.1 σ'.1.1) {W X : S10.Wall} (M : Mated z ha σ.1.1 σ'.1.1 W X) (s : Side) : sideWindow X s = bk z a (sideWindow W s) := by
  have back : ∀ A : Set Sph, P1917.aff z a ha '' ((P1917.aff z a ha).symm '' A) = A := fun A => by rw [image_image]; simp
  exact P1897.mate_window ha ⟨by rw [M.trace, back], by rw [show X.left = _ from M.side .left, back]; rfl⟩ (P202.valid_of (h.nice.valid false) M.occ)
    (P202.valid_of (h.nice'.valid false) M.occ') s

/-- **Roots go to roots.** -/
theorem root_twin (ha : a ≠ 0) (h : Fields z a σ.1.1 σ'.1.1) (C : Centre z a σ σ') {n n' : ℕ} (T : Twin z a σ σ' n n') (b : Bool) : IsRoot σ b n ↔ IsRoot σ' b n' := by
  obtain ⟨s, x, W, cW, eW⟩ := own_slot h.own T.met
  obtain ⟨s', x', X, cX, eX⟩ := own_slot h.own' T.met'
  have key : (caller σ n).kind = 0 → ((callerIndex n).1 = σ.1.2.2.1 ↔ (callerIndex n').1 = σ'.1.2.2.1) := fun hk => by
    have hk' := T.kind.trans hk
    have hx : x = [] := kind_nil (by rw [← eW]; exact hk)
    have hx' : x' = [] := kind_nil (by rw [← eX]; exact hk')
    subst hx hx'
    have en : (caller σ n).node.domain = sideWindow W s := by rw [eW, P231.caller_node cW.wall]; rfl
    have en' : (caller σ' n').node.domain = sideWindow X s' := by rw [eX, P231.caller_node cX.wall]; rfl
    constructor
    · intro hi
      obtain ⟨Y, M⟩ := wall_mate ha h (P231.occurs_of h.fair cW.wall cW.parity)
      have hY := (central_mate ha h C M).1 (by rw [← hi]; exact cW.wall)
      have cY : P223.CallerAt K13.depth σ'.1.1 σ'.1.2.2.1 σ'.1.2.2.1 s [] Y := ⟨hY, ((h.nice'.valid false).1 Y M.occ').2.1, .inl rfl, rfl⟩
      exact (address_one h.fair' C.right cX cY (by rw [← eX, T.dom, en, P231.caller_node hY, ← mated_window ha h M s]; rfl) rfl).1
    · intro hi
      obtain ⟨Y, M⟩ := wall_back ha h (P231.occurs_of h.fair' cX.wall cX.parity)
      have hY := (central_mate ha h C M).2 (by rw [← hi]; exact cX.wall)
      have cY : P223.CallerAt K13.depth σ.1.1 σ.1.2.2.1 σ.1.2.2.1 s' [] Y := ⟨hY, ((h.nice.valid false).1 Y M.occ).2.1, .inl rfl, rfl⟩
      refine (address_one h.fair C.left cW cY (bk_inj (z := z) ha ?_) rfl).1
      rw [← eW, ← T.dom, en', P231.caller_node hY, mated_window ha h M s']; rfl
  unfold IsRoot
  rw [T.kind, T.mean]
  exact ⟨fun ⟨_, h2, h3, h4⟩ => ⟨T.met', h2, (key h2).1 h3, h4⟩, fun ⟨_, h2, h3, h4⟩ => ⟨T.met, h2, (key h2).2 h3, h4⟩⟩

theorem mean_zero4 {W : S10.Wall} {s : Side} : (∃ k : ℤ, baseMean W s = 4 * k) ↔ P705.Zero4 (W.datum s) := by
  have hg := P202.heightGap_pos'.ne'
  unfold baseMean P705.Zero4
  exact exists_congr fun k => by rw [div_eq_iff hg]

/-- One root of each colour. -/
theorem root_one (hJ : Fair σ.1.1) (hR : P1896.Rooted σ.1.1 σ.1.2.2.1) (o : P2056.Own σ.1.1) {b : Bool} {n m : ℕ} (hn : IsRoot σ b n) (hm : IsRoot σ b m) : n = m := by
  obtain ⟨n1, n2, n3, n4⟩ := hn
  obtain ⟨m1, m2, m3, m4⟩ := hm
  obtain ⟨s, x, W, cW, eW⟩ := own_slot o n1
  obtain ⟨s', x', X, cX, eX⟩ := own_slot o m1
  have hx : x = [] := kind_nil (by rw [← eW]; exact n2)
  have hx' : x' = [] := kind_nil (by rw [← eX]; exact m2)
  subst hx hx'
  have hw : W = X := by
    have h1 := cW.wall; have h2 := cX.wall
    rw [n3] at h1; rw [m3] at h2
    exact Option.some.inj (h1.symm.trans h2)
  subst hw
  have e1 : (caller σ n).node = swp σ.1.1 W s [] := by rw [eW, P231.caller_node cW.wall]
  have e2 : (caller σ m).node = swp σ.1.1 W s' [] := by rw [eX, P231.caller_node cX.wall]
  have hs : s' = s := by
    refine (P209.side_cases s s').resolve_right fun k => ?_
    have q := P1827.zero4_opp cW.parity s
    rw [← k, ← mean_zero4, ← mean_zero4] at q
    rw [e1] at n4; rw [e2] at m4
    have n4' : (∃ k : ℤ, baseMean W s = 4 * k) ↔ b = true := n4
    have m4' : (∃ k : ℤ, baseMean W s' = 4 * k) ↔ b = true := m4
    rw [n4', m4'] at q
    exact iff_not_self q
  subst hs
  exact slot_one hJ hR n1 m1 (by rw [e1, e2]) (n2.trans m2.symm)

theorem rootCaller_eq (hJ : Fair σ.1.1) (hR : P1896.Rooted σ.1.1 σ.1.2.2.1) (o : P2056.Own σ.1.1) {b : Bool} {n : ℕ} (hn : IsRoot σ b n) : rootCaller σ b = n :=
  root_one hJ hR o (Nat.sInf_mem (s := {n | IsRoot σ b n}) ⟨n, hn⟩) hn

end CriticalFK.P2055
#print axioms CriticalFK.P2055.root_twin
#print axioms CriticalFK.P2055.rootCaller_eq
