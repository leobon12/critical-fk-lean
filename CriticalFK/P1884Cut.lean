import CriticalFK.P1884Read
import CriticalFK.P1883Zero

/-! P1884: what one operation takes away (`cut_at`): on each side the slots from the last label of its port on, or nothing if this label is the active slot. And its
port whose first label is the active slot (`root`, `head_act`). One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 S08 P866 P1649 P872 P873 P1514 P1801
open P965 (allEnds endOf sideLen innerBefore)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v v' w w' e e' δ k : ℕ} {n : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

theorem gone_op (A : Smp c) (h : Op c n j r) (hr : r.isSweep = true ∨ isRing r = true) (hk : k = 0 ∨ k = 1) : Gone A.x n (A.T j) (A.U j) k (A.I (j, false, k)) := by
  obtain ⟨H, hlt, ⟨z, hz⟩, ⟨w, hw⟩⟩ := h.states A
  obtain ⟨hj, rfl, -⟩ := h
  rcases hr with hr | hr
  · cases r with
    | sweep a t u =>
      refine gone_of H hlt hz hw (fun v _ => Iff.rfl) hk (.inl (P1684.sweep_get hj k (?_ : _ = some z) (?_ : _ = some w)))
      · rw [show A.T j = _ from firstAt_eq hj] at hz; exact hz
      · rw [show A.U j = _ from lastAt_eq hj] at hw; exact hw
    | _ => cases hr
  · obtain ⟨d, z1, e, hd, k2, k3, k4, k5, k6⟩ := P1683.jump_data A.adm hj rfl (ring_jump hr).1
    cases hz.symm.trans k2
    have hn := P874.requestState_succ hd k3
    rw [show A.U j = A.T j + 1 from k6] at hw hlt ⊢
    cases hw.symm.trans hn
    obtain ⟨z', hz', hpe, -, -, -⟩ := step_data hd k3
    cases k2.symm.trans hz'
    obtain ⟨_, e', _, s, runs, -, h1, -, -, -, hs, -⟩ := P865.ring_read hr (A.valid hj)
    rw [← firstAt_eq hj] at h1
    cases k3.symm.trans h1
    refine gone_of (E := e.after.disk.boundary ++ e.child.boundary) H hlt k2 hn (fun v hv => ?_) hk ?_
    · rw [List.mem_append]
      exact or_iff_left fun h => P961.face_child_new hpe (P799.oldBoundary_of_subset hpe.1.1 fun t ht => ht) hs v h hv
    · have e1 : (readMosaicPiece A.x A.P (P865.reqs c) A.m j r).inputs = if (readMosaicPiece A.x A.P (P865.reqs c) A.m j r).holdsRoot
          then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, k4, k5]; rfl)
      unfold Smp.I
      rw [P1647.interface_eq A.x A.P hj]
      simp only [Bool.false_eq_true, ite_false, e1]
      split_ifs
      · exact .inl rfl
      · exact .inr (by simp)

/-- The first label of a port of an operation is the active slot. -/
theorem head_act (A : Smp c) (hw : Work c A.x j r n) (hk : k = 0 ∨ k = 1) (hv : endOf (A.L (j, false, k)) false = some v) : IsA A.x n (A.T j) v := by
  obtain ⟨hj, rfl, hm, hf⟩ := hw
  have hq : (A.I (j, false, k)).head?.map Prod.fst = some v := by rw [← List.head?_map]; exact hv
  have dep0 : ∀ {z}, mosaicState A.x r.address (A.T j) = some z → Dep A.x r.address (A.T j) (sd k) 0 v → IsA A.x r.address (A.T j) v := by
    rintro z hz (⟨-, h⟩ | ⟨h, -⟩ | ⟨g, h, z', hz', h'⟩)
    · exact h
    · omega
    · have := (List.getElem?_eq_some_iff.1 h').1
      rw [sideLen_eq hz'] at h; omega
  by_cases h0 : ∃ a t, r = .terminal a t
  · obtain ⟨a, t, rfl⟩ := h0
    obtain ⟨z, hz, h1, h2⟩ := stop_read A.hx hj (k := k) (fun h => hf ⟨by rw [h.1]; rfl, h.2⟩) hk
    have h3 := P1802.head_zero A.hx.1 hj (by simp) (k := k) hq
    have h4 := h2 z.frame.active 0 (mem_sideLabels.2 (.inl ⟨rfl, rfl⟩))
    have h5 := at_pos (Thin.sorted (P1802.shape hj (by simp) k)) h3 h4 rfl
    exact ⟨z, hz, (congrArg Prod.fst h5).symm⟩
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hq
    obtain ⟨-, ⟨z, hz⟩, -, -, h | ⟨-, -, h⟩⟩ := P1793.consumer_dep A.hx.1 hj hk (v := u.1) (b := u.2) (List.mem_of_mem_head? hu) fun a h => h0 ⟨_, _, h⟩
    · have h3 := P1802.head_zero A.hx.1 hj h.1 (k := k) hq
      have h5 := at_pos (Thin.sorted (P1802.shape hj h.1 k)) h3 (List.mem_of_mem_head? hu) ((once (A.once.nodup (j, false, k) (mem_prts A (List.ne_nil_of_mem h3))) h3 (List.mem_of_mem_head? hu) rfl) ▸ rfl)
      refine dep0 hz ?_
      have h6 := h.2
      rw [← h5] at h6; exact h6
    · rw [ite_eq_left hq] at h
      exact dep0 hz h

/-- `cut_at` for a port of the kind `Gone`. -/
theorem gone_cut {x : PalmSample} {T U : ℕ} {I : List (ℕ × ℕ)} (G : Gone x n T U k I) (hs : I.Pairwise fun u v => u.2 < v.2) (h0 : ∃ a, (a, 0) ∈ I ∧ IsA x n T a) :
    ∃ ℓ, (I.map Prod.fst).getLast? = some ℓ ∧ (IsA x n T ℓ ∧ (∀ g v, On x n T (sd k) g v → Bd x n U v) ∨
      ∃ h, On x n T (sd k) h ℓ ∧ ∀ g v, On x n T (sd k) g v → (¬ Bd x n U v ↔ h ≤ g)) := by
  obtain ⟨a, ha, hA⟩ := h0
  have hne := List.ne_nil_of_mem ha
  obtain ⟨⟨ℓ, b⟩, hl⟩ : ∃ u, I.getLast? = some u := by
    cases h : I.getLast? with
    | none => exact (hne (List.getLast?_eq_none_iff.1 h)).elim
    | some u => exact ⟨u, rfl⟩
  have hℓ : (ℓ, b) ∈ I := List.mem_of_getLast? hl
  have hle : ∀ {v d}, (v, d) ∈ I → d ≤ b := by
    intro v d hv
    obtain ⟨I', rfl⟩ := List.getLast?_eq_some_iff.1 hl
    rcases List.mem_append.1 hv with h | h
    · exact ((List.pairwise_append.1 hs).2.2 _ h _ (List.mem_singleton_self _)).le
    · simp only [List.mem_singleton, Prod.mk.injEq] at h; exact h.2.le
  refine ⟨ℓ, by rw [List.getLast?_map, hl]; rfl, ?_⟩
  by_cases hb : b = 0
  · subst hb
    cases at_pos hs ha hℓ rfl
    refine .inl ⟨hA, fun g v hv => ?_⟩
    by_contra hU
    obtain ⟨d, hd⟩ := G.back hne v g hv hU
    have := hle hd
    have h1 := at_pos hs hd hℓ (by dsimp only; omega)
    cases h1
    exact hv.not_a G.alive hA
  · obtain ⟨h, h1, h2, h3⟩ := G.mem _ _ hℓ hb
    refine .inr ⟨h, h1, fun g v hv => ⟨fun hU => ?_, fun hg => ?_⟩⟩
    · obtain ⟨d, hd⟩ := G.back hne v g hv hU
      have h4 := hle hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        cases at_pos hs ha hd rfl
        exact hv.not_a G.alive hA
      obtain ⟨g', h5, h6, -⟩ := G.mem _ _ hd hd0
      have := (hv.uniq G.alive h5).2
      omega
    · rcases hg.eq_or_lt with rfl | hg
      · rwa [hv.val h1]
      · exact above G.alive G.lt G.next h1 hv hg h3

/-- The two ports of a bridge. -/
theorem bridge_read (A : Smp c) {a : S12.Address} {ε : ℚ} (hj : (P865.reqs c)[j]? = some (.bridge a ε)) (hk : k = 0 ∨ k = 1) :
    ∃ z e σ m, mosaicState A.x a (A.T j) = some z ∧ (mosaicTrace A.x a)[A.T j]? = some e ∧ e.step = .bridge σ m ∧
      z.frame.active ∉ e.after.disk.boundary ++ e.child.boundary ∧
      A.L (j, false, k) = z.frame.active :: ((z.frame.sideList (sd k)).reverse.filter (· ∉ e.after.disk.boundary ++ e.child.boundary)) := by
  obtain ⟨d, z, e, hd, k2, k3, k4, k5, k6⟩ := P1683.jump_data A.adm hj rfl rfl
  obtain ⟨e', σ, m, hev, hs, -, -⟩ := P865.bridge_kind (A.valid hj)
  obtain rfl : e' = e := by simpa using hev.symm.trans k5
  have g1 := P1802.active_out k2 k3
  refine ⟨z, e', σ, m, k2, k3, hs, g1, ?_⟩
  set E := e'.after.disk.boundary ++ e'.child.boundary
  have e1 : (readMosaicPiece A.x A.P (P865.reqs c) A.m j (.bridge a ε)).inputs = (z.freshSides E).map fun l => l.map fun a => (a.1, 0) := by
    unfold MosaicPiece.inputs; rw [request_eq, k4, k5]; rfl
  have e2 : A.L (j, false, k) = ((sideLabels z.frame (sd k)).filter fun a => a.1 ∉ E).map Prod.fst := by
    unfold Smp.L labels
    rw [P1647.interface_eq A.x A.P hj]
    simp only [Bool.false_eq_true, ite_false, e1]
    rcases hk with rfl | rfl <;> (change (List.map _ (List.filter _ _)).map Prod.fst = _; rw [List.map_map]; rfl)
  rw [e2]
  have : (sideLabels z.frame (sd k)).map Prod.fst = z.frame.active :: (z.frame.sideList (sd k)).reverse := by simp [sideLabels]
  rw [show ((sideLabels z.frame (sd k)).filter fun a => a.1 ∉ E).map Prod.fst = ((sideLabels z.frame (sd k)).map Prod.fst).filter (· ∉ E) by
    rw [List.filter_map]; rfl, this, List.filter_cons_of_pos (by simpa using g1)]

/-- **What an operation takes away.** -/
theorem cut_at (A : Smp c) (h : Op c n j r) (hk : k = 0 ∨ k = 1) (hne : A.I (j, false, k) ≠ []) :
    ∃ ℓ, endOf (A.L (j, false, k)) true = some ℓ ∧ (IsA A.x n (A.T j) ℓ ∧ (∀ g v, On A.x n (A.T j) (sd k) g v → Bd A.x n (A.U j) v) ∨
      ∃ h, On A.x n (A.T j) (sd k) h ℓ ∧ ∀ g v, On A.x n (A.T j) (sd k) g v → (¬ Bd A.x n (A.U j) v ↔ h ≤ g)) := by
  have hq := mem_prts A hne
  by_cases hb : r.isSweep = true ∨ isRing r = true
  · have hbr : ∀ a ε, r ≠ .bridge a ε := by rintro a ε rfl; rcases hb with h | h <;> cases h
    refine gone_cut (gone_op A h hb hk) (Thin.sorted (P1802.shape h.1 hbr k)) ?_
    obtain ⟨u, l, hu⟩ := List.exists_cons_of_ne_nil hne
    have h1 : (A.I (j, false, k)).head?.map Prod.fst = some u.1 := by rw [hu]; rfl
    exact ⟨u.1, P1802.head_zero A.hx.1 h.1 hbr h1, head_act A h.work hk (by rw [← h1, ← List.head?_map]; rfl)⟩
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      refine P1803.bridge_of (h.2.2.resolve_left fun h => hb (.inl h)) fun h => hb (.inr h)
    obtain ⟨H, -, -, -⟩ := h.states A
    obtain ⟨hj, rfl, -⟩ := h
    obtain ⟨z, e', σ, m, k2, k3, hs, g1, e3⟩ := bridge_read A hj hk
    have k6 : A.U j = A.T j + 1 := by obtain ⟨_, _, _, _, _, _, _, _, h⟩ := P1683.jump_data A.adm hj rfl rfl; exact h
    obtain ⟨d, hd⟩ := H.1
    have hn := P874.requestState_succ hd k3
    obtain ⟨z', hz', hpe, -, -, -⟩ := step_data hd k3
    cases k2.symm.trans hz'
    obtain ⟨-, g2, g3, g4⟩ := P1647.bridge_eats hd H.2 k2 k3 hs
    obtain ⟨-, -, -, g5⟩ := bridge_frame hpe hs
    set E := e'.after.disk.boundary ++ e'.child.boundary
    rw [k6, e3]
    change ∃ ℓ, List.getLast? (_ :: _) = _ ∧ _
    have hbd : ∀ {v}, Bd A.x a (A.T j + 1) v ↔ v ∈ e'.after.disk.boundary := fun {v} => ⟨fun ⟨w, h1, h2⟩ => by cases hn.symm.trans h1; exact h2, fun h => ⟨_, hn, h⟩⟩
    have hon : ∀ {σ g v}, On A.x a (A.T j) σ g v ↔ (z.frame.sideList σ)[g]? = some v := fun {σ g v} => ⟨fun ⟨w, h1, h2⟩ => by cases k2.symm.trans h1; exact h2, fun h => ⟨_, k2, h⟩⟩
    have step := fun {s g v} (h : (z.frame.sideList s)[g]? = some v) => P1647.step_side hd H.2 k2 hn h
    by_cases hσ : sd k = σ
    · subst hσ
      obtain ⟨w, hw⟩ : ∃ w, (z.frame.sideList (sd k))[(e'.after.frame.sideList (sd k)).length + 1]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hwE : w ∉ E := (g4 _ _ _ hw).2 ⟨rfl, rfl⟩
      have hmem : w ∈ (z.frame.sideList (sd k)).reverse.filter (· ∉ E) := List.mem_filter.2 ⟨List.mem_reverse.2 (List.mem_of_getElem? hw), by simpa using hwE⟩
      have key : ∀ u ∈ (z.frame.sideList (sd k)).reverse.filter (· ∉ E), u = w := by
        intro u hu
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
        obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.1 h1)
        obtain ⟨-, h3⟩ := (g4 _ g u hg).1 (by simpa using h2)
        rw [h3, hw] at hg; exact (Option.some.inj hg).symm
      refine ⟨w, ?_, .inr ⟨_, hon.2 hw, fun g v hv => ?_⟩⟩
      · have hne := List.ne_nil_of_mem hmem
        rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hne]
        exact congrArg some (key _ (List.getLast_mem hne))
      · rw [show Bd A.x (MosaicRequest.bridge a ε).address (A.T j + 1) v ↔ _ from hbd, step (hon.1 hv)]
        have h1 : v = e'.after.frame.active ↔ g = (e'.after.frame.sideList (sd k)).length := by
          have h2 : On A.x a (A.T j) (sd k) (e'.after.frame.sideList (sd k)).length e'.after.frame.active := hon.2 (by rw [← g5]; congr 1; omega)
          exact ⟨fun h => (hv.uniq H (h ▸ h2)).2, fun h => hv.val (h ▸ h2)⟩
        rw [h1]; omega
    · refine ⟨z.frame.active, ?_, .inl ⟨⟨z, k2, rfl⟩, fun g v hv => hbd.2 ((step (hon.1 hv)).2 (.inl ?_))⟩⟩
      · rw [List.filter_eq_nil_iff.2, List.getLast?_singleton]
        intro u hu
        obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.1 hu)
        have h3 := (g4 _ g u hg).not.2 fun h => hσ h.1
        simpa using h3
      · rw [g3 _ hσ]; exact (List.getElem?_eq_some_iff.1 (hon.1 hv)).1

/-- **An operation at the same step whose two ports show the active slot.** -/
theorem root (A : Smp c) (h : Op c n i r) : ∃ j rj, Op c n j rj ∧ A.T j = A.T i ∧ (j = i ∨ isRing r = true ∧ isRing rj = true) ∧
    ∀ k, k = 0 ∨ k = 1 → ∃ v, endOf (A.L (j, false, k)) false = some v := by
  obtain ⟨H, hlt, ⟨z, hz⟩, ⟨w, hw⟩⟩ := id (h.states A)
  have plain : ∀ {j rj}, Op c n j rj → rj.isSweep = true ∨ isRing rj = true ∧ (readMosaicPiece A.x A.P (P865.reqs c) A.m j rj).holdsRoot →
      ∀ k, k = 0 ∨ k = 1 → ∃ v, endOf (A.L (j, false, k)) false = some v := by
    intro j rj h hr k hk
    obtain ⟨H, hlt, ⟨z, hz⟩, ⟨w, hw⟩⟩ := h.states A
    have key : ∀ {E}, z.frame.active ∉ E → A.I (j, false, k) = ((z.freshSides E)[k]?).getD [] → ∃ v, endOf (A.L (j, false, k)) false = some v := by
      intro E hE e
      have hm : (z.frame.active, 0) ∈ A.I (j, false, k) := by
        rw [e, show ((z.freshSides E)[k]?).getD [] = (sideLabels z.frame (sd k)).filter fun a => a.1 ∉ E by rcases hk with rfl | rfl <;> rfl]
        exact List.mem_filter.2 ⟨mem_sideLabels.2 (.inl ⟨rfl, rfl⟩), by simpa using hE⟩
      obtain ⟨u, l, hu⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hm)
      exact ⟨u.1, by change (List.map Prod.fst (A.I _)).head? = _; rw [hu]; rfl⟩
    obtain ⟨hj, rfl, -⟩ := h
    rcases hr with hr | ⟨hr, hroot⟩
    · cases rj with
      | sweep a t u =>
        refine key (E := w.disk.boundary) (fun h => IsA.gone H hlt ⟨z, hz, rfl⟩ ⟨w, hw, h⟩) (P1684.sweep_get hj k (?_ : _ = some z) (?_ : _ = some w))
        · rw [show A.T j = _ from firstAt_eq hj] at hz; exact hz
        · rw [show A.U j = _ from lastAt_eq hj] at hw; exact hw
      | _ => cases hr
    · obtain ⟨d, z1, e, hd, k2, k3, k4, k5, -⟩ := P1683.jump_data A.adm hj rfl (ring_jump hr).1
      cases hz.symm.trans k2
      refine key (P1802.active_out k2 k3) ?_
      have e1 : (readMosaicPiece A.x A.P (P865.reqs c) A.m j rj).inputs = if (readMosaicPiece A.x A.P (P865.reqs c) A.m j rj).holdsRoot
          then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        cases rj <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, k4, k5]; rfl)
      unfold Smp.I
      rw [P1647.interface_eq A.x A.P hj]
      simp only [Bool.false_eq_true, ite_false, e1, ite_eq_left hroot]
  by_cases hr : isRing r = true
  · obtain ⟨j, -, rj, h1, h2, h3, h4, h5⟩ := P1883.root_slice A.hx (P865.mem_rings.2 ⟨r, h.1, hr, h.2.1⟩)
    have hrj : isRing rj = true := by
      obtain ⟨d, z1, e, hd, k2, k3, -⟩ := P1683.jump_data A.adm h.1 h.2.1 (ring_jump hr).1
      obtain ⟨g, -⟩ | g := P865.jump_kind A.adm h1 h3 h2 (e := e) (by rw [h4]; exact k3)
      · obtain ⟨-, -, g0⟩ | g := P865.jump_kind A.adm h.1 (ring_jump hr).1 h.2.1 k3
        · rw [hr] at g0; cases g0
        · obtain ⟨_, _, g⟩ := g.1; obtain ⟨_, _, g'⟩ := ‹∃ s k, e.step = F14.Step.bridge s k›; rw [g] at g'; cases g'
      · exact g.2.2
    exact ⟨j, rj, ⟨h1, h2, .inr h3⟩, h4, .inr ⟨hr, hrj⟩, plain ⟨h1, h2, .inr h3⟩ (.inr ⟨hrj, h5⟩)⟩
  · refine ⟨i, r, h, rfl, .inl rfl, ?_⟩
    rcases h.2.2 with hs | hj
    · exact plain h (.inl hs)
    · intro k hk
      obtain ⟨a, ε, rfl⟩ := P1803.bridge_of hj hr
      obtain ⟨_, _, _, _, -, -, -, -, h5⟩ := bridge_read A h.1 hk
      exact ⟨_, by rw [h5]; rfl⟩

end CriticalFK.P1884
