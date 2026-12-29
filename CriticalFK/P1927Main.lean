import CriticalFK.P1927Far
import CriticalFK.P1927Duo
import CriticalFK.P1927Sides

/-! P1927: the main explorations of two stages with one record as a `Duo`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

theorem flag_of {T : EmbeddedDisk M} (hT : DiskGeometry T) {j : ℕ} {s} (h : sd T j = some s) : ∃ t, bs M t = s ∧ .inl t ∉ range T.dart := by
  obtain ⟨q, rfl⟩ := sd_inr hT h
  have hb : bs M (triangleFlag M q) = .inr q := congrArg Sum.inr (P70.triangleOf_triangleFlag M q)
  exact ⟨_, hb, out_slot hT (hb ▸ h)⟩

section Second
variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} (hk' : W'.Ok e r P) (hb : Big e r P)
include hk' hb

/-- Slots before the outer cut (for a ring: not after the ring): omitted far triangles behind them. -/
theorem out_before {x j : ℕ} {s'} (hx : x ≤ W'.base - outerCut e r false) (hA : x ≤ W'.step) (hj : j < (W'.main.state x).filling.1) (hs : sd (W'.main.state x) j = some s') :
    ∃ t', bs M' t' = s' ∧ OutS W W' e r P t' := by
  have w := mainW hk'
  have c := hk'.cuts
  rcases w.prov (Nat.zero_le x) (by omega) hj hs with ⟨y, -, h1, t, h3, h2⟩ | ⟨i, h1, h2, -⟩
  · exact ⟨t, h3, outs_main hk' hb (by omega) (by omega) (.inl (by omega)) h2⟩
  · rw [main0 hk'] at h1 h2
    obtain ⟨t, h3, h4⟩ := flag_of hk'.geo h2
    exact ⟨t, h3, outs_disk hk' hb h4⟩

/-- Between the ring and the outer cut: outside of the window everything is omitted far. -/
theorem out_after_ring (hp : e.kind = .positive) {x j : ℕ} {s'} (h1 : W'.step < x) (hx : x ≤ W'.base - outerCut e r false) (hj : j < (W'.main.state x).filling.1)
    (hs : sd (W'.main.state x) j = some s') (hL : W'.trace.height x - j < W'.label e - seamFar e P ∨ W'.label e + seamFar e P ≤ W'.trace.height x - j) :
    ∃ t', bs M' t' = s' ∧ OutS W W' e r P t' := by
  have w := mainW hk'
  have c := hk'.cuts
  obtain ⟨l, g, D⟩ := ring_data hk' hb hp
  have cl := hk'.clear x (fun _ => ⟨h1, hx⟩) (fun h => by rw [hp] at h; cases h)
  have b1 := to_int cl.1
  have b2 := to_int cl.2
  have cl' := hk'.clear (W'.step+1) (fun _ => ⟨by omega, by omega⟩) (fun h => by rw [hp] at h; cases h)
  have b3 := to_int cl'.1
  have b4 := to_int cl'.2
  have bg := hb.far
  have bn := hb.near
  have dl := D.room
  have dr := D.room'
  rcases w.prov (show W'.step + 1 ≤ x from h1) (by omega) hj hs with ⟨y, h2, h3, t, h5, h4⟩ | ⟨i, h2, h3, h4⟩
  · exact ⟨t, h5, outs_main hk' hb (by omega) (by omega) (.inl (by omega)) h4⟩
  · have key : W'.trace.height (W'.step+1) - i < W'.label e - seamFar e P ∨ W'.label e + seamFar e P ≤ W'.trace.height (W'.step+1) - i := by
      rcases h4 with ⟨rfl, rfl⟩ | ⟨-, h5, h6, h7⟩
      · exact hL
      · rcases Nat.eq_zero_or_pos j with rfl | h8
        · have := h7 rfl; omega
        · have := h6 h8; omega
    rcases slot_from (w.geo _ D.lt.le) (w.step _ D.lt) h2 h3 with ⟨⟨t, h5, h6⟩, -⟩ | ⟨i', h5, h6, h7, -⟩
    · obtain ⟨m, b, h7, h8, i', h9, h10, h11⟩ := D.new t h6 (h5 ▸ sd_mem h3)
      cases sd_inj (w.geo (W'.step+1) D.lt) h2 h9 h3 (h5 ▸ h10)
      refine ⟨t, h5, outs_place hk' hb D h7 h8 ?_⟩
      omega
    · exact out_before hk' hb (by omega) le_rfl h6 h7
end Second

section Both
variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

/-- The slots of the window behind the ring: recorded, or omitted near. -/
theorem ring_window (hb : Big e r P) (tw : Twins W W' e r P R) (hp : e.kind = .positive) {j j' : ℕ} {s s'} (hj : j < (W.main.state (W.base - outerCut e r false)).filling.1)
    (hj' : j' < (W'.main.state (W'.base - outerCut e r false)).filling.1) (hs : sd (W.main.state (W.base - outerCut e r false)) j = some s)
    (hs' : sd (W'.main.state (W'.base - outerCut e r false)) j' = some s')
    (hL : W.trace.height (W.base - outerCut e r false) - j - W.label e = W'.trace.height (W'.base - outerCut e r false) - j' - W'.label e)
    (h1 : W.label e - seamFar e P ≤ W.trace.height (W.base - outerCut e r false) - j) (h2 : W.trace.height (W.base - outerCut e r false) - j < W.label e + seamFar e P) :
    V (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) s s' := by
  obtain ⟨l, g, D⟩ := ring_data tw.ok hb hp
  obtain ⟨l', g', D'⟩ := ring_data tw.ok' hb hp
  have bg := hb.far
  have bn := hb.near
  have back : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → ∀ {l g}, RingData W e P l g → ∀ {j s}, j < (W.main.state (W.base - outerCut e r false)).filling.1 →
      sd (W.main.state (W.base - outerCut e r false)) j = some s → W.label e - seamFar e P ≤ W.trace.height (W.base - outerCut e r false) - j →
      W.trace.height (W.base - outerCut e r false) - j < W.label e + seamFar e P →
      ∃ m : ℕ, (m:ℤ) = W.label e + g - (W.trace.height (W.base - outerCut e r false) - j) ∧ (∀ b, ∃ t, W.Seam e (basePos l m) b t ∧ ((∃ u, tutteNext M (.inl t) = .inl u) ↔ b = true) ∧ bs M t = s) ∧
        ∃ i, 1 ≤ i ∧ i < (W.main.state (W.step+1)).filling.1 ∧ sd (W.main.state (W.step+1)) i = some s ∧ W.trace.height (W.step+1) - i = W.trace.height (W.base - outerCut e r false) - j := by
    intro n M W hk l g D j s hj hs h1 h2
    have w := mainW hk
    have c := hk.cuts
    have p := hk.past hp
    have d1 := D.room
    have d2 := D.room'
    have clr : ∀ x, W.step < x → x ≤ W.base - outerCut e r false → ext e P < W.trace.height x - W.label e ∧ ext e P < W.label e - W.trace.floor x := fun x h3 h4 =>
      have cl := hk.clear x (fun _ => ⟨h3, h4⟩) (fun h => by rw [hp] at h; cases h)
      ⟨to_int cl.1, to_int cl.2⟩
    have ps := w.persist (u := W.step+1) (v := W.base - outerCut e r false) p.1 (by omega) (L := W.trace.height (W.base - outerCut e r false) - j) fun x h3 h4 => by
      have := clr x h3 h4; omega
    rw [show (W.trace.height (W.base - outerCut e r false) - (W.trace.height (W.base - outerCut e r false) - j)).toNat = j by omega, hs] at ps
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m:ℤ) = W.label e + g - (W.trace.height (W.base - outerCut e r false) - j) := ⟨(W.label e + g - (W.trace.height (W.base - outerCut e r false) - j)).toNat, by omega⟩
    have c1 := clr (W.step+1) (by omega) p.1
    have pr := w.per (W.step+1) D.lt
    refine ⟨m, hm, fun b => ?_, _, ?_, ?_, ps.symm, by omega⟩
    · obtain ⟨t, h3, h3', i, h4, h5, h6⟩ := D.old m (by omega) (by omega) b
      refine ⟨t, h3, h3', Option.some.inj (h5.symm.trans ?_)⟩
      rw [ps]; congr 1; omega
    all_goals omega
  obtain ⟨m, hm, q1, i, i0, i1, i2, i3⟩ := back tw.ok D hj hs h1 h2
  obtain ⟨m', hm', q1', i', i0', i1', i2', i3'⟩ := back tw.ok' D' hj' hs' (by omega) (by omega)
  have d1 := D.room
  have d2 := D.room'
  have d1' := D'.room
  have d2' := D'.room'
  have e0 : (m:ℤ) - g = m' - g' := by omega
  by_cases hn : W.label e - seamNear e P ≤ W.trace.height (W.base - outerCut e r false) - j ∧ W.trace.height (W.base - outerCut e r false) - j < W.label e + seamNear e P
  · refine .inr (.inl ⟨?_, .inl ?_⟩)
    · rw [← sd_trace i2]; exact ring_near hb hp i0 i1 (by omega)
    · obtain ⟨t, h3, -, h4⟩ := q1' false
      refine ⟨t, h4, .inr (.inr ⟨_, false, ?_, ?_, h3⟩)⟩
      · rw [D'.seam]; exact basePos_le (by dsimp only; omega)
      · rw [D'.seam]; exact basePos_le (by dsimp only; omega)
  · left
    obtain ⟨t, h3, h5, h4⟩ := q1 false
    obtain ⟨t', h3', h5', h4'⟩ := q1' false
    suffices key : ∀ b t t', W.Seam e (basePos l m) b t → W'.Seam e (basePos l' m') b t' → Rel W W' e r P t t' by
      refine ⟨t, t', ⟨key _ _ _ h3 h3', key _ _ _ (D.sm _ _ _ h3) (D'.sm _ _ _ h3'), sim_bits ?_ h5 h5'⟩, h4, h4'⟩
      have w := mainW tw.ok
      have w' := mainW tw.ok'
      have o1 := slot_occ (w.geo _ D.lt) (h4 ▸ i2)
      have o2 := slot_occ (w'.geo _ D'.lt) (h4' ▸ i2')
      rw [w.blues _ D.lt, main0 tw.ok, tw.blue] at o1
      rw [w'.blues _ D'.lt, main0 tw.ok'] at o2
      exact decide_eq_decide.1 (o1.trans o2.symm)
    clear h3 h3' h4 h4' h5 h5' t t'
    intro b t t' h3 h3'
    have cor : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M} {l g}, RingData W e P l g → ∀ c, W.corner e P c = if c then g + seamNear e P else g - seamFar e P := by
      intro n M W l g D c; unfold Stage.corner; rw [D.seam]
    rcases lt_or_ge (W.trace.height (W.base - outerCut e r false) - j) (W.label e) with h5 | h5
    · have a1 := cor D true
      have a2 := cor D' true
      simp only [ite_true] at a1 a2
      refine corner_rel tw hp (c := true) (j := m - (g + seamNear e P)) (b := b) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
      · rw [a1, D.seam]; dsimp only; omega
      · rw [a1, D.seam]; dsimp only; omega
      · rw [a2, D'.seam]; dsimp only; omega
      · rw [a1, D.seam]; dsimp only; rwa [show g + seamNear e P + (m - (g + seamNear e P)) = m by omega]
      · rw [a2, D'.seam]; dsimp only; rwa [show g' + seamNear e P + (m - (g + seamNear e P)) = m' by omega]
    · have a1 := cor D false
      have a2 := cor D' false
      simp only [Bool.false_eq_true, ite_false] at a1 a2
      refine corner_rel tw hp (c := false) (j := m - (g - seamFar e P)) (b := b) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
      · rw [a1, D.seam]; dsimp only; omega
      · rw [a1, D.seam]; dsimp only; omega
      · rw [a2, D'.seam]; dsimp only; omega
      · rw [a1, D.seam]; dsimp only; rwa [show g - seamFar e P + (m - (g - seamFar e P)) = m by omega]
      · rw [a2, D'.seam]; dsimp only; rwa [show g' - seamFar e P + (m - (g - seamFar e P)) = m' by omega]
end Both

end CriticalFK.P1927
