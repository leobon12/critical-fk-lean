import CriticalFK.P1927After

/-! P1927, kind `.negative`: the starting polygons of the two helpers: a slot at the signed distance `k` from the label. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

theorem mod_cases {z q : ℤ} (h1 : -q ≤ z) (h2 : z < q) : z % q = if 0 ≤ z then z else z + q := by
  split_ifs with h
  · exact Int.emod_eq_of_lt h h2
  · rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Slot `z`, for `z` in one of the two first turns. -/
theorem slot_at {T : EmbeddedDisk M} {z : ℤ} {j : ℕ} (hj : j < T.filling.1) (h : (j:ℤ) = z ∨ (j:ℤ) = z + T.filling.1) : slotAt T z = sd T j := by
  have e : z % (T.filling.1 : ℤ) = j := by
    rw [mod_cases (by omega) (by omega)]; split_ifs <;> omega
  unfold slotAt sd
  rw [e, Int.toNat_natCast]

section Used
variable {W : Stage M} {e : PassageCase} {r P : ℝ}

theorem used_near (hb : Big e r P) {m : ℕ} (hm : m < W.used.filling.1) (h1 : |(m:ℤ) - W.slot| ≤ 2 * (osc e P + dsp e P)) (h2 : 2 * (osc e P + dsp e P) ≤ W.slot)
    (h3 : (W.slot : ℤ) + 2 * (osc e P + dsp e P) + 1 ≤ W.used.filling.1) : W.used.slotTrace m ⊆ W.near e r P := by
  intro z hz
  have h0 := hb.osc0
  have h0' := hb.dsp0
  refine .inl (.inl (.inr (.inl (mem_iUnion₂.2 ⟨m, ⟨hm, ?_⟩, hz⟩))))
  have key : ∀ j : ℕ, (j:ℤ) ≤ 2 * (osc e P + dsp e P) → (j:ℝ) ≤ 2*((e.regime.v:ℝ)*P) := fun j hj => by
    have h4 := band_real hb (z := (j:ℤ)) (by rw [abs_of_nonneg (by omega)]; exact hj)
    rw [abs_of_nonneg (by positivity)] at h4
    exact_mod_cast h4
  refine key _ ?_
  rw [abs_le] at h1
  rw [Nat.mod_eq_of_lt (show W.slot < W.used.filling.1 by omega)]
  rcases le_or_gt W.slot m with h4 | h4
  · refine (Nat.cast_le.2 (min_le_left _ _)).trans ?_
    rw [show m + (W.used.filling.1 - W.slot) = (m - W.slot) + W.used.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · refine (Nat.cast_le.2 (min_le_right _ _)).trans ?_
    rw [show W.slot + (W.used.filling.1 - m) = (W.slot - m) + W.used.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- Near the label the slots of the disk in use are slots of the starting polygon. -/
theorem arc_int (hk : W.Ok e r P) (hb : Big e r P) (hp : e.kind = .negative) {k : ℤ} (h : |k| ≤ seamFar e P) {m : ℕ} (hm : (m:ℤ) = W.slot + k) :
    m < W.used.filling.1 ∧ slotAt W.poly (W.offset + k) = sd W.used m := by
  have D := used_data hk hb hp
  have dl := D.left
  have dr := D.right
  have h' := abs_le.1 h
  have hm' : m < W.used.filling.1 := by omega
  refine ⟨hm', (hk.arc k ?_).trans (slot_at hm' (.inl hm))⟩
  have h1 : (seamFar e P : ℝ) ≤ (e.regime.D:ℝ)*P := Nat.floor_le (by
    by_contra h
    have : seamFar e P = 0 := Nat.floor_of_nonpos (not_le.1 h).le
    have := hb.near; omega)
  have h2 : ((|k| : ℤ) : ℝ) ≤ ((seamFar e P : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h2
  linarith

/-- A base whose side lies in the cell of a disk belongs to the disk. -/
theorem base_in_cell {K : EmbeddedDisk M} (hK : DiskGeometry K) (hp : 0 < K.filling.1) {q : TutteTriangle M} (h : tutteSideTrace M (.inr q) ⊆ K.cell) : .inr q ∈ range K.dart := by
  have hb : bs M (triangleFlag M q) = .inr q := congrArg Sum.inr (P70.triangleOf_triangleFlag M q)
  by_cases ht : .inl (triangleFlag M q) ∈ range K.dart
  · rw [← hb]; exact (has_seam hK ht).2
  -- a point in the interior of the base
  obtain ⟨p, h1, h2⟩ : ∃ p : Triangle, barycentric p (bi M (triangleFlag M q)) = 0 ∧ ∀ j, j ≠ bi M (triangleFlag M q) → barycentric p j ≠ 0 := by
    unfold bi
    split_ifs
    · refine ⟨⟨(1/2, 0), by norm_num, by norm_num, by norm_num⟩, by simp [barycentric], fun j hj => ?_⟩
      fin_cases j <;> simp_all [barycentric] <;> norm_num
    · refine ⟨⟨(1/2, 1/2), by norm_num, by norm_num, by norm_num⟩, by simp [barycentric]; norm_num, fun j hj => ?_⟩
      fin_cases j <;> simp_all [barycentric]
  have hx : flagInclusion M.1.val (triangleFlag M q) p ∈ tutteSideTrace M (.inr q) := hb ▸ on_base h1
  obtain ⟨i, hi⟩ := mem_iUnion.1 (rim_of_flag hK ht ⟨⟨p, rfl⟩, h hx⟩)
  obtain ⟨a, ha⟩ := bd_exists K.filling.2 hp i
  rw [slotTrace_some ha] at hi
  obtain ⟨q₂, hq₂⟩ := sd_inr hK (sd_some (T := K) ha)
  have hb₂ : bs M (triangleFlag M q₂) = .inr q₂ := congrArg Sum.inr (P70.triangleOf_triangleFlag M q₂)
  rw [hq₂, ← hb₂, base_sides] at hi
  have mem : .inr q₂ ∈ range K.dart := ⟨a, hq₂⟩
  have key : ∀ u, bs M u = .inr q₂ → (∃ z, flagInclusion M.1.val u z = flagInclusion M.1.val (triangleFlag M q) p) → .inr q ∈ range K.dart := by
    rintro u hu ⟨z, hz⟩
    rcases (side_unique h1 h2 hz.symm).2 with rfl | rfl
    · rw [← hb, hu]; exact mem
    · have h3 := other_eq (M := M) (triangleFlag M q)
      rw [hu, hb] at h3
      have h4 := mem_flip hK mem
      rwa [h3, P70.tutteFlip_involutive] at h4
  rcases hi with ⟨z, -, hz⟩ | ⟨z, -, hz⟩
  · exact key _ hb₂ ⟨z, hz⟩
  · exact key _ ((congrArg Sum.inr (P70.triangleOf_seam M _)).trans hb₂) ⟨z, hz⟩

theorem poly_base (hk : W.Ok e r P) (hp : 0 < W.used.filling.1) {q} (h : .inr q ∈ range W.poly.dart) : .inr q ∈ range W.used.dart := by
  obtain ⟨a, ha⟩ := h
  exact base_in_cell (used_geo hk) hp (ha ▸ (trace_cell W.poly a).trans hk.polyCell)
end Used

section Both
variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord} (hb : Big e r P) {tw : Twins W W' e r P R}
  {S : ℕ → TutteSide M → TutteSide M' → Prop} (H : MainDuo tw S) (hp : e.kind = .negative)
include hb H hp

/-- Slots of the two disks in use at the same place, near the label. -/
theorem used_V {k : ℤ} (h : |k| ≤ seamFar e P) {m m' : ℕ} (hm : (m:ℤ) = W.slot + k) (hm' : (m':ℤ) = W'.slot + k) {s s'} (hs : sd W.used m = some s) (hs' : sd W'.used m' = some s') :
    V (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) s s' := by
  have h' := abs_le.1 h
  have bg := hb.far
  have bn := hb.near
  have back : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → ∀ {m : ℕ} {s}, (m:ℤ) = W.slot + k → sd W.used m = some s →
      ∃ j < (W.main.state (W.base + outerCut e r true)).filling.1, sd (W.main.state (W.base + outerCut e r true)) j = some s ∧ W.trace.height (W.base + outerCut e r true) - j = W.label e - 1 - k := by
    intro n M W hk m s hm hs
    have w := mainW hk
    have D := used_data hk hb hp
    have dl := D.left
    have dr := D.right
    obtain ⟨p, q, -⟩ := hk.future hp
    obtain ⟨j, h1, h2, h3⟩ := D.slot m (by omega)
    have clr : ∀ x, W.base + outerCut e r true ≤ x → x ≤ W.step → ext e P < W.trace.height x - W.label e ∧ ext e P < W.label e - W.trace.floor x := fun x h3 h4 =>
      have cl := hk.clear x (fun h => by rw [hp] at h; cases h) (fun _ => ⟨h3, h4⟩)
      ⟨to_int cl.1, to_int cl.2⟩
    have ps := w.persist p q (L := W.label e - 1 - k) fun x h3 h4 => by have := clr x h3 h4; omega
    have c := clr _ le_rfl p
    have pr := w.per (W.base + outerCut e r true) (by omega)
    rw [show (W.trace.height W.step - (W.label e - 1 - k)).toNat = j by omega, h2, hs] at ps
    exact ⟨_, by omega, ps.symm, by omega⟩
  obtain ⟨j, h1, h2, h3⟩ := back tw.ok hm hs
  obtain ⟨j', h1', h2', h3'⟩ := back tw.ok' hm' hs'
  have c := tw.ok.cuts
  have c' := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  have lc := label_cases W W' e
  have bd := bound_ge hb tw.regular
  have v := H.v₂ _ le_rfl
  rw [show W.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+(outerCut e r true - innerCut e r) = W.base + outerCut e r true by omega,
    show W'.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+(outerCut e r true - innerCut e r) = W'.base + outerCut e r true by omega] at v
  exact v _ s s' ⟨j, j', h1, h1', h2, h2', rfl, by omega⟩

/-- Slots of the second disk in use away from the label. -/
theorem used_cls {m : ℕ} (hm : m < W'.used.filling.1) {s'} (hs : sd W'.used m = some s') (h : (seamFar e P : ℤ) < |(m:ℤ) - W'.slot|) :
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  have D := used_data tw.ok' hb hp
  obtain ⟨p, q, -⟩ := tw.ok'.future hp
  obtain ⟨j, h1, h2, h3⟩ := D.slot m hm
  refine before_loss hb H hp p le_rfl h1 (h2.trans hs) ?_
  rcases le_abs'.1 (show (seamFar e P : ℤ) + 1 ≤ _ from h) with h4 | h4 <;> omega

/-- Slots of the second starting polygon away from the label. -/
theorem poly_cls (N : InnerNums W.run W'.run W.offset W'.offset (helperInner e r) (helperOuterCut e r) (recordBound e P) (osc e P) (dsp e P)) {j : ℕ} (hj : j < W'.poly.filling.1) {s'} (hs : sd W'.poly j = some s') (h : ∀ k : ℤ, |k| ≤ seamFar e P → (j:ℤ) ≠ W'.offset + k ∧ (j:ℤ) ≠ W'.offset + k + W'.poly.filling.1) :
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  have D := used_data tw.ok' hb hp
  have dl := D.left
  have dr := D.right
  have gP := tw.ok'.polyGeo
  obtain ⟨t', ht, ht2⟩ := flag_of gP hs
  by_cases hu : .inl t' ∈ range W'.used.dart
  · exact .inl ⟨t', ht, outs_poly tw.ok' hb hu ht2⟩
  · obtain ⟨q, rfl⟩ := sd_inr gP hs
    have h1 := poly_base tw.ok' (by omega) (sd_mem hs)
    rcases behind_last D.geo h1 with ⟨t, h2, h3⟩ | ⟨m, h2, h3⟩
    · rcases same_tri (h2.trans ht.symm) with h4 | h4
      · exact (hu (h4 ▸ h3)).elim
      · exact (hu (h4 ▸ (has_seam D.geo h3).1)).elim
    · refine used_cls hb H hp h2 h3 ?_
      by_contra h4
      have h4 := not_lt.1 h4
      obtain ⟨-, h5⟩ := arc_int tw.ok' hb hp h4 (m := m) (by omega)
      rw [h3] at h5
      have h6 := abs_le.1 h4
      have o := abs_le.1 N.off'
      have pe := N.per'
      rw [tw.ok'.polyPerimeter] at pe
      have bd := bound_ge hb tw.regular
      have b1 := hb.small
      have b2 := hb.near
      have b3 := hb.osc0
      obtain ⟨j₂, h7, h8⟩ : ∃ j₂ : ℕ, j₂ < W'.poly.filling.1 ∧ ((j₂:ℤ) = W'.offset + (m - W'.slot) ∨ (j₂:ℤ) = W'.offset + (m - W'.slot) + W'.poly.filling.1) := by
        rcases le_or_gt 0 (W'.offset + ((m:ℤ) - W'.slot)) with h9 | h9
        · exact ⟨(W'.offset + ((m:ℤ) - W'.slot)).toNat, by omega, by omega⟩
        · exact ⟨(W'.offset + ((m:ℤ) - W'.slot) + W'.poly.filling.1).toNat, by omega, by omega⟩
      rw [slot_at h7 h8] at h5
      cases sd_inj gP hj h7 hs h5
      have := h _ h4
      omega
end Both

end CriticalFK.P1927
