import CriticalFK.P1927Stage
import CriticalFK.P1927Nums

/-! P1927: the disk in use of a loss aperture (kind `.negative`): its slots are old slots of the polygon, with labels. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n : ℕ+} {M : ST1.Decorated n}

theorem to_int' {e : PassageCase} {P : ℝ} {z : ℤ} (h : (e.regime.exterior : ℝ)*P < (z:ℝ)) : ext e P < z := Int.floor_lt.2 h
theorem to_int_abs' {e : PassageCase} {P : ℝ} {z : ℤ} (h : (e.regime.exterior : ℝ)*P < |(z:ℝ)|) : ext e P < |z| :=
  Int.floor_lt.2 (by push_cast; exact h)

/-- The disk in use at a loss aperture. Slot `m` has the label `H - 1 - (m - slot)`. -/
structure UsedData (W : Stage M) (e : PassageCase) (P : ℝ) : Prop where
  geo : DiskGeometry W.used
  le : W.step ≤ W.trace.steps.length
  left : (seamFar e P : ℤ) + 3 ≤ W.slot
  right : (W.slot : ℤ) + seamFar e P + 3 ≤ W.used.filling.1
  slot : ∀ m < W.used.filling.1, ∃ j < (W.main.state W.step).filling.1, sd (W.main.state W.step) j = sd W.used m ∧
    W.trace.height W.step - j = W.label e - 1 - ((m:ℤ) - W.slot)
  back : ∀ j < (W.main.state W.step).filling.1, ∀ s, sd (W.main.state W.step) j = some s →
    (∃ m < W.used.filling.1, sd W.used m = some s ∧ W.trace.height W.step - j = W.label e - 1 - ((m:ℤ) - W.slot)) ∨
    W.step < W.trace.steps.length ∧ (s ∈ range (W.main.state (W.step+1)).dart ∨ tutteSideTrace M s = (W.main.state W.step).slotTrace 0)
  /-- the active edge -/
  root : W.step < W.trace.steps.length → ∀ q, .inr q ∈ range (W.main.state W.step).dart → .inr q ∉ range (W.main.state (W.step+1)).dart →
    .inr q ∉ range W.used.dart → ∃ j < (W.main.state W.step).filling.1, sd (W.main.state W.step) j = some (.inr q) ∧
      (W.trace.height W.step - j < W.label e - seamFar e P - 1 ∨ W.label e + seamFar e P - 1 < W.trace.height W.step - j)
  anchor : ∀ L v, W.trace.apertureSlot W.step L = some v → v < W.used.filling.1 ∧ (v:ℤ) = W.slot + W.label e - L

variable {W : Stage M} {e : PassageCase} {r P : ℝ}

theorem used_data (hk : W.Ok e r P) (hb : Big e r P) (hp : e.kind = .negative) : UsedData W e P := by
  have dr : Drawn W.main := hk.drawn 0
  have w : Walk M W.trace.steps.length W.main.state W.main.child (stp W.trace) W.trace.height W.trace.floor := walkOf dr
  obtain ⟨p1, hA, p2, p3⟩ := hk.future hp
  have i0 := p2 W.step p1 le_rfl
  have cl := hk.clear W.step (fun h => by rw [hp] at h; cases h) (fun _ => ⟨p1, le_rfl⟩)
  have b1 := to_int' cl.1
  have b2 := to_int' cl.2
  have bg := hb.far
  have bn := hb.near
  have q0 := w.per _ hA
  have gT := w.geo _ hA
  have hs := hk.slot
  unfold SegmentTrace.Inside at i0 p3
  have used : W.used = W.main.child W.step := rfl
  rcases Nat.lt_or_eq_of_le hA with hA' | hA'
  · have hh := w.hs _ hA'
    have hf := w.fs _ hA'
    have st := w.step _ hA'
    have q1 := w.per _ (show W.step + 1 ≤ _ from hA')
    have en := hk.ends (W.step+1) (.inr rfl) hA'
    have b3 := to_int_abs' en.1
    have b4 := to_int_abs' en.2
    have p4 := p3 hA'
    obtain ⟨x, hx, hx'⟩ := stp_some hA'
    have hmap : W.trace.steps[W.step]?.map Prod.fst = some (stp W.trace W.step) := by rw [hx, hx']; rfl
    clear hx hx'
    have gC := (step_facts gT st).1.gC
    rw [← used] at st gC
    unfold SegmentTrace.apertureSlot at hs
    rw [hmap] at hs
    have ap : ∀ L, W.trace.apertureSlot W.step L = _ := fun L => by unfold SegmentTrace.apertureSlot; rw [hmap]
    generalize hg : stp W.trace W.step = g at *
    rcases g with ⟨_ | _, q⟩ | ⟨_ | _, runs⟩
    · simp only [lft, F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false] at hh hf
      obtain ⟨rfl, st⟩ := st
      obtain ⟨rt, h1⟩ := bridge_at gT st
      have pr := h1.per
      have hs' : W.label e ≤ W.trace.height W.step ∧ W.trace.height W.step - W.used.filling.1 < W.label e ∧ (W.slot : ℤ) = W.trace.height W.step - W.label e := by
        simp only at hs
        split_ifs at hs with hc
        have := Option.some.inj hs
        omega
      have b5 : W.trace.height (W.step+1) + ext e P < W.label e := by
        have : W.trace.height (W.step+1) ≤ W.label e := by by_contra h; exact p4 ⟨by omega, by omega⟩
        rw [abs_of_nonneg (by omega)] at b3; omega
      refine ⟨gC, hA, by omega, by omega, fun m hm => ⟨m+1, by omega, h1.left m hm, by push_cast; omega⟩, fun j hj s hj' => ?_, fun _ q hq1 hq2 hq3 => ?_, fun L v hv => ?_⟩
      · rcases Nat.eq_zero_or_pos j with rfl | h0
        · exact .inr ⟨hA', .inr (sd_trace hj').symm⟩
        rcases Nat.lt_or_ge j (W.used.filling.1 + 1) with h2 | h2
        · have := h1.left (j-1) (by omega)
          rw [show j - 1 + 1 = j by omega, hj'] at this
          exact .inl ⟨j-1, by omega, this.symm, by omega⟩
        · refine .inr ⟨hA', ?_⟩
          rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
          · left
            have := h1.right (j - (W.used.filling.1+2)) (by omega)
            rw [show W.used.filling.1 + 2 + (j - (W.used.filling.1+2)) = j by omega, hj'] at this
            exact sd_mem this.symm
          · right
            rw [h1.mid] at hj'; cases hj'
            exact h1.root.trace true
      · obtain ⟨a, ha⟩ := hq1
        rcases h1.cover a with h | h | ⟨b, h⟩
        · exact (hq3 (ha ▸ h)).elim
        · exact (hq2 (ha ▸ h)).elim
        · rw [← ha, h]
          cases b
          · exact ⟨0, by omega, h1.root.zero, by omega⟩
          · exact ⟨_, by omega, h1.mid, by push_cast; omega⟩
      · rw [ap] at hv
        simp only at hv
        split_ifs at hv with hc
        have := Option.some.inj hv
        omega
    · simp only [lft, F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false] at hh hf
      obtain ⟨rfl, E₀, hr, st⟩ := st
      obtain ⟨rt, h1⟩ := bridge_at gT st
      have pr := h1.per
      have rE := (reroot_sd hr).1
      have hs' : W.trace.floor W.step < W.label e ∧ W.label e ≤ W.trace.floor W.step + W.used.filling.1 ∧ (W.slot : ℤ) = W.trace.floor W.step + W.used.filling.1 - W.label e := by
        simp only at hs
        split_ifs at hs with hc
        have := Option.some.inj hs
        omega
      have b5 : W.label e + ext e P < W.trace.floor (W.step+1) := by
        have : W.label e ≤ W.trace.floor (W.step+1) := by by_contra h; exact p4 ⟨by omega, by omega⟩
        rw [abs_of_nonpos (by omega)] at b4; omega
      refine ⟨gC, hA, by omega, by omega, fun m hm => ⟨_, by omega, h1.right m hm, by push_cast; omega⟩, fun j hj s hj' => ?_, fun _ q hq1 hq2 hq3 => ?_, fun L v hv => ?_⟩
      · rcases Nat.eq_zero_or_pos j with rfl | h0
        · exact .inr ⟨hA', .inr (sd_trace hj').symm⟩
        rcases Nat.lt_or_ge j (E₀.filling.1 + 1) with h2 | h2
        · have := h1.left (j-1) (by omega)
          rw [show j - 1 + 1 = j by omega, hj'] at this
          exact .inr ⟨hA', .inl (rE ▸ sd_mem this.symm)⟩
        · rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
          · have := h1.right (j - (E₀.filling.1+2)) (by omega)
            rw [show E₀.filling.1 + 2 + (j - (E₀.filling.1+2)) = j by omega, hj'] at this
            exact .inl ⟨_, by omega, this.symm, by omega⟩
          · refine .inr ⟨hA', .inr ?_⟩
            rw [h1.mid] at hj'; cases hj'
            exact h1.root.trace true
      · obtain ⟨a, ha⟩ := hq1
        rcases h1.cover a with h | h | ⟨b, h⟩
        · exact (hq2 (ha ▸ rE ▸ h)).elim
        · exact (hq3 (ha ▸ h)).elim
        · rw [← ha, h]
          cases b
          · exact ⟨0, by omega, h1.root.zero, by omega⟩
          · exact ⟨_, by omega, h1.mid, by push_cast; omega⟩
      · rw [ap] at hv
        simp only at hv
        split_ifs at hv with hc
        have := Option.some.inj hv
        omega
    · exfalso
      simp only at hs
      split_ifs at hs with hc
      omega
    · exfalso
      simp only at hs
      split_ifs at hs with hc
      omega
  · have hu : W.used = W.main.state W.step := by
      rw [used, hA']; exact (child_last dr).trans (state_last dr).symm
    have ap : ∀ L, W.trace.apertureSlot W.step L = if W.step = W.trace.steps.length ∧ W.trace.floor W.step < L ∧ L ≤ W.trace.height W.step
        then some (W.trace.height W.step - L + 1).toNat else none := fun L => by
      unfold SegmentTrace.apertureSlot
      rw [show W.trace.steps[W.step]?.map Prod.fst = none by rw [List.getElem?_eq_none hA'.ge]; rfl]
    have hs' := hs
    rw [ap, ite_eq_left ⟨hA', by omega, by omega⟩] at hs'
    have hs'' := Option.some.inj hs'
    rw [← hu] at gT q0
    refine ⟨gT, hA, by omega, by omega, fun m hm => ⟨m, by rw [← hu]; exact hm, by rw [← hu], by omega⟩, fun j hj s hj' => ?_, fun h => by omega, fun L v hv => ?_⟩
    · rw [← hu] at hj hj'
      exact .inl ⟨j, hj, hj', by omega⟩
    · rw [ap] at hv
      split_ifs at hv with hc
      have := Option.some.inj hv
      omega

end CriticalFK.P1927
