import CriticalFK.P1867Central

/-! P1860, part 7: the marked link lies at the letter 0 of the central ring; so it is near to the list edges with small labels. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1860
open I01 S03 P1823 P1867 ST1
open P560 (labelAt)

theorem next_triangle {n : ℕ+} {M : Decorated n} {u v : Flag n} (h : tutteNext M (.inl u) = .inl v) : triangleOf M u = triangleOf M v := by
  unfold tutteNext at h
  dsimp only at h
  split_ifs at h with h1
  cases Sum.inl.inj h
  exact (P70.triangleOf_seam M u).symm

/-- **The marked link is in the first slice.** -/
theorem start_slice {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) {hi : ℕ} (h0 : 0 < hi) (q : Triangle) :
    flagInclusion (representative x.2.1.1.1).1.val x.2.2 q ∈ (centralPanel x).slice 0 hi := by
  unfold embeddedCut at hp
  dsimp only at hp
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at hp; simp only [Bind.bind, Option.bind] at hp; contradiction
  | some c =>
    rw [hq] at hp
    simp only [Bind.bind, Option.bind] at hp
    split at hp
    case isFalse => contradiction
    case isTrue h =>
    have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn c.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (h.choose.symm (.inr (i,c.1.val i)))),
        (fun i => (ringBase c.1 c.2.1 c.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
        c.1.val⟩ := by
      unfold centralPanel palmBlue palmRed
      dsimp only
      rw [hq]
      exact dite_eq_left h
    obtain ⟨-, hn, hc, i, hi0, hs⟩ := h.choose_spec
    have hs' : h.choose.symm (.inr (i, true)) = .inl x.2.2 := by rw [Equiv.symm_apply_eq]; exact hs.symm
    have key : ∃ u, h.choose.symm (.inr (i, c.1.val i)) = .inl u ∧
        triangleOf (representative (markedLoop x).map) x.2.2 = triangleOf (representative (markedLoop x).map) u := by
      cases hw : c.1.val i with
      | true => exact ⟨_, hs', rfl⟩
      | false =>
        obtain ⟨u, hu⟩ := (hc (h.choose.symm (.inr (i, false)))).2 (by rw [Equiv.apply_symm_apply]; trivial)
        refine ⟨u, hu, (next_triangle (M := representative (markedLoop x).map) ?_).symm⟩
        rw [← hu, ← hs', Equiv.eq_symm_apply, hn, Equiv.apply_symm_apply]
        exact ite_eq_left hw.symm
    obtain ⟨u, hu, ht⟩ := key
    rw [hpanel]
    refine mem_iUnion₂.2 ⟨x.2.2, ⟨i, zero_le, ?_, u, ?_, ht⟩, mem_range_self q⟩
    · have : ((List.ofFn c.1.val).take (i.val + 1)).count true ≤ 1 := by
        rw [hi0]
        exact List.count_le_length.trans (by simp)
      dsimp only
      omega
    · dsimp only; rw [hu]; rfl

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The corner of the marked link on its own map. -/
def startFlag (z : PalmSample) : FlagSphere (representative z.2.1.1.1).1.val := flagInclusion (representative z.2.1.1.1).1.val z.2.2 (triangleCorner 0)

/-- **List edges with small labels are near the marked link.** -/
theorem start_near (S : Seen p ω) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ n, labelAt (p.limit ω).tree [] n ∈ Ioo (0 : ℝ) δ →
    ∀ᶠ j in atTop, ∃ y ∈ listEdge (p.finite j ω) [] n, dist (p.placement ω j y) (p.placement ω j (startFlag (p.finite j ω))) < ε := by
  have H := S.central_run
  obtain ⟨s, hs, hm⟩ := H.mesh ε hε
  set ρ := (p.limit ω).perimeter [] with hρ
  have h0 : 0 < ρ := H.pos
  refine ⟨min 1 (s / (8 * ρ)), by positivity, fun n hn => ?_⟩
  have hn1 : labelAt (p.limit ω).tree [] n < 1 := hn.2.trans_le (min_le_left _ _)
  have hn2 : labelAt (p.limit ω).tree [] n < s / (8 * ρ) := hn.2.trans_le (min_le_right _ _)
  have hroot : ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair := by
    filter_upwards [S.typ.conv.caller []] with j ⟨c, hc, _⟩
    unfold finiteCaller at hc
    obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨pair, h1⟩
  filter_upwards [hm, H.entry n ⟨hn.1, hn1⟩ (s / (8 * ρ)) (by positivity), hroot, H.outer.eventually_lt_const (show ρ < 2 * ρ by linarith),
    H.scale.eventually_gt_atTop 0, H.scale.eventually_gt_atTop (2 / s)] with j h1 ⟨o, o1, o2, o3, y, hy⟩ ⟨pair, h2⟩ h3 h4 h5
  have e : P1480.turnTo false (labelAt (p.limit ω).tree [] n) = labelAt (p.limit ω).tree [] n := rfl
  rw [e] at o2
  have hO : (0 : ℝ) < (centralPanel (p.finite j ω)).outer := by exact_mod_cast Nat.zero_lt_of_lt o1
  have h6 : (o : ℝ) < s / (4 * ρ) * (centralPanel (p.finite j ω)).outer := by
    rw [← div_lt_iff₀ hO]
    have := (abs_lt.1 o2).2
    have e2 : s / (4 * ρ) = s / (8 * ρ) + s / (8 * ρ) := by field_simp; ring
    linarith
  have h7 : (o : ℝ) < s / 2 * p.scale j := by
    rw [div_lt_iff₀ h4] at h3
    refine h6.trans ((mul_lt_mul_of_pos_left h3 (by positivity)).trans_eq ?_)
    field_simp; ring
  have h8 : 1 < s / 2 * p.scale j := by
    rw [div_lt_iff₀ hs] at h5; linarith
  have hsm := h1 0 (o + 1) (by push_cast; linarith)
  refine ⟨y, hy, hsm _ (mem_image_of_mem _ ?_) _ (mem_image_of_mem _ (start_slice h2 (Nat.succ_pos o) (triangleCorner 0)))⟩
  have h9 := o3 hy
  simp only [RingPanel.slice, mem_iUnion] at h9 ⊢
  obtain ⟨t, ⟨i, i1, i2, i3⟩, h9⟩ := h9
  exact ⟨t, ⟨i, zero_le, i2, i3⟩, h9⟩

end CriticalFK.P1860
