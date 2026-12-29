import CriticalFK.P872Outline
import CriticalFK.P872Root
import CriticalFK.P874Reserve
import CriticalFK.P874Central

/-! P872: piece 2, a fine chart of the central ring. The cuts are `start`, one neutral mark near
each `k / N`, and `stop`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P872
open I01 S03 P873

/-- A flag whose centre is in two slices of the central ring has one letter in both. -/
theorem central_letter {x : PalmSample} {lo hi lo' hi' : ℕ} {t : ST1.Flag (ST4.size x.1)}
    (h : ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈
      (centralPanel x).slice lo hi)
    (h' : ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈
      (centralPanel x).slice lo' hi') : ∃ o, lo ≤ o ∧ o < hi ∧ lo' ≤ o ∧ o < hi' := by
  obtain ⟨t1, ⟨i, a1, a2, u, hu, htu⟩, q, hq⟩ := mem_iUnion₂.mp h
  obtain ⟨t2, ⟨i', a1', a2', u', hu', htu'⟩, q', hq'⟩ := mem_iUnion₂.mp h'
  obtain rfl := (P874.centre_flag hq.symm).2
  obtain rfl := (P874.centre_flag hq'.symm).2
  have key : ∀ r : RingPanel (ST1.representative x.2.1.1.1), r = centralPanel x → ∀ i i' u u',
      r.flag i = some u → r.flag i' = some u' →
      triangleOf (ST1.representative x.2.1.1.1) u = triangleOf (ST1.representative x.2.1.1.1) u' →
      i = i' := by
    intro r hr
    unfold centralPanel at hr
    dsimp only at hr
    split at hr
    · subst hr; exact fun i => i.elim0
    next q hq =>
    by_cases hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e
    swap
    · have hr' := hr.trans (dif_neg hex)
      subst hr'; exact fun i => i.elim0
    have hr' := hr.trans (dif_pos hex)
    clear hr
    subst hr'
    intro i i' u u' hu hu' huu
    have h1 := P874.crossed_some hu
    have h2 := P874.crossed_some hu'
    obtain ⟨b, hb⟩ := ring_partner hex.choose_spec h1 huu.symm
    rw [← h2, Equiv.apply_symm_apply] at hb
    exact (congrArg Prod.fst (Sum.inr.inj hb)).symm
  obtain rfl := key _ rfl i i' u u' hu hu' (htu.symm.trans htu')
  exact ⟨_, a1, a2, a1', a2'⟩

/-- The cut number `k` of `N`. Its mark key has the block number 0. -/
def ringCut (N k : ℕ) : MosaicTime :=
  if k = 0 then .start else if N ≤ k then .stop else
    .mark ((4 * k - 1) / (4 * N)) ((4 * k + 1) / (4 * N)) (Nat.pair 0 k)

def ringBlock (N : ℕ) : Block :=
  ⟨(List.range N).map fun k => .central (ringCut N k) (ringCut N (k + 1)), List.replicate N 0⟩

theorem ring_get {N i : ℕ} {r} (h : (ringBlock N).q[i]? = some r) :
    i < N ∧ r = .central (ringCut N i) (ringCut N (i + 1)) := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans h)
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hk
  rw [List.length_range] at h1
  rw [List.getElem_range] at h2
  exact ⟨h1, by rw [h2]⟩

theorem ring_set {N i : ℕ} (h : i < N) :
    (ringBlock N).q[i]? = some (.central (ringCut N i) (ringCut N (i + 1))) := by
  simp [ringBlock, h]

theorem ring_shape (N : ℕ) : (ringBlock N).Shape ∧ ∀ r ∈ (ringBlock N).q, IsCentral r := by
  have hc : ∀ r ∈ (ringBlock N).q, IsCentral r := by
    intro r hr
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, _, rfl⟩
  refine ⟨⟨by simp [ringBlock], fun i r h _ => ?_, fun r hr a => ?_⟩, hc⟩
  · simp [ringBlock, (ring_get h).1]
  · obtain ⟨t, u, rfl⟩ := hc r hr
    simp

/-- One key cuts the central ring at one place, and its number is 0. -/
theorem ring_marks (N : ℕ) : (ringBlock N).Marks 0 := by
  have key : ∀ (i : ℕ) (r : MosaicRequest), (ringBlock N).q[i]? = some r → ∀ (lo hi : ℚ) (k : ℕ),
      MosaicTime.mark lo hi k ∈ r.times → (∀ ρ, markAxis ρ r = (2, [], 0, 0)) ∧ ∃ m : ℕ,
        lo = (4 * m - 1) / (4 * N) ∧ hi = (4 * m + 1) / (4 * N) ∧ k = Nat.pair 0 m := by
    intro i r hr lo hi k hk
    obtain ⟨-, rfl⟩ := ring_get hr
    refine ⟨fun _ => rfl, ?_⟩
    have h1 : ∀ m, MosaicTime.mark lo hi k = ringCut N m →
        lo = (4 * m - 1) / (4 * N) ∧ hi = (4 * m + 1) / (4 * N) ∧ k = Nat.pair 0 m := by
      intro m hm
      unfold ringCut at hm
      split_ifs at hm
      simpa only [MosaicTime.mark.injEq] using hm
    simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with hk | hk
    · exact ⟨_, h1 _ hk⟩
    · exact ⟨_, h1 _ hk⟩
  refine ⟨fun i j a b hi hj lo hi' lo' hi'' k h h' => ?_, fun r hr lo hi k h => ?_⟩
  · obtain ⟨a1, m, rfl, rfl, hm⟩ := key i a hi _ _ _ h
    obtain ⟨b1, m', rfl, rfl, hm'⟩ := key j b hj _ _ _ h'
    obtain rfl : m = m' := (Nat.pair_eq_pair.mp (hm.symm.trans hm')).2
    exact ⟨rfl, rfl, (a1 _).trans (b1 _).symm⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨-, m, -, -, rfl⟩ := key i r hi _ _ _ h
    simp
section times
variable {u : Seeds} (hu : InteriorSeeds u) (l : List ℕ) {N : ℕ} (hN : 0 < N)
include hu hN

theorem cut_time (k : ℕ) (hk : k ≤ N) :
    |mosaicTime (u, l) (ringCut N k) - k / N| ≤ 1 / (4 * N) ∧
      0 ≤ mosaicTime (u, l) (ringCut N k) ∧ mosaicTime (u, l) (ringCut N k) ≤ 1 ∧
      (ringCut N k).Interior (u, l) ∧ (ringCut N k).isJumpCut = false := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold ringCut
  split_ifs with h0 h1
  · subst h0
    simp only [mosaicTime, MosaicTime.Interior, MosaicTime.isJumpCut, Nat.cast_zero, zero_div,
      sub_zero, abs_zero]
    exact ⟨by positivity, le_rfl, zero_le_one, trivial, trivial⟩
  · obtain rfl : k = N := le_antisymm hk h1
    simp only [mosaicTime, MosaicTime.Interior, MosaicTime.isJumpCut]
    rw [div_self hN'.ne', sub_self, abs_zero]
    exact ⟨by positivity, zero_le_one, le_rfl, trivial, trivial⟩
  · have hu0 := hu (Nat.pair 0 k)
    set v := u (4, [], Nat.pair 0 k) with hv
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hk2 : (k : ℝ) + 1 ≤ N := by exact_mod_cast (not_le.mp h1)
    have e : mosaicTime (u, l) (.mark ((4 * k - 1) / (4 * N)) ((4 * k + 1) / (4 * N)) (Nat.pair 0 k)) =
        (4 * k - 1 + 2 * v) / (4 * N) := by
      simp only [mosaicTime, ← hv]
      push_cast
      field_simp
      ring
    have h4 : (0 : ℝ) < 4 * N := by positivity
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [e, show (4 * k - 1 + 2 * v) / (4 * N) - (k : ℝ) / N = (2 * v - 1) / (4 * N) by
        field_simp; ring, abs_div, abs_of_pos h4]
      refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) h4.le <;> linarith [hu0.1, hu0.2]
    · rw [e]; exact div_nonneg (by linarith [hu0.1]) h4.le
    · rw [e, div_le_one h4]; linarith [hu0.2]
    · push_cast; exact div_nonneg (by linarith) h4.le
    · have : (0 : ℚ) < 4 * N := by exact_mod_cast h4
      exact div_lt_div_of_pos_right (by linarith) this
    · rw [e]; push_cast; exact div_lt_div_of_pos_right (by linarith [hu0.1]) h4
    · rw [e]; push_cast; exact div_lt_div_of_pos_right (by linarith [hu0.2]) h4

/-- Consecutive cuts are between `1/(2N)` and `3/(2N)` apart. -/
theorem cut_gap (k : ℕ) (hk : k < N) :
    1 / (2 * N) ≤ mosaicTime (u, l) (ringCut N (k + 1)) - mosaicTime (u, l) (ringCut N k) ∧
      mosaicTime (u, l) (ringCut N (k + 1)) - mosaicTime (u, l) (ringCut N k) ≤ 3 / (2 * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := abs_le.mp (cut_time hu l hN k hk.le).1
  have h2 := abs_le.mp (cut_time hu l hN (k + 1) hk).1
  have e : ((k + 1 : ℕ) : ℝ) / N = k / N + 1 / N := by push_cast; ring
  rw [e] at h2
  have e1 : (1 : ℝ) / (2 * N) = 1 / N - 1 / (4 * N) - 1 / (4 * N) := by field_simp; ring
  have e2 : (3 : ℝ) / (2 * N) = 1 / N + 1 / (4 * N) + 1 / (4 * N) := by field_simp; ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
end times

/-- The ring block at one sample. -/
theorem ring_at {x : PalmSample} {P : ℝ} (hP : 0 < P)
    (hc : ∃ pair, embeddedCut (markedLoop x) = some pair) {u : Seeds} (hu : InteriorSeeds u) {N : ℕ}
    (hN : 0 < N) (hk : 2 * N ≤ palmBlue x) :
    RingAt x P u (ringBlock N) ∧ ∀ i r, (ringBlock N).q[i]? = some r → ∃ lo hi : ℕ,
      ((ringBlock N).piece x P u i r).cell = (centralPanel x).slice lo hi ∧
      (hi : ℝ) - lo ≤ palmBlue x * (3 / (2 * N)) + 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (2 : ℝ) * N ≤ palmBlue x := by exact_mod_cast hk
  have hp0 : (0 : ℝ) ≤ palmBlue x := Nat.cast_nonneg _
  set f : ℕ → ℕ := fun k =>
    ⌊(palmBlue x : ℝ) * mosaicTime (u, (ringBlock N).l) (ringCut N k)⌋₊ with hf
  have f0 : f 0 = 0 := by simp [hf, ringCut, mosaicTime]
  have fN : f N = palmBlue x := by simp [hf, ringCut, hN.ne', mosaicTime]
  have hstep : ∀ k < N, f k < f (k + 1) ∧
      (f (k + 1) : ℝ) - f k ≤ palmBlue x * (3 / (2 * N)) + 1 := by
    intro k hkN
    obtain ⟨g1, g2⟩ := cut_gap hu (ringBlock N).l hN k hkN
    have h0 := (cut_time hu (ringBlock N).l hN k hkN.le).2.1
    have h1 := (cut_time hu (ringBlock N).l hN (k + 1) hkN).2.1
    have a1 := Nat.floor_le (mul_nonneg hp0 h0)
    have a2 := Nat.lt_floor_add_one ((palmBlue x : ℝ) * mosaicTime (u, (ringBlock N).l) (ringCut N k))
    have a3 := Nat.floor_le (mul_nonneg hp0 h1)
    have b1 : (1 : ℝ) ≤ palmBlue x * (1 / (2 * N)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    have b2 := mul_le_mul_of_nonneg_left g1 hp0
    have b3 := mul_le_mul_of_nonneg_left g2 hp0
    refine ⟨Nat.lt_of_succ_le (Nat.le_floor ?_), ?_⟩
    · push_cast
      linarith
    · linarith
  have hmono : ∀ i j, i ≤ j → j ≤ N → f i ≤ f j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (hstep j hj).1.le
  have hread : ∀ i r, (ringBlock N).q[i]? = some r →
      ((ringBlock N).piece x P u i r).outerStart = f i ∧
      ((ringBlock N).piece x P u i r).outerStop = f (i + 1) ∧
      ((ringBlock N).piece x P u i r).cell = (centralPanel x).slice (f i) (f (i + 1)) ∧
      ((ringBlock N).piece x P u i r).ownedDarts = ∅ := by
    intro i r hr
    obtain ⟨-, rfl⟩ := ring_get hr
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hsub : ∀ lo hi, (centralPanel x).slice (f lo) (f hi) ⊆
      (centralPanel x).slice 0 (palmBlue x) ∨ N < hi := by
    intro lo hi
    by_cases h : N < hi
    · exact Or.inr h
    left
    refine iUnion₂_subset fun t ⟨i, _, h2, h3⟩ => ?_
    have : f hi ≤ palmBlue x := fN ▸ hmono hi N (not_lt.mp h) le_rfl
    exact subset_iUnion₂_of_subset t ⟨i, Nat.zero_le _, h2.trans_le this, h3⟩ subset_rfl
  obtain ⟨pair, hpair⟩ := hc
  have hst : (mosaicState x [] 0).isSome := by
    have : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by simp [mosaicCaller, hpair]
    rw [P874.requestState_zero this]; rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, fun i r hr => ?_⟩
  · intro i r hr
    obtain ⟨hi, rfl⟩ := ring_get hr
    obtain ⟨-, h0, -, h1, h2⟩ := cut_time hu (ringBlock N).l hN i hi.le
    obtain ⟨-, -, h3, h4, h5⟩ := cut_time hu (ringBlock N).l hN (i + 1) hi
    exact ⟨hP, hst, hst, h1, h4, h2, h5, h0, h3, (hstep i hi).1, fN ▸ hmono (i + 1) N hi le_rfl⟩
  · intro i r j s hr hs hij
    obtain ⟨a1, a2, -⟩ := hread i r hr
    obtain ⟨b1, b2, -⟩ := hread j s hs
    obtain ⟨hi, rfl⟩ := ring_get hr
    obtain ⟨hj, rfl⟩ := ring_get hs
    change _ ≤ _ ∨ _ ≤ _
    rw [a1, a2, b1, b2]
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hmono _ _ h hj.le)
    · exact Or.inr (hmono _ _ h hi.le)
  · intro i r j s hr hs hij
    obtain ⟨-, -, a3, a4⟩ := hread i r hr
    obtain ⟨-, -, b3, b4⟩ := hread j s hs
    have hi := (ring_get hr).1
    have hj := (ring_get hs).1
    refine Set.disjoint_left.mpr fun d hd hd' => ?_
    rcases hd with hd | ⟨t, ht, rfl⟩
    · rw [a4] at hd; exact hd
    rcases hd' with hd' | ⟨t', ht', htt⟩
    · rw [b4] at hd'; exact hd'
    cases Sum.inl.inj htt
    have c1 := ht ⟨P874.centre, rfl⟩
    have c2 := ht' ⟨P874.centre, rfl⟩
    rw [a3] at c1
    rw [b3] at c2
    obtain ⟨o, o1, o2, o3, o4⟩ := central_letter c1 c2
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := hmono (i + 1) j h hj.le; omega
    · have := hmono (j + 1) i h hi.le; omega
  · intro i a t hr
    obtain ⟨-, h⟩ := ring_get hr
    cases h
  · intro i r hr
    obtain ⟨-, -, a3, a4⟩ := hread i r hr
    have hi := (ring_get hr).1
    rintro d (hd | ⟨t, ht, rfl⟩)
    · rw [a4] at hd; exact hd.elim
    · refine ⟨t, Subset.trans ht ?_, rfl⟩
      rw [a3]
      exact (hsub i (i + 1)).resolve_right (by omega)
  · intro y hy
    obtain ⟨t, ⟨i, -, h2, h3⟩, hq⟩ := mem_iUnion₂.mp hy
    have hex : ∃ k, (centralPanel x).baseIndex i < f k := ⟨N, fN ▸ h2⟩
    have hspec := Nat.find_spec hex
    set k := Nat.find hex with hkdef
    have hkN : k ≤ N := Nat.find_min' hex (fN ▸ h2)
    have hk0 : k ≠ 0 := by intro h0; rw [h0, f0] at hspec; exact absurd hspec (Nat.not_lt_zero _)
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hlow : f k' ≤ (centralPanel x).baseIndex i :=
      not_lt.mp (Nat.find_min hex (show k' < Nat.find hex by omega))
    refine ⟨k', _, ring_set (show k' < N by omega), ?_⟩
    rw [(hread k' _ (ring_set (show k' < N by omega))).2.2.1]
    refine mem_iUnion₂.mpr ⟨t, ⟨i, hlow, ?_, h3⟩, hq⟩
    rw [hk'] at hspec
    exact hspec
  · exact ⟨_, _, (hread i r hr).2.2.1, (hstep i (ring_get hr).1).2⟩

/-- **Piece 2.** -/
theorem ring_chart {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hscale : Tendsto p.scale atTop atTop)
    (hcut : ∀ j, (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair))
    {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 L))
    (hr : RingMesh p ω) {δ : ℝ} (hδ : 0 < δ) : ∃ C : Block, C.Shape ∧ C.Marks 0 ∧ (∀ r ∈ C.q, IsCentral r) ∧
      ∀ u, InteriorSeeds u → ∀ᶠ j in atTop,
        RingAt (p.finite j ω) (p.scale j) u C ∧ BlockSmall p ω δ j u C := by
  obtain ⟨⟨s, hs, hsl⟩, -⟩ := hr δ hδ
  obtain ⟨N, hNL⟩ := exists_nat_gt (6 * L / s)
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hNL
  have hN : 0 < N := by exact_mod_cast hN'
  refine ⟨ringBlock N, (ring_shape N).1, ring_marks N, (ring_shape N).2, fun u hu => ?_⟩
  filter_upwards [hsl, hscale.eventually_gt_atTop (max (2 / s) (4 * N / L)),
    hlim.eventually (lt_mem_nhds (show L / 2 < L by linarith)),
    hlim.eventually (gt_mem_nhds (show L < 2 * L by linarith))] with j h1 h2 h3 h4
  have hs1 : 2 / s < p.scale j := (le_max_left _ _).trans_lt h2
  have hs2 : 4 * N / L < p.scale j := (le_max_right _ _).trans_lt h2
  have hP : 0 < p.scale j := lt_trans (by positivity) hs1
  rw [lt_div_iff₀ hP] at h3
  rw [div_lt_iff₀ hP] at h4
  rw [div_lt_iff₀ hL] at hs2
  rw [div_lt_iff₀ hs] at hs1
  rw [div_lt_iff₀ hs] at hNL
  have hk : 2 * N ≤ palmBlue (p.finite j ω) := by
    have : (2 : ℝ) * N ≤ palmBlue (p.finite j ω) := by nlinarith
    exact_mod_cast this
  obtain ⟨e1, e2⟩ := ring_at hP (hcut j) hu hN hk
  refine ⟨e1, fun i r hi => ?_⟩
  obtain ⟨lo, hi', hcell, hle⟩ := e2 i r hi
  rw [hcell]
  refine h1 lo hi' (hle.trans ?_)
  have h5 : (palmBlue (p.finite j ω) : ℝ) * (3 / (2 * N)) ≤ 3 * L * p.scale j / N := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hN']
    nlinarith
  have h6 : 3 * L * p.scale j / N ≤ s * p.scale j / 2 := by
    rw [div_le_div_iff₀ hN' two_pos]
    nlinarith
  nlinarith

/-- The perimeter of the central loop in units of the scale. -/
theorem blue_limit {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hscale : Tendsto p.scale atTop atTop)
    (hcut : ∀ j, (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair)) {v}
    (hv : (p.limit ω).tree [] = .inr v)
    (hnode : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) []) atTop (𝓝 ((p.limit ω).tree []))) :
    Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop
      (𝓝 ((p.limit ω).perimeter [])) := by
  refine P874.length_limit hscale hv hnode (Eventually.of_forall fun j c hc => ?_)
  obtain ⟨pair, hpair⟩ := hcut j
  have h1 : finiteCaller (p.finite j ω) [] = some (freshCaller (p.finite j ω).2.1 pair.1 true) := by
    simp [finiteCaller, hpair]
  cases h1.symm.trans hc
  rw [← (P874.central_split _ hpair).2.1]
  rfl

/-- Piece 2 of the first outline as a closed proposition (`P873.Gap2` refers to this name). -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ᵐ ω ∂p.law, ∀ δ : ℝ, 0 < δ → ∃ C : Block, C.Shape ∧ C.Marks 0 ∧ (∀ r ∈ C.q, IsCentral r) ∧
      ∀ u, InteriorSeeds u → ∀ᶠ j in atTop,
        RingAt (p.finite j ω) (p.scale j) u C ∧ BlockSmall p ω δ j u C

theorem finite_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsPrimaryExtraction p)
    {Q : PalmSample → Prop} (hQ : ∀ P : ℝ, ∀ᵐ x ∂pairLaw P, Q x) :
    ∀ᵐ ω ∂p.law, ∀ j, Q (p.finite j ω) := by
  refine ae_all_iff.mpr fun j => ?_
  obtain ⟨-, hm, hl⟩ := hp.2.1 j
  exact ae_of_ae_map hm.aemeasurable (hl ▸ hQ _)

theorem Gap2_of : Gap2 := by
  intro Ω _ p hp
  have hroot := hp.1.2.2.1.2.2.1
  filter_upwards [finite_ae hp.1 palm_ae, mesh_of_marked hp, labels_of_marked hp, hroot]
    with ω h1 h2 h3 h4 δ hδ
  obtain ⟨⟨v, hv⟩, hpos, -⟩ := h4
  exact ring_chart hp.1.1 (fun j => (h1 j).1) hpos
    (blue_limit hp.1.1 (fun j => (h1 j).1) hv (h3 []).2.2.2) h2.2.2.1 hδ

end CriticalFK.P872
