import CriticalFK.P1647Read
import CriticalFK.P1644

/-! P1648: `P1647.TopsFixed`. The active slot at a later cut is old exactly if a side reaches a strict new minimum there. At a neutral cut and just before
a jump the limit path would have a one-sided record, which is excluded; just after a designated jump this is an order of two least lengths, which settles
by `P965.LevelsSharp`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1648
open I01 S08 P799 P965 P1153 P1374 P1160 P872 P1647
open P1645 (Here here_or after_eq designated_request)
open P1644 (Set3 set3_ae Cut Win mn mn_limit above sw len no_back lim_flat lim_before)

section finite
variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x n = some c)
include hc

/-- If the active slot at `U` is an old entry of the side `s`, this side was longer at all steps between. -/
theorem old_below {T U i : ℕ} (hTU : T < U) {z w} (hz : mosaicState x n T = some z) (hw : mosaicState x n U = some w) {s : F14.Side}
    (H : (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active) (h1 : T ≤ i) (h2 : i < U) :
    sideLen x n U s < sideLen x n i s := by
  have hU := P1374.state_length (by rw [hw]; rfl)
  have h0 : 0 < (mosaicTrace x n).length := by omega
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome hc (show i ≤ (mosaicTrace x n).length by omega))
  rw [P1647.sideLen_eq hw, P1647.sideLen_eq hy]
  rcases h1.eq_or_lt with rfl | h1
  · cases hz.symm.trans hy; exact (List.getElem?_eq_some_iff.1 H).1
  have vz := valid_state hc h0 hz
  have vw := valid_state hc h0 hw
  have hv : w.frame.active ∈ w.disk.boundary := (mem_boundary vw).2 (.inl rfl)
  have hvz : w.frame.active ∈ z.disk.boundary := (mem_boundary vz).2 (.inr (.inr ⟨s, _, H⟩))
  obtain ⟨d, hd, hdv⟩ := slot_of hv
  have hvy := old_mem (old_state hc h1.le hz hy (oldBoundary_of_subset vz.1 fun _ h => h)) hvz ⟨d, (state_anti hc h2.le hy hw).2 hd, hdv⟩
  rcases (kept hc h0 h1 hz hy H).1 hvy with h | ⟨h, e⟩
  · exact h.trans_le ((low_le h1.le le_rfl s).trans_eq (P1647.sideLen_eq hy s))
  · rw [← e, H] at h
    exact (active_gone hc h2 hy hw (Option.some.inj h ▸ hv)).elim

/-- Conversely, just after a step which is no short face. -/
theorem old_step {T I : ℕ} (hTI : T ≤ I) {z y w e} (hz : mosaicState x n T = some z) (hy : mosaicState x n I = some y)
    (hw : mosaicState x n (I + 1) = some w) (he : (mosaicTrace x n)[I]? = some e) (hs : ∀ s runs, e.step = .face s runs → 2 ≤ runs.length) {s : F14.Side}
    (H : sideLen x n (I + 1) s < low x n T I s) : (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active := by
  have h0 : 0 < (mosaicTrace x n).length := List.length_pos_of_mem (List.mem_of_getElem? he)
  rw [P1647.sideLen_eq hw] at H
  have h1 : low x n T I s ≤ (y.frame.sideList s).length := (low_le hTI le_rfl s).trans_eq (P1647.sideLen_eq hy s)
  have hv := List.getElem?_eq_getElem (show (w.frame.sideList s).length < (y.frame.sideList s).length by omega)
  rw [(side_old hc h0 hTI hz hy hv).2 H]
  obtain ⟨y', hy', hpe, -, -, hw'⟩ := step_data hc he
  cases hy.symm.trans hy'; cases hw.symm.trans hw'
  cases hst : e.step with
  | face s' runs =>
    obtain ⟨-, k1, k2, -⟩ := face_eats hc h0 hy he hst (hs s' runs hst)
    have := hs s' runs hst
    by_cases h : s = s'
    · subst h; omega
    · have := k2 s h; omega
  | bridge s' j =>
    obtain ⟨-, k1, k2, k3⟩ := bridge_eats hc h0 hy he hst
    by_cases h : s = s'
    swap
    · have := k2 s h; omega
    subst h
    have k4 := (k3 s _ _ hv).not.2 (by omega)
    rw [not_not] at k4
    rcases List.mem_append.1 k4 with k4 | k4
    · rcases (kept hc h0 (Nat.lt_succ_self I) hy hw hv).1 k4 with k | ⟨k, -⟩
      · exact absurd ((low_le (Nat.le_succ I) le_rfl s).trans_eq (P1647.sideLen_eq hw s)) (not_le.2 k)
      · rw [← k, hv]
    · obtain ⟨q, hq⟩ := List.getElem?_of_mem k4
      obtain ⟨g, g1, g2, -⟩ := child_rim hpe hst hq 0
      obtain ⟨-, rfl⟩ := side_unique (valid_state hc h0 hy).2.1 g1 hv
      omega
end finite

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- A cut is a valid time. -/
theorem cut_valid (hV : P1311.Legal p ω m h) {t : MosaicTime} (ht : IsCut h n t) :
    ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t := by
  cases ht with
  | start => exact .of_forall fun j => ⟨trivial, by simp, fun i hi => by simp at hi⟩
  | sweep_first hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hV.at hi).mono fun j hj => hj.2.2.2.1
  | sweep_last hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hV.at hi).mono fun j hj => hj.2.2.2.2.1
  | stop hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hV.at hi).mono fun j hj => hj.2.2.2.1
  | @before i r hr ha hj =>
    filter_upwards [hV.at hr] with j hv
    obtain ⟨k, h2, -⟩ := P1644.jump_ok hr ha hj hv
    refine ⟨trivial, by simp, fun i' hi' => ?_⟩
    obtain rfl : i = i' := by simpa using hi'
    rw [h2]; rfl
  | @after i r hr ha hj =>
    filter_upwards [hV.at hr] with j hv
    obtain ⟨k, h2, -⟩ := P1644.jump_ok hr ha hj hv
    refine ⟨trivial, by simp, fun i' hi' => ?_⟩
    obtain rfl : i = i' := by simpa using hi'
    rw [h2]; rfl

/-- One step after a jump there are only cuts `afterJump`. -/
theorem after_only (S : Set3 p ω m) (hV : P1311.Legal p ω m h) {a v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {u : MosaicTime}
    (hu : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n u) {I : ℕ → ℕ} {y : ℝ≥0} (h0 : G (path v) y ≠ 0) (hI : At p ω a v I y)
    (e : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u = I j + 1) : ∃ i, u = .afterJump i := by
  have g := S.ready.base
  have E : P1374.End p ω a v (fun j => I j + 1) y := .inr ⟨h0, I, 1, le_rfl, hI, .of_forall fun _ => rfl⟩
  cases u with
  | start => obtain ⟨j, hj⟩ := e.exists; simp [requestStep] at hj
  | stop => obtain ⟨j, hj⟩ := hu.exists; exact (hj.2.1 rfl).elim
  | afterJump i => exact ⟨i, rfl⟩
  | mark lo hi k =>
    exfalso
    obtain ⟨j, ⟨a1, a2, a3, -⟩, -⟩ := hu.exists
    have g0 := (S.ready.quiet lo hi k a2 a v hv).1
    have h1 : 0 ≤ mosaicTime m (.mark lo hi k) := a1.trans a3.le
    have := same_time g hv (f := fun j => ⌊F05.peelingTime (p.scale j) * ((mosaicTime m (.mark lo hi k)).toNNReal : ℝ)⌋₊) (.inl ⟨g0, fun j => rfl⟩) E
      (e.mono fun j hj => by rw [← hj, Real.coe_toNNReal _ h1]; rfl)
    exact h0 (this ▸ g0)
  | beforeJump i =>
    exfalso
    obtain ⟨I', τ, -, r1, r2, r3⟩ := designated_limit g hv hf hV.positive (i := i) (hu.mono fun j hj => hj.2.2 i (.inl rfl))
    have e' : ∀ᶠ j in atTop, I' j = I j + 1 := by
      filter_upwards [e, r3] with j a b
      rw [← a]; simp [requestStep, b]
    obtain rfl := same_time g hv (.inr ⟨r1, I', 0, zero_le_one, r2, .of_forall fun _ => rfl⟩) E e'
    obtain ⟨j, a, b⟩ := (e'.and (r2.same g hv hI)).exists
    omega

/-- **`P1647.TopsFixed`.** -/
theorem tops_fixed (hT : S48.TreeExists) (hF : S48.FanTheorem) : P1647.TopsFixed := by
  intro Ω _ p hp hm h
  filter_upwards [set3_ae hT hF hp hm, P1644.Gap3_of hT hF Ω p hp hm h] with z S hL hadm n t u s ht hu
  have g := S.ready.base
  have hV : P1311.Legal p z.1 z.2 h := hadm.mono fun j hj => hj.2.1
  by_cases hfr : ∃ᶠ j in atTop, OldTop (p.finite j z.1) (p.scale j) h z.2 n t u s
  swap
  · exact ⟨False, (not_frequently.1 hfr).mono fun j hj => eq_false hj⟩
  rcases here_or S.ready n with hc | hc
  swap
  · exfalso
    obtain ⟨j, ⟨y, _, h1, _⟩, h2⟩ := (hfr.and_eventually hc).exists
    obtain ⟨c, h3⟩ := P1311.state_caller (by rw [h1]; rfl)
    rw [h2] at h3; cases h3
  obtain ⟨a, v, hv, hf⟩ := follow g n hc
  have hfine := S.fine a v hv
  obtain ⟨f, x, C, e⟩ := P1644.cut_all S hv hf hc hV ht
  obtain ⟨f', y, C', e'⟩ := P1644.cut_all S hv hf hc hV hu
  -- the side at the second cut is shorter than everywhere before
  have rec1 : ∃ᶠ j in atTop, f j < f' j ∧ ∀ i, f j ≤ i → i < f' j → sideLen (p.finite j z.1) n (f' j) s < sideLen (p.finite j z.1) n i s := by
    refine (hfr.and_eventually (hc.and (e.and e'))).mono ?_
    rintro j ⟨⟨z1, w1, h1, h2, h3⟩, ⟨c, hc⟩, ⟨e1, e2⟩, e3, e4⟩
    rw [e1] at h1; rw [e3] at h2
    have h4 : f j < f' j := by
      by_contra h5
      have h0 : f' j ≤ f j := not_lt.1 h5
      obtain ⟨l, hl⟩ := P1311.state_caller (x := p.finite j z.1) (n := n) (by rw [h1]; rfl)
      have k0 : w1.frame.active ∈ w1.disk.boundary ∧ w1.frame.active ∈ z1.disk.boundary ∧ (f' j = f j → False) := by
        rcases Nat.eq_zero_or_pos (mosaicTrace (p.finite j z.1) n).length with k | k
        · have q1 : f j = 0 := by omega
          have q2 : f' j = 0 := by omega
          rw [q1] at h1; rw [q2] at h2
          cases h1.symm.trans h2
          exact absurd (List.getElem?_eq_some_iff.1 h3).1 (lt_irrefl _)
        · have vw := valid_state hc k h2
          have vz := valid_state hc k h1
          refine ⟨(mem_boundary vw).2 (.inl rfl), (mem_boundary vz).2 (.inr (.inr ⟨s, _, h3⟩)), fun q => ?_⟩
          rw [q] at h2; cases h1.symm.trans h2
          exact absurd (List.getElem?_eq_some_iff.1 h3).1 (lt_irrefl _)
      rcases h0.eq_or_lt with k | k
      · exact k0.2.2 k
      · exact active_gone hc k h2 h1 k0.2.1
    exact ⟨h4, fun i h5 h6 => old_below hc h4 h1 h2 h3 h5 h6⟩
  have hlt := P1513.order_persist g hv C.fin C'.fin (rec1.mono fun j hj => hj.1)
  have W : Win p z.1 a v f f' x y := ⟨C, C', hlt.mono fun j hj => hj.le⟩
  have rec2 : ∃ᶠ j in atTop, (mn p z.1 a f f' (P1644.num s) j : ℝ) / p.scale j = (len p z.1 a j (f' j) (P1644.num s) : ℝ) / p.scale j := by
    refine (rec1.and_eventually (hc.and (hf.and (e.and e')))).mono ?_
    rintro j ⟨⟨h1, h2⟩, ⟨c, hc⟩, hf, ⟨-, e2⟩, -, e4⟩
    rw [← P1644.low_mn hc hf e4 s, ← P1644.sideLen_eq hc hf e4 s]
    congr 2
    refine le_antisymm (low_le h1.le le_rfl s) ?_
    obtain ⟨i, h3, h4, h5⟩ := Nat.sInf_mem (s := {k | ∃ i, f j ≤ i ∧ i ≤ f' j ∧ k = sideLen (p.finite j z.1) n i s}) ⟨_, f j, le_rfl, h1.le, rfl⟩
    change _ ≤ sInf {k | ∃ i, f j ≤ i ∧ i ≤ f' j ∧ k = sideLen (p.finite j z.1) n i s}
    rw [h5]
    rcases h4.lt_or_eq with h4 | rfl
    · exact (h2 i h3 h4).le
    · exact le_rfl
  obtain ⟨μ, -, hμ⟩ := mn_limit g hv hfine W (P1644.num s)
  have before : x < y → ∀ l, Tendsto (fun j => (len p z.1 a j (f' j) (P1644.num s) : ℝ) / p.scale j) atTop (𝓝 l) → P143.BackAt (sw v (P1644.num s)) y l :=
    fun hxy l hl => by
      have : μ = l := tendsto_nhds_unique_of_frequently_eq hμ hl rec2
      exact ⟨x, hxy, fun r hr => this ▸ above g hv hfine W _ hμ hr.1 hr.2⟩
  have hxy : x ≤ y := not_lt.1 fun h1 => by
    obtain ⟨j, h2, h3⟩ := (hlt.and (P1514.lt_end g hv C'.fin C.fin h1)).exists; omega
  by_cases h0 : G (path v) y = 0
  · -- a neutral cut
    exfalso
    have h1 : x ≠ y := by
      rintro rfl
      obtain ⟨j, hj⟩ := hlt.exists
      exact hj.ne (C.same_flat C' h0 j)
    have h2 := lt_of_le_of_ne hxy h1
    exact C'.no_loc h0 (zero_le.trans_lt h2) (P1644.num s) ⟨_, .inl rfl, .inl (before h2 _ (lim_flat g hv hfine C'.lt h0 le_rfl (C'.fin.tendsto g hv) _))⟩
  obtain ⟨I, q, hq, hI, hfI⟩ := (C'.fin.resolve_left fun h1 => h0 h1.1).2
  have hx := fun h1 : x = y => (h1 ▸ C : Cut p z.1 a v f y).at_jump g hv h0 hI
  interval_cases q
  · -- just before a jump
    exfalso
    have h1 : x ≠ y := fun h1 => by
      rcases hx h1 with h2 | h2 <;> obtain ⟨j, a, b, c⟩ := (hlt.and (h2.and hfI)).exists <;> omega
    obtain ⟨s', hne, hs'⟩ := P1644.other (P1644.num s)
    exact no_back hfine hne hs' C'.lt h0 (before (lt_of_le_of_ne hxy h1) _
      (lim_before g hv C'.lt h0 hI le_rfl (C'.fin.tendsto g hv) (hfI.mono fun j hj => by omega) _))
  -- just after a jump
  have hval := cut_valid hV hu
  obtain ⟨i, rfl⟩ := after_only S hV hv hf hval h0 hI (by filter_upwards [e', hfI] with j a b; rw [a.1, b])
  have hd : ∀ᶠ j in atTop, (designatedStep (p.finite j z.1) (p.scale j) (mosaicRequests h) z.2 n i).isSome := hval.mono fun j hj => hj.2.2 i (.inr rfl)
  obtain ⟨r, hr, ha, hj⟩ := designated_request hd.exists.choose_spec
  obtain ⟨b, hb⟩ := sharp_lt (hL hadm n s (.afterJump i) (.afterJump i) t (.beforeJump i) hu hu ht (.before hr ha hj))
  refine ⟨b, ?_⟩
  filter_upwards [hb, hd, e, e', hfI, hlt, hc, P1514.ring_large g hv hf h0 hI 2] with j hb hd ⟨e1, e2⟩ ⟨e3, e4⟩ e5 e6 ⟨c, hc⟩ hlarge
  have e7 := after_eq hd
  rw [← hb]
  have e8 : requestStep (p.finite j z.1) (p.scale j) (mosaicRequests h) z.2 n (.beforeJump i) = I j := by omega
  simp only [lowAt]
  rw [low_self, e1, e8, e3, e5]
  have hlen : I j < (mosaicTrace (p.finite j z.1) n).length := by omega
  obtain ⟨z1, h1⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome hc e2)
  obtain ⟨y1, h2⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome hc hlen.le)
  obtain ⟨w1, h3⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome hc (show I j + 1 ≤ (mosaicTrace (p.finite j z.1) n).length by omega))
  refine propext ⟨?_, fun h4 => ?_⟩
  · rintro ⟨z2, w2, h4, h5, h6⟩
    rw [e1] at h4; rw [e3, e5] at h5
    cases h1.symm.trans h4; cases h3.symm.trans h5
    obtain ⟨k, h7, h8, h9⟩ := Nat.sInf_mem (s := {k | ∃ i, f j ≤ i ∧ i ≤ I j ∧ k = sideLen (p.finite j z.1) n i s}) ⟨_, f j, le_rfl, by omega, rfl⟩
    have h10 := old_below hc (show f j < I j + 1 by omega) h1 h3 h6 h7 (show k < I j + 1 by omega)
    rw [← h9] at h10
    exact_mod_cast h10
  · have h5 : sideLen (p.finite j z.1) n (I j + 1) s < low (p.finite j z.1) n (f j) (I j) s := by exact_mod_cast h4
    exact ⟨z1, w1, by rw [e1]; exact h1, by rw [e3, e5]; exact h3,
      old_step hc (by omega) h1 h2 h3 (List.getElem?_eq_getElem hlen) (fun s runs hs => hlarge _ s runs (List.getElem?_eq_getElem hlen) hs) h5⟩

end CriticalFK.P1648
