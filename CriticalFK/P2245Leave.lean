import CriticalFK.P2132Size
import CriticalFK.P1692Parts
import CriticalFK.P1649Sweep

/-! P2245: a sweep uses up a positive share of BOTH sides. A sweep never starts just before a designated jump (`Separate`), so its first cut is a neutral time or the time just
after a jump; there the limit path of each side goes below its value at once. So the least length over the sweep has a smaller limit than the length at its start (`leaves`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2245
open I01 S08 P965 P1153 P1374 P1338 P1644 P1645 P143 P1647

/-- A sweep does not start just before a designated jump of its caller. -/
theorem no_before {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} (A : P865.Fine x P q m) {i₀ i s : ℕ} {n : S12.Address} {t u : MosaicTime}
    (hr : q[i₀]? = some (.sweep n t u)) (hd : designatedStep x P q m n i = some s) : requestStep x P q m n t ≠ s := by
  intro h1
  obtain ⟨r, hi, ha, hj, h3, h4⟩ := P1692.designated_piece hd
  have hv := (A.valid _ _ hr).2.2.2
  rw [P865.request_eq] at hv
  have hlt := hv.2.2.1
  have e1 : (readMosaicPiece x P q m i₀ (.sweep n t u)).first = s := h1
  have hne : i₀ ≠ i := by rintro rfl; rw [hr] at hi; cases hi; cases hj
  have := A.separate _ _ _ _ hr hi hne
  unfold MosaicPiece.Separate at this
  rw [P865.request_eq, P865.request_eq] at this
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;>
    simp only [MosaicRequest.isJump, MosaicRequest.address, Bool.false_eq_true, false_and, or_false] at this ha <;>
    have := this ha.symm <;> omega

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}

/-- **The first cut of a sweep at a jump is the step after the jump.** -/
theorem first_after (S : Set3 p ω m) (hA : eventuallyAdmissible p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {i₀ : ℕ} {t u : MosaicTime}
    (hr : (mosaicRequests h)[i₀]? = some (.sweep n t u)) {f : ℕ → ℕ} {x : ℝ≥0} (C : Cut p ω a v f x)
    (e : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = f j) (h0 : G (path v) x ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I x) :
    ∀ᶠ j in atTop, f j = I j + 1 := by
  have g := S.ready.base
  have hF := hA.mono fun j hj => P865.fine_of hj
  have hV : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t := hF.mono fun j hj => by
    have := (hj.valid _ _ hr).2.2.2; rw [P865.request_eq] at this; exact this.1
  have hq : P1374.Positive (mosaicRequests h) := by
    intro r hr b ε hk
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    obtain ⟨j, hj⟩ := hF.exists
    have := (hj.valid _ _ hi).2.2.2
    rw [P865.request_eq] at this
    rcases hk with rfl | rfl | ⟨t, u, rfl⟩ <;> exact this.1
  have ts := C.fin.tendsto g hv
  -- a designated jump which is the first cut or the step before it
  have jump : ∀ i, (t = .beforeJump i ∨ t = .afterJump i) → ∀ᶠ j in atTop, f j = I j + 1 := fun i hi => by
    obtain ⟨I', τ, -, r1, r2, r3⟩ := designated_limit g hv hf hq (i := i) (hV.mono fun j hj => hj.2.2 i hi)
    rcases hi with rfl | rfl
    · exfalso
      obtain ⟨j, q1, q2⟩ := (hF.and r3).exists
      exact no_before q1 hr q2 (by simp [requestStep, q2])
    · have c : ∀ᶠ j in atTop, f j = I' j + 1 := by filter_upwards [e, r3] with j q1 q2; rw [← q1]; simp [requestStep, q2]
      have r4 := (at_tendsto g hv r2).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale))
      rw [add_zero] at r4
      have r5 := tendsto_nhds_unique ts (r4.congr' (c.mono fun j hj => by simp only [hj, Nat.cast_add, Nat.cast_one, add_div]))
      obtain rfl : x = τ := NNReal.coe_injective r5
      filter_upwards [c, r2.same g hv hI] with j q1 q2; rw [q1, q2]
  cases t with
  | start =>
    have : (x : ℝ) = 0 := tendsto_nhds_unique ts (tendsto_const_nhds.congr' (e.mono fun j hj => by
      change (0:ℝ) = (f j : ℝ) / T p j
      rw [← hj]; simp [requestStep]))
    exact absurd (by rw [NNReal.coe_eq_zero.1 this]; exact G_zero _) h0
  | stop => obtain ⟨j, hj⟩ := hV.exists; exact absurd rfl hj.2.1
  | beforeJump i => exact jump i (.inl rfl)
  | afterJump i => exact jump i (.inr rfl)
  | mark lo hi k =>
    obtain ⟨j, hj⟩ := hV.exists
    obtain ⟨b1, b2, b3, -⟩ := hj.1
    have h6 := floor_time g (mosaicTime m (.mark lo hi k)).toNNReal
    have : x = (mosaicTime m (.mark lo hi k)).toNNReal := NNReal.coe_injective (tendsto_nhds_unique ts (h6.congr' (e.mono fun j hj => by
      change _ = (f j : ℝ) / T p j
      rw [← hj, Real.coe_toNNReal _ (b1.trans b3.le)]; rfl)))
    exact absurd (this ▸ (S.ready.quiet lo hi k b2 a v hv).1) h0

/-- **A side leaves its level at once**: over a sweep the least length has a smaller limit than the length at the start. -/
theorem leaves (S : Set3 p ω m) (hA : eventuallyAdmissible p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {i₀ : ℕ} {t u : MosaicTime}
    (hr : (mosaicRequests h)[i₀]? = some (.sweep n t u)) {f f' : ℕ → ℕ} {x y : ℝ≥0} (W : Win p ω a v f f' x y)
    (e : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = f j) (hlt : ∀ᶠ j in atTop, f j < f' j) (s : Fin 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ρ * p.scale j < (len p ω a j (f j) s : ℝ) - mn p ω a f f' s j := by
  have g := S.ready.base
  have hF := S.fine a v hv
  obtain ⟨s', hne, hs⟩ := other s
  have hx : (x : ℝ≥0∞) < life v := W.first.lt
  obtain ⟨b, -, hb⟩ := mn_limit g hv hF W s
  have tf := W.first.fin.tendsto g hv
  -- the limit of the length at the start
  have key : ∃ c, Tendsto (fun j => (len p ω a j (f j) s : ℝ) / p.scale j) atTop (𝓝 c) ∧ c = sw v s x ∧ x < y := by
    have hxy : x ≤ y := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto tf (W.last.fin.tendsto g hv) (by
      filter_upwards [W.le, (T_atTop g.scale).eventually_gt_atTop 0] with j q1 q2 using div_le_div_of_nonneg_right (by exact_mod_cast q1) q2.le))
    by_cases h0 : G (path v) x = 0
    · refine ⟨_, lim_flat g hv hF hx h0 le_rfl tf s, rfl, lt_of_le_of_ne hxy ?_⟩
      rintro rfl
      obtain ⟨j, hj⟩ := hlt.exists
      exact hj.ne (W.first.same_flat W.last h0 j)
    · obtain ⟨I, hI⟩ := jump_at g hv hx h0
      have h1 := first_after S hA hv hf hr W.first e h0 hI
      refine ⟨_, lim_after g hv hx h0 hI le_rfl tf (h1.mono fun j hj => by omega) s, rfl, lt_of_le_of_ne hxy ?_⟩
      rintro rfl
      rcases W.last.at_jump g hv h0 hI with c | c <;> obtain ⟨j, q1, q2, q3⟩ := (h1.and (c.and hlt)).exists <;> omega
  obtain ⟨c, hc, ec, hxy⟩ := key
  have hP := g.scale.eventually_gt_atTop 0
  have hbc : b ≤ c := le_of_tendsto_of_tendsto hb hc (by
    filter_upwards [W.le, hP] with j q1 q2 using div_le_div_of_nonneg_right (by exact_mod_cast mn_le le_rfl q1) q2.le)
  have hlt' : b < c := by
    refine lt_of_le_of_ne hbc fun hbc => ?_
    have F : FwdAt (sw v s) x (sw v s x) := ⟨y, hxy, fun r hr => ec ▸ hbc ▸ above g hv hF W s hb hr.1 hr.2⟩
    by_cases h0 : G (path v) x = 0
    · rcases eq_or_lt_of_le (zero_le (a := x)) with h1 | h1
      · rw [← h1] at F hx
        exact hF 0 0 0 hx ⟨s, s', hne, .inr (.inr (.inr (.inr (.inl F))))⟩
      · exact W.first.no_loc h0 h1 s ⟨_, .inl rfl, .inr F⟩
    · exact no_fwd hF hne hs hx h0 F
  refine ⟨(c - b) / 2, by linarith, ?_⟩
  filter_upwards [(hc.sub hb).eventually (lt_mem_nhds (show (c - b) / 2 < c - b by linarith)), hP] with j q1 q2
  rwa [← sub_div, lt_div_iff₀ q2] at q1

end CriticalFK.P2245
