import CriticalFK.P1644
import CriticalFK.P865Rings

/-! P1689: at the end of a sweep each side is longer than its least length over the sweep, by more than any constant from some
size on. The end is a neutral mark or the step in front of a designated jump; neither is a record of the limit path. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1689
open I01 S08 P1153 P1374 P1160 P965 P1644 P143

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode}

/-- The request behind a designated step. -/
theorem designated_request {x : PalmSample} {P : ℝ} {q : MosaicRequests} {i k : ℕ} (h : designatedStep x P q m n i = some k) :
    ∃ r, q[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧ (readMosaicPiece x P q m i r).first = k ∧
      ((readMosaicPiece x P q m i r).Valid P q m → (readMosaicPiece x P q m i r).last = k + 1) := by
  have ex : ∀ {f κ}, (mosaicJumpIndices x n P κ f)[m.2[i]?.getD 0]? = some k → ∃ e, mosaicJump x n P κ f (m.2[i]?.getD 0) = some (k, e) := by
    intro f κ h2
    have h3 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? h2)).1
    exact ⟨(mosaicTrace x n)[k], by unfold mosaicJump; rw [h2]; simp [List.getElem?_eq_getElem h3]⟩
  unfold designatedStep at h
  cases hq : q[i]? with
  | none => rw [hq] at h; simp at h
  | some r =>
    rw [hq] at h
    cases r with
    | bridge b ε =>
      dsimp only at h
      split_ifs at h with hb
      subst hb
      obtain ⟨e, he⟩ := ex h
      exact ⟨_, rfl, rfl, rfl, by simp [readMosaicPiece, MosaicRequest.address, he], fun _ => by simp [readMosaicPiece, MosaicRequest.address, he]⟩
    | face b ε =>
      dsimp only at h
      split_ifs at h with hb
      subst hb
      obtain ⟨e, he⟩ := ex h
      exact ⟨_, rfl, rfl, rfl, by simp [readMosaicPiece, MosaicRequest.address, he], fun _ => by simp [readMosaicPiece, MosaicRequest.address, he]⟩
    | chunk b ε t u =>
      dsimp only at h
      split_ifs at h with hb
      subst hb
      obtain ⟨e, he⟩ := ex h
      exact ⟨_, rfl, rfl, rfl, by simp [readMosaicPiece, MosaicRequest.address, he], fun _ => by simp [readMosaicPiece, MosaicRequest.address, he]⟩
    | _ => simp at h

/-- **The end of a sweep at a jump time is the step in front of the jump.** -/
theorem end_before (S : Set3 p ω m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {h i : ℕ}
    (hA : ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m) {t u : MosaicTime}
    (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (hq : P1374.Positive (mosaicRequests h)) {f' : ℕ → ℕ} {y : ℝ≥0}
    (C : Cut p ω a v f' y) (he : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u = f' j)
    (h0 : G (path v) y ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I y) : ∀ᶠ j in atTop, f' j = I j := by
  have g := S.ready.base
  have hV := hA.mono fun j hj => (P865.fine_of hj).valid i _ hi
  have hu : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n u := hV.mono fun j hj => hj.2.2.2.2.1
  have hlt : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t <
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u := hV.mono fun j hj => hj.2.2.2.2.2.1
  have ty := C.fin.tendsto g hv
  cases u with
  | start => obtain ⟨j, hj⟩ := hlt.exists; exact absurd hj (Nat.not_lt_zero _)
  | stop => obtain ⟨j, hj⟩ := hu.exists; exact absurd rfl hj.2.1
  | mark lo hi' k =>
    obtain ⟨j, hj⟩ := hu.exists
    obtain ⟨b1, b2, b3, -⟩ := hj.1
    have h6 := floor_time g (mosaicTime m (.mark lo hi' k)).toNNReal
    have e : y = (mosaicTime m (.mark lo hi' k)).toNNReal := NNReal.coe_injective (tendsto_nhds_unique ty (h6.congr' (he.mono fun j hj => by
      dsimp only
      rw [← hj, Real.coe_toNNReal _ (b1.trans b3.le)]; rfl)))
    exact absurd (e ▸ (S.ready.quiet lo hi' k b2 a v hv).1) h0
  | beforeJump k =>
    obtain ⟨I', τ, -, r1, r2, r3⟩ := designated_limit g hv hf hq (i := k) (hu.mono fun j hj => hj.2.2 k (.inl rfl))
    have r4 : ∀ᶠ j in atTop, f' j = I' j := by
      filter_upwards [he, r3] with j q1 q2
      rw [← q1]; simp [requestStep, q2]
    have r5 : y = τ := NNReal.coe_injective (tendsto_nhds_unique ty ((at_tendsto g hv r2).congr' (r4.mono fun j hj => by simp only [hj])))
    subst r5
    filter_upwards [r4, r2.same g hv hI] with j q1 q2 using q1.trans q2
  | afterJump k =>
    obtain ⟨I', τ, -, r1, r2, r3⟩ := designated_limit g hv hf hq (i := k) (hu.mono fun j hj => hj.2.2 k (.inr rfl))
    obtain ⟨j, q1, q2, q3⟩ := (hA.and (r3.and hlt)).exists
    exfalso
    obtain ⟨r, s1, s2, s3, s4, s5⟩ := designated_request q2
    have A := P865.fine_of q1
    have s6 := s5 (A.valid k r s1)
    have e1 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.afterJump k) = I' j + 1 := by simp [requestStep, q2]
    rw [e1] at q3
    have hne : i ≠ k := by rintro rfl; cases hi.symm.trans s1; cases s3
    have hS := A.separate i _ k r hi s1 hne
    have e2 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t (.afterJump k))).last = I' j + 1 := e1
    have e3 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t (.afterJump k))).first =
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t := rfl
    unfold MosaicPiece.Separate at hS
    rw [P865.request_eq, P865.request_eq] at hS
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at s3 <;>
      (rcases hS s2.symm with h | h | h
       · rw [e2, s4] at h; omega
       · rw [e3, s6] at h; omega
       · exact absurd h.1 (by simp [MosaicRequest.isJump]))

/-- **The end is above the least length.** -/
theorem end_above (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {x y : ℝ≥0}
    (W : Win p ω a v f f' x y) (hlt : ∀ᶠ j in atTop, f j < f' j)
    (hb : G (path v) y ≠ 0 → ∀ I, At p ω a v I y → ∀ᶠ j in atTop, f' j = I j) (s : Fin 2) (K : ℕ) :
    ∀ᶠ j in atTop, mn p ω a f f' s j + K < len p ω a j (f' j) s := by
  obtain ⟨μ, -, hμ⟩ := mn_limit g hv hF W s
  obtain ⟨s', hne, hs⟩ := other s
  have ty := W.last.fin.tendsto g hv
  have hP := g.scale.eventually_gt_atTop 0
  have hxy : x ≤ y := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (W.first.fin.tendsto g hv) ty (by
    filter_upwards [hlt, (T_atTop g.scale).eventually_gt_atTop 0] with j r1 r2
      using div_le_div_of_nonneg_right (by exact_mod_cast r1.le) r2.le))
  have le : ∀ {h}, Tendsto (fun j => (len p ω a j (f' j) s : ℝ) / p.scale j) atTop (𝓝 h) → μ ≤ h := fun hh => by
    refine le_of_tendsto_of_tendsto hμ hh ?_
    filter_upwards [W.le, hP] with j r1 r2
    exact div_le_div_of_nonneg_right (by exact_mod_cast mn_le r1 le_rfl) r2.le
  have back : x < y → BackAt (sw v s) y μ := fun h => ⟨x, h, fun r hr => above g hv hF W s hμ hr.1 hr.2⟩
  obtain ⟨h, hh, hgt⟩ : ∃ h, Tendsto (fun j => (len p ω a j (f' j) s : ℝ) / p.scale j) atTop (𝓝 h) ∧ μ < h := by
    by_cases h0 : G (path v) y = 0
    · have hh := lim_flat g hv hF W.last.lt h0 le_rfl ty s
      refine ⟨_, hh, lt_of_le_of_ne (le hh) fun e => ?_⟩
      rcases eq_or_lt_of_le hxy with rfl | hx
      · obtain ⟨j, hj⟩ := hlt.exists
        exact absurd (W.first.same_flat W.last h0 j) hj.ne
      · exact W.last.no_loc h0 (zero_le.trans_lt hx) s ⟨μ, .inl e.symm, .inl (back hx)⟩
    · obtain ⟨I, hI⟩ := P1644.jump_at g hv W.last.lt h0
      have h1 := hb h0 I hI
      have hh := lim_before g hv W.last.lt h0 hI le_rfl ty (h1.mono fun j hj => hj.le) s
      refine ⟨_, hh, lt_of_le_of_ne (le hh) fun e => ?_⟩
      rcases eq_or_lt_of_le hxy with rfl | hx
      · rcases W.first.at_jump g hv h0 hI with h2 | h2 <;> obtain ⟨j, q1, q2, q3⟩ := (hlt.and (h1.and h2)).exists <;> omega
      · exact no_back hF hne hs W.last.lt h0 (e ▸ back hx)
  have h2 := (hh.sub hμ).pos_mul_atTop (sub_pos.2 hgt) g.scale
  filter_upwards [h2.eventually_gt_atTop (K:ℝ), hP] with j q1 q2
  rw [sub_mul, div_mul_cancel₀ _ q2.ne', div_mul_cancel₀ _ q2.ne'] at q1
  have : ((mn p ω a f f' s j + K : ℕ) : ℝ) < len p ω a j (f' j) s := by push_cast; linarith
  exact_mod_cast this

/-- **Every sweep of a chart keeps more and more new slots on both sides.** -/
theorem sweep_grows (S : Set3 p ω m) {h i : ℕ} (hA : ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m)
    {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (s : F14.Side) (K : ℕ) : ∀ᶠ j in atTop,
      low (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u) s + K <
      sideLen (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u) s := by
  have g := S.ready.base
  have hV := hA.mono fun j hj => hj.2.1
  have hV' := hA.mono fun j hj => (P865.fine_of hj).valid i _ hi
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := hV'.mono fun j hj => P1311.state_caller hj.2.1
  obtain ⟨a, v, hv, hf⟩ := follow g n hc
  have hq : P1374.Positive (mosaicRequests h) := P1311.Legal.positive (p := p) (ω := ω) (m := m) hV
  have hm := List.mem_of_getElem? hi
  obtain ⟨f, x, C, e⟩ := cut_all S hv hf hc hV (.sweep_first hm)
  obtain ⟨f', y, C', e'⟩ := cut_all S hv hf hc hV (.sweep_last hm)
  have hlt : ∀ᶠ j in atTop, f j < f' j := by
    filter_upwards [hV', e, e'] with j q1 q2 q3
    rw [← q2.1, ← q3.1]; exact q1.2.2.2.2.2.1
  have key := end_above g hv (S.fine a v hv) ⟨C, C', hlt.mono fun j hj => hj.le⟩ hlt
    (fun h0 I hI => end_before S hv hf hA hi hq C' (e'.mono fun j hj => hj.1) h0 hI) (num s) K
  filter_upwards [key, hc, hf, e, e'] with j q1 ⟨c, q2⟩ q3 q4 q5
  rw [q4.1, q5.1, low_mn q2 q3 q5.2 s, sideLen_eq q2 q3 q5.2 s]
  exact q1

end CriticalFK.P1689
#print axioms CriticalFK.P1689.sweep_grows
