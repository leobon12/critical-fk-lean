import CriticalFK.P1798Limit
import CriticalFK.P1798Rim
import CriticalFK.P1629Compiler

/-! P1798: `P1629.Gap2`: every arc of a rim has a part which one bridge takes off. An arc contains an interval of heights on one side
(`rim_piece`); one jump of the limit path carries the running minimum over a part of this interval (`cross`); the step at this jump is a
bridge on this side, and the slots at these heights are still the first ones (`kept`), so they are an arc of the rim of the child. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1798
open I01 S08 P873 P1153 P1374 P1644
open P1629 (ArcAt Kid RimSupply)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

theorem ev_lt {P f g : ℕ → ℝ} {x y : ℝ} (hP : Tendsto P atTop atTop) (hf : Tendsto (fun j => f j / P j) atTop (𝓝 x))
    (hg : Tendsto (fun j => g j / P j) atTop (𝓝 y)) (h : x < y) : ∀ᶠ j in atTop, f j < g j := by
  filter_upwards [hf.eventually_lt hg h, hP.eventually_gt_atTop 0] with j h1 h2
  rwa [div_lt_div_iff_of_pos_right h2] at h1

theorem self_lim {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) (x : ℝ) : Tendsto (fun j => x * P j / P j) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0] with j h
  rw [mul_div_cancel_right₀ _ h.ne']

/-- The source slot of a caller. -/
def src (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (j : ℕ) : ℕ := ((finiteCaller (p.finite j ω) a).map (·.sourceIndex)).getD 0

/-- The first frame. -/
theorem first_ev (T : P1697.Typ p ω) (hv : (p.limit ω).tree a = .inr v) : ∀ᶠ j in atTop, ∃ c z0, finiteCaller (p.finite j ω) a = some c ∧
    requestState (p.finite j ω) a 0 = some z0 ∧ c.disk.boundary.length = len p ω a j 0 0 + len p ω a j 0 1 + 2 ∧
    |(src p ω a j : ℝ) - P560.sourceOf (P1697.tr p ω j a) * c.disk.boundary.length| ≤ 1 ∧
    (∀ h < len p ω a j 0 0, (z0.frame.sideList (sg 0))[h]? = c.disk.boundary[(src p ω a j + len p ω a j 0 0 - h) % c.disk.boundary.length]?) ∧
    ∀ h < len p ω a j 0 1, (z0.frame.sideList (sg 1))[h]? = c.disk.boundary[(src p ω a j + len p ω a j 0 0 + 2 + h) % c.disk.boundary.length]? := by
  obtain ⟨v', hv', hg⟩ := P964.present T.conv.good a
  cases hv.symm.trans hv'
  filter_upwards [P1697.data_ev T a, (P872.present_ae (T.conv.node a)).2 v hv hg.life_pos] with j ⟨c, a1, a2, _, _, a5, a6⟩ ⟨c', b1, b2⟩
  cases a1.symm.trans b1
  have hval := P964.finite_valid a1
  obtain ⟨t, ht⟩ : ∃ t, c.target (p.finite j ω).2.1 = some t := by
    cases h : c.target (p.finite j ω).2.1 with
    | none => simp [callerTrace, h] at b2
    | some t => exact ⟨t, rfl⟩
  have ht1 := P656.target_spec ht
  have ht2 : t ∈ c.disk.boundary := hval.2.1 t ht1.1
  have ht3 : c.disk.boundary.idxOf t < c.disk.boundary.length := List.idxOf_lt_length_iff.2 ht2
  have hne : c.sourceIndex ≠ c.disk.boundary.idxOf t := fun h => ht1.2 (by
    simp only [FanCaller.active, h, List.getElem?_idxOf ht2, Option.getD_some])
  have hs : requestState (p.finite j ω) a 0 = some ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ := by
    simp [requestState, a1, ht]
  have hl := state_len hs
  have l0 : (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).left.length = len p ω a j 0 0 := by
    unfold len; rw [← hl]; rfl
  have l1 : (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).right.length = len p ω a j 0 1 := by
    unfold len; rw [← hl]; rfl
  have hsrc : src p ω a j = c.sourceIndex := by simp [src, a1]
  obtain ⟨h1, h2, h3⟩ := frame_place a5 ht3 hne
  rw [l0] at h1 h2 h3
  rw [l1] at h1 h3
  rw [hsrc]
  refine ⟨c, _, a1, hs, h1.symm, ?_, h2, h3⟩
  rw [P656.boundary_length]; exact a6

theorem start_lim (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) (hl : 0 < life v) (i : Fin 2) :
    Tendsto (fun j => (len p ω a j 0 i : ℝ) / p.scale j) atTop (𝓝 (sw v i 0)) :=
  lim_flat g hv hF (θ := 0) (by exact_mod_cast hl) (G_zero _) le_rfl (i := fun _ => 0) (by simp) i

/-- A place in a shifted window. -/
theorem mod_window {q per lo ln κ : ℕ} (h1 : lo + κ * per ≤ q) (h2 : q < lo + ln + κ * per) (h3 : lo + ln ≤ per) :
    lo ≤ q % per ∧ q % per < lo + ln := by
  have e : q = (q - κ * per) + per * κ := by rw [mul_comm per]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **An arc of the rim contains an interval of heights on one side.** -/
theorem rim_piece (T : P1697.Typ p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {S : ℕ → Set ℕ} (hS : ArcAt p ω a S) :
    ∃ (i : Fin 2) (u w : ℝ), 0 < u ∧ u < w ∧ w < sw v i 0 ∧ ∀ᶠ j in atTop, ∀ z0, requestState (p.finite j ω) a 0 = some z0 → ∀ h : ℕ,
      u * p.scale j ≤ h → h ≤ w * p.scale j → ∀ x, (z0.frame.sideList (sg i))[h]? = some x → x ∈ S j := by
  have g := T.base
  have hP := g.scale
  obtain ⟨v', hv', hg⟩ := P964.present T.conv.good a
  cases hv.symm.trans hv'
  obtain ⟨lo, ln, α, ℓ, hℓ, hlo, hln, hev⟩ := hS
  have m0 := start_lim g hv hF hg.life_pos 0
  have m1 := start_lim g hv hF hg.life_pos 1
  have fe := first_ev T hv
  set W0 := sw v 0 0
  set W1 := sw v 1 0
  set per : ℕ → ℕ := fun j => len p ω a j 0 0 + len p ω a j 0 1 + 2 with hper
  have one : ∀ x : ℝ, Tendsto (fun j => x / p.scale j) atTop (𝓝 0) := fun x => tendsto_const_nhds.div_atTop hP
  have pl : Tendsto (fun j => (per j : ℝ) / p.scale j) atTop (𝓝 (W0 + W1)) := by
    have := (m0.add m1).add (one 2)
    rw [add_zero] at this
    exact this.congr fun j => by simp only [hper]; push_cast; ring
  obtain ⟨σ, sl⟩ : ∃ σ, Tendsto (fun j => (src p ω a j : ℝ) / p.scale j) atTop (𝓝 σ) := by
    refine ⟨P560.sourceOf ((p.limit ω).tree a) * (W0 + W1), ?_⟩
    have h1 := (P1697.source_lim' T a).mul pl
    have h2 : Tendsto (fun j => (src p ω a j : ℝ) / p.scale j - P560.sourceOf (P1697.tr p ω j a) * ((per j : ℝ) / p.scale j)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (one 1)
      filter_upwards [fe, hP.eventually_gt_atTop 0] with j ⟨c, z0, _, _, b1, b2, _⟩ hj
      rw [b1] at b2
      rw [Real.norm_eq_abs, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hj]
      exact div_le_div_of_nonneg_right b2 hj.le
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3.congr fun j => by ring
  have nn : ∀ {f : ℕ → ℕ} {x : ℝ}, Tendsto (fun j => (f j : ℝ) / p.scale j) atTop (𝓝 x) → 0 ≤ x := fun h =>
    ge_of_tendsto h ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  have hσ := nn sl
  have hα := nn hlo
  have hW0 := nn m0
  have hW1 := nn m1
  have harc : ∀ᶠ j in atTop, lo j + ln j ≤ per j := by
    filter_upwards [hev, fe] with j ⟨d, h1, h2, _⟩ ⟨c, z0, b1, _, b2, _⟩
    cases h1.symm.trans b1
    exact h2.trans b2.le
  have hsum : α + ℓ ≤ W0 + W1 := le_of_tendsto_of_tendsto (hlo.add hln) pl (by
    filter_upwards [harc, hP.eventually_gt_atTop 0] with j h1 h2
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le)
  have hσL : σ ≤ W0 + W1 := by
    refine le_of_tendsto_of_tendsto sl pl ?_
    filter_upwards [P1697.data_ev T a, fe, hP.eventually_gt_atTop 0] with j ⟨c, a1, _, _, _, a5, _⟩ ⟨c', z0, b1, _, b2, _⟩ h2
    cases a1.symm.trans b1
    refine div_le_div_of_nonneg_right ?_ h2.le
    have : src p ω a j = c.sourceIndex := by simp [src, a1]
    rw [this]
    exact_mod_cast a5.le.trans b2.le
  -- a point inside of the arc which is no end of a side
  obtain ⟨β, ⟨⟨b1, b2⟩, b3⟩⟩ : (Ioo α (α + ℓ) \ {σ, σ + W0, σ + W0 - (W0 + W1)}).Nonempty :=
    ((Ioo_infinite (by linarith)).sdiff (Set.toFinite _)).nonempty
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at b3
  obtain ⟨b3, b4, b5⟩ := b3
  obtain ⟨κ, k1, k2, k3⟩ : ∃ κ : ℕ, σ < β + κ * (W0 + W1) ∧ β + κ * (W0 + W1) < σ + (W0 + W1) ∧ β + κ * (W0 + W1) ≠ σ + W0 := by
    rcases lt_or_gt_of_ne b3 with h | h
    · refine ⟨1, ?_, ?_, fun h => b5 ?_⟩ <;> push_cast at * <;> linarith
    · refine ⟨0, ?_, ?_, fun h => b4 ?_⟩ <;> push_cast at * <;> linarith
  have kl : Tendsto (fun j => ((κ * per j : ℕ) : ℝ) / p.scale j) atTop (𝓝 (κ * (W0 + W1))) :=
    (pl.const_mul (κ : ℝ)).congr fun j => by push_cast; ring
  rcases lt_or_gt_of_ne k3 with h | h
  · -- left
    set η := σ + W0 - (β + κ * (W0 + W1)) with hη
    obtain ⟨ε, h0, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < η ∧ ε < W0 - η ∧ ε < β - α ∧ ε < α + ℓ - β := by
      obtain ⟨ε, h1, h2⟩ := exists_between (show (0:ℝ) < min (min η (W0 - η)) (min (β - α) (α + ℓ - β)) from
        lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
      simp only [lt_min_iff] at h2
      exact ⟨ε, h1, h2.1.1, h2.1.2, h2.2.1, h2.2.2⟩
    refine ⟨0, η - ε, η + ε, by linarith, by linarith, by linarith, ?_⟩
    have q1 := ev_lt (f := fun j => (lo j : ℝ) + ((κ * per j : ℕ) : ℝ) + (η + ε) * p.scale j) (g := fun j => (src p ω a j : ℝ) + (len p ω a j 0 0 : ℝ)) hP
      (((hlo.add kl).add (self_lim hP (η + ε))).congr fun j => by ring) ((sl.add m0).congr fun j => by ring) (by linarith)
    have q2 := ev_lt (g := fun j => (lo j : ℝ) + (ln j : ℝ) + ((κ * per j : ℕ) : ℝ) + (η - ε) * p.scale j) (f := fun j => (src p ω a j : ℝ) + (len p ω a j 0 0 : ℝ)) hP
      ((sl.add m0).congr fun j => by ring) ((((hlo.add hln).add kl).add (self_lim hP (η - ε))).congr fun j => by ring) (by linarith)
    have q3 := ev_lt (f := fun j => (η + ε) * p.scale j) (g := fun j => (len p ω a j 0 0 : ℝ)) hP (self_lim hP _) m0 (by linarith)
    filter_upwards [fe, hev, harc, q1, q2, q3] with j ⟨c, z0, c1, c2, c3, _, c4, _⟩ ⟨d, d1, _, d2⟩ r0 r1 r2 r3 z hz h hh1 hh2 x hx
    cases c2.symm.trans hz
    cases c1.symm.trans d1
    have s1 : h < len p ω a j 0 0 := by have := hh2.trans_lt r3; exact_mod_cast this
    have s2 : lo j + κ * per j + h ≤ src p ω a j + len p ω a j 0 0 := by
      have : (lo j : ℝ) + ((κ * per j : ℕ) : ℝ) + h ≤ src p ω a j + len p ω a j 0 0 := by linarith
      exact_mod_cast this
    have s3 : src p ω a j + len p ω a j 0 0 < lo j + ln j + κ * per j + h := by
      have : (src p ω a j : ℝ) + len p ω a j 0 0 < lo j + ln j + ((κ * per j : ℕ) : ℝ) + h := by linarith
      exact_mod_cast this
    rw [c4 h s1, c3] at hx
    obtain ⟨t1, t2⟩ := mod_window (κ := κ) (q := src p ω a j + len p ω a j 0 0 - h) (by omega) (by omega) r0
    rw [d2]
    exact ⟨_, t1, t2, hx⟩
  · -- right
    set η := β + κ * (W0 + W1) - (σ + W0) with hη
    obtain ⟨ε, h0, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < η ∧ ε < W1 - η ∧ ε < β - α ∧ ε < α + ℓ - β := by
      obtain ⟨ε, h1, h2⟩ := exists_between (show (0:ℝ) < min (min η (W1 - η)) (min (β - α) (α + ℓ - β)) from
        lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
      simp only [lt_min_iff] at h2
      exact ⟨ε, h1, h2.1.1, h2.1.2, h2.2.1, h2.2.2⟩
    refine ⟨1, η - ε, η + ε, by linarith, by linarith, by linarith, ?_⟩
    have q1 := ev_lt (f := fun j => (lo j : ℝ) + ((κ * per j : ℕ) : ℝ)) (g := fun j => (src p ω a j : ℝ) + (len p ω a j 0 0 : ℝ) + (η - ε) * p.scale j) hP
      ((hlo.add kl).congr fun j => by ring) (((sl.add m0).add (self_lim hP (η - ε))).congr fun j => by ring) (by linarith)
    have q2 := ev_lt (g := fun j => (lo j : ℝ) + (ln j : ℝ) + ((κ * per j : ℕ) : ℝ)) (f := fun j => (src p ω a j : ℝ) + (len p ω a j 0 0 : ℝ) + 2 + (η + ε) * p.scale j) hP
      ((((sl.add m0).add (one 2)).add (self_lim hP (η + ε))).congr fun j => by ring) (((hlo.add hln).add kl).congr fun j => by ring) (by linarith)
    have q3 := ev_lt (f := fun j => (η + ε) * p.scale j) (g := fun j => (len p ω a j 0 1 : ℝ)) hP (self_lim hP _) m1 (by linarith)
    filter_upwards [fe, hev, harc, q1, q2, q3] with j ⟨c, z0, c1, c2, c3, _, _, c4⟩ ⟨d, d1, _, d2⟩ r0 r1 r2 r3 z hz h hh1 hh2 x hx
    cases c2.symm.trans hz
    cases c1.symm.trans d1
    have s1 : h < len p ω a j 0 1 := by have := hh2.trans_lt r3; exact_mod_cast this
    have s2 : lo j + κ * per j ≤ src p ω a j + len p ω a j 0 0 + h := by
      have : (lo j : ℝ) + ((κ * per j : ℕ) : ℝ) ≤ src p ω a j + len p ω a j 0 0 + h := by linarith
      exact_mod_cast this
    have s3 : src p ω a j + len p ω a j 0 0 + 2 + h < lo j + ln j + κ * per j := by
      have : (src p ω a j : ℝ) + len p ω a j 0 0 + 2 + h < lo j + ln j + ((κ * per j : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    rw [c4 h s1, c3] at hx
    obtain ⟨t1, t2⟩ := mod_window (κ := κ) (q := src p ω a j + len p ω a j 0 0 + 2 + h) (by omega) (by omega) r0
    rw [d2]
    exact ⟨_, t1, t2, hx⟩

/-- Before the jump step the side is longer than the running minimum of the limit. -/
theorem above (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) {I : ℕ → ℕ} (hI : At p ω a v I θ)
    {i : Fin 2} {y y' : ℝ} (hy : y' < y) (hs : ∀ s < θ, y ≤ sw v i s) : ∀ᶠ j in atTop, ∀ k ≤ I j, y' * p.scale j < len p ω a j k i := by
  obtain ⟨ε₀, h0, hA⟩ := hI
  obtain ⟨δ, hδ, h1⟩ := exists_between (show (0:ℝ) < min (1/2) (min (y - y') (ε₀ / 10)) from
    lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
  simp only [lt_min_iff] at h1
  obtain ⟨d1, d2, d3⟩ := h1
  have hlt := lt_top (g.life a v hv) hθ
  filter_upwards [change g hv hδ d1.le, hA (10 * δ) (by linarith), (T_atTop g.scale).eventually_gt_atTop 0, g.scale.eventually_gt_atTop 0]
    with j ⟨l, l1, l2, M⟩ hA hT hP k hk
  have hl : (l θ : ℝ) = (I j + 1) / T p j := (hA _ M).2.2
  let z : ℝ≥0 := ⟨(k : ℝ) / T p j, by positivity⟩
  have hz : (z : ℝ) = k / T p j := rfl
  have e : l (l.symm z) = z := l.apply_symm_apply z
  have h2 : l.symm z < θ := by
    rw [← l.lt_iff_lt, e, ← NNReal.coe_lt_coe, hl, hz]
    refine div_lt_div_of_pos_right ?_ hT
    have : (k : ℝ) ≤ I j := by exact_mod_cast hk
    linarith
  have h3 : l.symm z ≤ top v := by
    have h4 : (θ : ℝ) ≤ top v := by linarith
    exact h2.le.trans (by exact_mod_cast h4)
  have h4 := l2 _ h3 i
  have h5 : ⌊T p j * (l (l.symm z) : ℝ)⌋₊ = k := by rw [e, hz, mul_div_cancel₀ _ hT.ne', Nat.floor_natCast]
  rw [h5] at h4
  have h6 := hs _ h2
  have h7 : y' < (len p ω a j k i : ℝ) / p.scale j := by linarith [(abs_le.1 h4).1]
  rwa [lt_div_iff₀ hP] at h7

/-- **At one sample.** -/
theorem rimSupply_at (T : P1697.Typ p ω) (hF : ∀ A, NodeTyp (P1160.val (p.limit ω) A)) (hL : ∀ A, NodeLow (P1160.val (p.limit ω) A)) : RimSupply p ω := by
  rintro a ⟨v, hv⟩ S hS
  have g := T.base
  have hP := g.scale
  have hF' : Fine (side (path v), life v) := by
    have := (hF a).1; unfold P1160.val at this; rw [hv] at this; exact this
  have hL' : Low (side (path v), life v) := by
    have := hL a; unfold P1160.val at this; rw [hv] at this; exact this
  obtain ⟨i, u, w, hu, huw, hw0, hpiece⟩ := rim_piece T hv hF' hS
  obtain ⟨τ, hτ, x, y, hux, hxy, hyw, hτx, hbef⟩ := cross hL' i hu huw
  change sw v i τ ≤ x at hτx
  change ∀ s < τ, y ≤ sw v i s at hbef
  obtain ⟨v', hv', hg⟩ := P964.present T.conv.good a
  cases hv.symm.trans hv'
  -- the jump
  have hτ0 : 0 < τ := pos_iff_ne_zero.2 fun h => by rw [h] at hτx; linarith
  have hnb := P143.leftNeBot hτ0
  set Wl := Function.leftLim (sw v i) τ with hWl
  have hyl : y ≤ Wl := ge_of_tendsto ((side (path v) i).property.tendsto_nhdsLT_leftLim τ) (by
    filter_upwards [self_mem_nhdsWithin] with s hs using hbef s hs)
  have hG : G (path v) τ ≠ 0 := fun h => by
    have := flat hF' hτ h i
    linarith
  have hτt : τ ≤ top v := by
    have := lt_top (g.life a v hv) hτ
    exact_mod_cast (show (τ : ℝ) ≤ top v by linarith)
  obtain ⟨I, n, hI, hkid⟩ := jump_kid g hv hτt hG
  have t1 := at_tendsto g hv hI
  have t2 : Tendsto (fun j => ((I j + 1 : ℕ) : ℝ) / P1153.T p j) atTop (𝓝 τ) := by
    have h3 := t1.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (P1153.T_atTop g.scale))
    rw [add_zero] at h3
    exact h3.congr fun j => by push_cast; rw [add_div]
  have hM := lim_before g hv hτ hG hI le_rfl t1 (.of_forall fun _ => le_rfl) i
  have hM' := lim_after g hv hτ hG hI le_rfl t2 (.of_forall fun j => Nat.lt_succ_self _) i
  -- heights strictly inside
  obtain ⟨x', hx1, hx2⟩ := exists_between hxy
  obtain ⟨y', hy1, hy2⟩ := exists_between hx2
  have hx0 : 0 ≤ x' := by linarith
  set A : ℕ → ℕ := fun j => ⌈x' * p.scale j⌉₊ with hA
  set B : ℕ → ℕ := fun j => ⌊y' * p.scale j⌋₊ with hB
  have lA : Tendsto (fun j => (A j : ℝ) / p.scale j) atTop (𝓝 x') := (tendsto_nat_ceil_mul_div_atTop hx0).comp hP
  have lB : Tendsto (fun j => (B j : ℝ) / p.scale j) atTop (𝓝 y') := (tendsto_nat_floor_mul_div_atTop (by linarith)).comp hP
  have r1 := P1629.lt_of_limits hP hM' lA (by linarith) 3
  have r2 := P1629.lt_of_limits hP lA lB hy1 0
  have r3 := P1629.lt_of_limits hP lB hM (by linarith) 1
  have hpt : ∀ᶠ j in atTop, ∃ e c z z0, (requestTrace (p.finite j ω) a)[I j]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (child a n) = some (detachedCaller (p.finite j ω).2.1 c e) ∧ requestState (p.finite j ω) a (I j) = some z ∧
      requestState (p.finite j ω) a 0 = some z0 ∧ (z.frame.sideList (sg i)).length = len p ω a j (I j) i ∧
      e.step = .bridge (sg i) (len p ω a j (I j) i - len p ω a j (I j + 1) i - 2) ∧
      e.child.boundary = P799.bridgeList z.frame (sg i) (len p ω a j (I j) i - len p ω a j (I j + 1) i - 2) ∧
      e.child.boundary.length = len p ω a j (I j) i - len p ω a j (I j + 1) i - 2 := by
    filter_upwards [hkid, r1, r2, r3, first_ev T hv] with j ⟨e, c, q1, q2, q3⟩ s1 s2 s3 ⟨_, z0, _, q4, _⟩
    obtain ⟨z, hz⟩ := state_ex q1
    have hev := (request_fair hz q1).1
    have hstep := hev.2.2.2.1
    rw [state_len hz, state_len (state_next q1)] at hstep
    obtain ⟨h1, h2⟩ := bridge_of (i := i) hstep (by change len p ω a j (I j + 1) i + 1 < len p ω a j (I j) i; omega)
    have h3 := P799.bridgeBoundaries_of _ _ z e hev _ _ h1
    have h4 : (z.frame.sideList (sg i)).length = len p ω a j (I j) i := by rw [sg_len, state_len hz]
    refine ⟨e, c, z, z0, q1, q2, q3, hz, q4, h4, h1, h3, ?_⟩
    rw [h3]
    unfold P799.bridgeList
    split <;> simp only [List.length_reverse, List.length_drop, h4] <;> change _ - (_ - (len p ω a j (I j) i - len p ω a j (I j + 1) i - 2)) = _ <;> omega
  -- the first place and the number of the places on the rim of the child
  set st : ℕ → ℕ := fun j => if i = 0 then len p ω a j (I j) i - B j else A j - (len p ω a j (I j + 1) i + 2) with hst
  obtain ⟨α', hα'⟩ : ∃ α', Tendsto (fun j => (st j : ℝ) / p.scale j) atTop (𝓝 α') := by
    by_cases hi : i = 0
    · refine ⟨Wl - y', (P1629.cast_sub hM lB (r3.mono fun j h => by omega)).congr fun j => by simp only [hst, ite_eq_left hi]⟩
    · have h1 : Tendsto (fun j => ((len p ω a j (I j + 1) i + 2 : ℕ) : ℝ) / p.scale j) atTop (𝓝 (sw v i τ)) := by
        have := hM'.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hP)
        rw [add_zero] at this
        exact this.congr fun j => by push_cast; ring
      exact ⟨x' - sw v i τ, (P1629.cast_sub lA h1 (r1.mono fun j h => by omega)).congr fun j => by simp only [hst, ite_eq_right hi]⟩
  refine ⟨n, fun j => {q | ∃ d, finiteCaller (p.finite j ω) (child a n) = some d ∧ ∃ t, st j ≤ t ∧ t < st j + (B j - A j) ∧ d.disk.boundary[t]? = some q},
    present g (hpt.mono fun j ⟨e, c, _, _, _, _, h, _⟩ => ⟨_, h⟩).frequently, ?_, ⟨st, fun j => B j - A j, α', y' - x', by linarith, hα',
      P1629.cast_sub lB lA (r2.mono fun j h => by omega), ?_⟩, ?_⟩
  · filter_upwards [hpt] with j ⟨e, c, _, _, h1, h2, h3, _, _, _, h4, _⟩
    exact ⟨I j, e, c, h2, h1, h3, ⟨fun ⟨s, R, h⟩ => absurd (h4.symm.trans h) (by simp), fun h => absurd h (by simp)⟩⟩
  · filter_upwards [hpt, r1, r2, r3] with j ⟨e, c, z, z0, _, _, h3, _, _, _, _, _, h5⟩ s1 s2 s3
    refine ⟨_, h3, ?_, ?_⟩
    · rw [P505.detachedCaller_disk, h5]
      simp only [hst]
      split_ifs <;> omega
    · ext q
      simp only [mem_ofPred_eq]
      exact ⟨fun ⟨d, h6, h7⟩ => by cases h3.symm.trans h6; exact h7, fun h => ⟨_, h3, h⟩⟩
  · filter_upwards [hpt, r1, r2, r3, above g hv hτ hI hy2 hbef, hpiece, hP.eventually_gt_atTop 0]
      with j ⟨e, c, z, z0, h1, _, h3, h4, h5, h6, _, h8, h9⟩ s1 s2 s3 s4 s5 hPj q ⟨d, d1, t, d2, d3, d4⟩
    cases h3.symm.trans d1
    rw [P505.detachedCaller_disk, h8] at d4
    set k := len p ω a j (I j) i - len p ω a j (I j + 1) i - 2 with hk
    have htk : t < k := by
      by_contra hn
      have : (P799.bridgeList z.frame (sg i) k).length ≤ t := by rw [← h8, h9]; omega
      rw [List.getElem?_eq_none this] at d4; cases d4
    rw [child_place _ _ (by omega) htk, h6] at d4
    set h := if i = 0 then len p ω a j (I j) i - 1 - t else len p ω a j (I j) i - k + t with hh
    have hAB : A j ≤ h ∧ h < B j := by
      simp only [hst] at d2 d3
      rw [hh]
      split_ifs at d2 d3 ⊢ <;> omega
    have hB' : (B j : ℝ) ≤ y' * p.scale j := Nat.floor_le (mul_nonneg (by linarith) hPj.le)
    have hhB : (h : ℝ) ≤ B j := by exact_mod_cast hAB.2.le
    have hhA : x' * p.scale j ≤ h := (Nat.le_ceil _).trans (by exact_mod_cast hAB.1)
    rw [kept h5 (I j) h1 h4 fun l hl => by
      have := (hhB.trans hB').trans_lt (s4 l hl)
      exact_mod_cast this] at d4
    refine s5 z0 h5 h ((mul_le_mul_of_nonneg_right (by linarith) hPj.le).trans hhA)
      ((hhB.trans hB').trans (mul_le_mul_of_nonneg_right (by linarith) hPj.le)) q d4

theorem fan_typ' : FanAe NodeTyp := fun _ _ _ _ _ _ h => fan_typ h

/-- **`P1629.Gap2`.** -/
theorem Gap2_of : CriticalFK.P1629.Gap2 := by
  intro hT hF Ω _ p hp
  have key : P964.Ext p ∧ (∀ᵐ ω ∂p.law, ∀ A, NodeTyp (P1160.val (p.limit ω) A)) ∧ ∀ᵐ ω ∂p.law, ∀ A, NodeLow (P1160.val (p.limit ω) A) := by
    rcases hp with h | ⟨n, h, -⟩
    · exact ⟨P964.ext_raw hT hF h, raw_has fan_typ' (fun μ _ => nodeTyp_null μ) hT hF h, raw_has fan_low (fun μ _ => nodeLow_null μ) hT hF h⟩
    · exact ⟨P964.ext_exact hT hF h, exact_has fan_typ' (fun μ _ => nodeTyp_null μ) hT hF h, exact_has fan_low (fun μ _ => nodeLow_null μ) hT hF h⟩
  obtain ⟨X, h1, h2⟩ := key
  filter_upwards [P964.base_ae X, X.conv, P964.keyed_ae hT hF X, h1, h2] with ω a1 a2 a3 a4 a5
  exact rimSupply_at ⟨a1, a2, a3⟩ a4 a5

end CriticalFK.P1798
#print axioms CriticalFK.P1798.Gap2_of
