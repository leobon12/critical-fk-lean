import CriticalFK.P288Close

/-! P288, 12: the pocket of `q` closes when the gap closes, and the points relatively near to `q` are in the same pocket. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace CriticalFK.P288.Geo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5ZE
open IGBlueprint.Lib.N4_5ZH (lc)
open QuantumZipper (fwdHull fwdMap IsForwardSol)

variable {l r : ℝ} {a : Stage} {p p' : Pocket}

/-- The pocket of a point. -/
def InP (a : Stage) (p : Pocket) (z w : ℂ) : Prop := p.ofChord a.path ∧ w ∈ QuantumZipper.H ∧ z = localCoord p.chart w

theorem InP.im {z w : ℂ} (h : InP a p z w) : 0 < z.im := by
  rw [h.2.2]; exact (N4_5J.pocket_facts h.1).2.1 h.2.1

theorem lc_lt (a : Stage) (p : Pocket) : ∀ᶠ s : ℝ≥0 in lc a p, (s : ℝ≥0∞) < closeTime a p := Filter.preimage_mem_comap self_mem_nhdsWithin

theorem lc_ge {t : ℝ≥0} (ht : (t : ℝ≥0∞) < closeTime a p) : ∀ᶠ s : ℝ≥0 in lc a p, t ≤ s := by
  have h1 : ∀ᶠ x : ℝ≥0∞ in 𝓝[<] closeTime a p, (t : ℝ≥0∞) < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
  filter_upwards [Filter.preimage_mem_comap (m := fun s : ℝ≥0 => (s : ℝ≥0∞)) h1] with s hs
  exact le_of_lt (ENNReal.coe_lt_coe.1 hs)

theorem InP.alive (h : Reg l r a) {z w : ℂ} (hz : InP a p z w) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < closeTime a p) : Al a t z := by
  obtain ⟨_, _, -, -, -, h4⟩ := lim0 h hz.1
  have := lc_neBot' h hz.1
  obtain ⟨s, h5, h6⟩ := ((h4 w hz.2.1).1.and (lc_ge ht)).exists
  rw [← hz.2.2] at h5
  have h7 : Al a s z := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull s.2 hz.im h5
  exact h7.mono h6

/-- If the relative distance to the force point tends to `0` along times tending to a finite time, the point is swallowed at this time. -/
theorem not_alive (h : Reg l r a) {L : Filter ℝ≥0} [L.NeBot] {T : ℝ≥0} (hL : ∀ᶠ s in L, s ≤ T) (σ : Side) {z : ℂ} (hz : 0 < z.im)
    (h0 : Tendsto (fun s => ‖pos a σ s z‖) L (𝓝 0)) : ¬ Al a T z := fun ha => by
  have h1 := ha.im_pos h hz
  obtain ⟨s, h2, h3⟩ := ((h0.eventually (gt_mem_nhds h1)).and hL).exists
  have h4 := ha.im_anti h hz h3
  have h5 := im_le_pos (a := a) σ s z
  linarith

theorem gap_bdd (h : Reg l r a) (σ : Side) (T : ℝ≥0) : ∃ D, 0 < D ∧ ∀ s ≤ T, gap a σ s ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn (h.cgap σ).continuousOn
  exact ⟨max D 1, by positivity, fun s hs => (le_abs_self _).trans ((hD s ⟨zero_le, hs⟩).trans (le_max_left _ _))⟩

theorem pos_lim (h : Reg l r a) {z w : ℂ} (hz : InP a p z w) {T : ℝ≥0} (hT : closeTime a p ≤ T) : Tendsto (fun s => ‖pos a p.side s z‖) (lc a p) (𝓝 0) := by
  obtain ⟨h1, h2, -, -⟩ := lim h hz.1 hz.2.1
  obtain ⟨D, hD, hD'⟩ := gap_bdd h p.side T
  rw [← hz.2.2] at h2
  have h3 := h2.mul_const D
  rw [zero_mul] at h3
  refine squeeze_zero' (.of_forall fun s => norm_nonneg _) ?_ h3
  filter_upwards [h1, lc_lt a p] with s hs hs'
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  exact mul_le_mul_of_nonneg_left (hD' s (ENNReal.coe_le_coe.1 (hs'.le.trans hT))) (norm_nonneg _)

theorem InP.lt (h : Reg l r a) {z w : ℂ} (hz : InP a p z w) {t : ℝ≥0} (ht : Al a t z) : (t : ℝ≥0∞) < closeTime a p := by
  by_contra hn
  have hT := not_lt.1 hn
  have := lc_neBot' h hz.1
  refine not_alive h (L := lc a p) (T := t) ?_ p.side hz.im (pos_lim h hz hT) ht
  filter_upwards [lc_lt a p] with s hs
  exact ENNReal.coe_le_coe.1 (hs.le.trans hT)

/-- The data at a good time `t`. -/
structure Start (a : Stage) (σ : Side) (t : ℝ≥0) (q : ℂ) (θ K : ℝ) : Prop where
  hK : 0 < K
  slow : Slow a σ K t
  gp : 0 < gap a σ t
  al : Al a t q
  near : ‖pos a σ t q‖ ≤ θ * gap a σ t

variable {σ : Side} {t : ℝ≥0} {q z w w' : ℂ} {θ K M : ℝ}

theorem Start.θ0 (S : Start a σ t q θ K) : 0 ≤ θ := by
  by_contra hn
  have := mul_neg_of_neg_of_pos (not_le.1 hn) S.gp
  linarith [norm_nonneg (pos a σ t q), S.near]

/-- The gap is positive until the pocket closes. -/
theorem Start.gap_pos (h : Eqs l r a) (S : Start a σ t q θ K) (hq : InP a p q w) (hs : 576 * θ * K ≤ 1) {s : ℝ≥0} (hts : t ≤ s)
    (hsc : (s : ℝ≥0∞) < closeTime a p) : ∀ u, t ≤ u → u ≤ s → 0 < gap a σ u := by
  by_contra hn
  push Not at hn
  obtain ⟨u, hu, hus, hgu⟩ := hn
  let Z : Set ℝ≥0 := {x | t ≤ x ∧ gap a σ x ≤ 0}
  have hZc : IsClosed Z := isClosed_Ici.inter (isClosed_le (h.toReg.cgap σ) continuous_const)
  have hζ : sInf Z ∈ Z := hZc.csInf_mem ⟨u, hu, hgu⟩ (OrderBot.bddBelow _)
  set ζ := sInf Z with hζd
  have hζu : ζ ≤ u := csInf_le (OrderBot.bddBelow _) ⟨hu, hgu⟩
  have hbef : ∀ x, t ≤ x → x < ζ → 0 < gap a σ x := fun x hx hxζ => by
    by_contra hn
    exact absurd (csInf_le (OrderBot.bddBelow _) (show x ∈ Z from ⟨hx, not_lt.1 hn⟩)) (not_le.2 hxζ)
  have htζ : t < ζ := lt_of_le_of_ne hζ.1 fun e => by
    have h1 := hζ.2; rw [← e] at h1; exact absurd S.gp (not_lt.2 h1)
  have hz0 : gap a σ ζ = 0 := le_antisymm hζ.2 (h.sgn σ ζ)
  have hal : Al a ζ q := hq.alive h.toReg (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hζu.trans hus)) hsc)
  have : (𝓝[<] ζ).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, htζ⟩
  have h0 : Tendsto (fun s => θ * K * gap a σ s) (𝓝[<] ζ) (𝓝 0) := by
    have := (((h.toReg.cgap σ).tendsto ζ).const_mul (θ * K)).mono_left (nhdsWithin_le_nhds (s := Iio ζ))
    rwa [hz0, mul_zero] at this
  refine not_alive h.toReg (L := 𝓝[<] ζ) (T := ζ) ?_ σ hq.im (squeeze_zero' (.of_forall fun s => norm_nonneg _) ?_ h0) hal
  · filter_upwards [self_mem_nhdsWithin] with x hx; exact le_of_lt hx
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htζ)] with x hx hx'
    exact (tail h σ (le_of_lt hx') (fun v hv hvx => hbef v hv (hvx.trans_lt hx)) hq.im hq.im S.hK le_rfl (by linarith [hs]) S.slow S.al S.al S.near
      (by rw [one_mul])).2.2.1

/-- The side is the right one. -/
theorem side_eq (h : Eqs l r a) (hz : InP a p z w) (hev : ∀ᶠ s in lc a p, 0 < gap a σ s ∧ ‖pos a σ s z‖ ≤ gap a σ s / 4) : p.side = σ := by
  by_contra hne
  obtain ⟨h1, h2, -, -⟩ := lim h.toReg hz.1 hz.2.1
  rw [← hz.2.2] at h2
  have := lc_neBot' h.toReg hz.1
  obtain ⟨s, h3, h4, h5, h6⟩ := (h1.and ((h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and hev)).exists
  rw [div_lt_iff₀ h3] at h4
  have hσ : p.side.sign = -σ.sign := by cases hp : p.side <;> cases hσ : σ <;> simp_all [Side.sign]
  have e : pos a p.side s z + pos a σ s z = -((gap a p.side s + gap a σ s : ℝ) : ℂ) := by
    simp only [pos, hσ]; push_cast; ring
  have h7 := norm_add_le (pos a p.side s z) (pos a σ s z)
  rw [e, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h7
  linarith

theorem exit_eq (h : Reg l r a) (hp : p.ofChord a.path) (hp' : p'.ofChord a.path) (hT : closeTime a p = closeTime a p') : p.exit = p'.exit := by
  by_cases h1 : p.exit = pole
  · have h2 : closeTime a p = ⊤ := by unfold closeTime; rw [ite_eq_left h1]
    by_cases h3 : p'.exit = pole
    · rw [h1, h3]
    · exact absurd (hT.symm.trans h2) (closeTime_spec hp' h.gen h3).2
  · obtain ⟨h2, h3⟩ := closeTime_spec hp h.gen h1
    by_cases h4 : p'.exit = pole
    · have h5 : closeTime a p' = ⊤ := by unfold closeTime; rw [ite_eq_left h4]
      exact absurd (hT.trans h5) h3
    · rw [← h2, ← (closeTime_spec hp' h.gen h4).1, hT]

theorem Reg.gd (h : Reg l r a) : N5_3Fin.Good a.path := by
  have := N4_5I.path_good h.gen h.simple h.top
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem dom_eq' (h : Reg l r a) (hp : p.ofChord a.path) (hp' : p'.ofChord a.path) (hT : closeTime a p = closeTime a p') (hs : p.side = p'.side) :
    p.dom = p'.dom := by
  by_contra hne
  have h1 := exit_eq h hp hp' hT
  have hl : p.last = p'.last := by
    unfold Pocket.exit at h1
    rw [hp.2.2.2.2.1.1.2.2, hp'.2.2.2.2.1.1.2.2] at h1
    exact h.gd.1 (N5_3Fin.time_mem hp).2 (N5_3Fin.time_mem hp').2 h1
  rcases MoT.S12G.apart_pockets h.gd hp hp' hs hne with h2 | h2
  · linarith [hp'.2.1]
  · linarith [hp.2.1]

/-- **From a good time on.** -/
theorem Start.close (h : Eqs l r a) (S : Start a σ t q θ K) (hq : InP a p q w) (hz : InP a p' z w') (hM : 1 ≤ M) (hs : 576 * M ^ 2 * θ * K ≤ 1)
    (az : Al a t z) (h1 : ‖pos a σ t z‖ ≤ M * ‖pos a σ t q‖) :
    p.side = σ ∧ ∃ w₁ ∈ QuantumZipper.H, z = localCoord p.chart w₁ ∧ ‖pos a σ t z / ‖pos a σ t q‖ - σ.sign * w₁ / ‖w‖‖ ≤ 288 * M ^ 2 * θ * K := by
  have hθK : 0 ≤ θ * K := mul_nonneg S.θ0 S.hK.le
  have hM1 : 1 ≤ M ^ 2 := by nlinarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have n1 : 576 * θ * K ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM1 hθK]
  have n2 : 576 * M * (θ * K) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM2 hθK]
  have htc := hq.lt h.toReg S.al
  have key : ∀ s : ℝ≥0, t ≤ s → (s : ℝ≥0∞) < closeTime a p → 0 < gap a σ s ∧ Al a s z ∧ ‖pos a σ s q‖ ≤ θ * K * gap a σ s ∧ ‖pos a σ s z‖ ≤ 2 * M * ‖pos a σ s q‖ ∧
      ‖pos a σ t z / ‖pos a σ t q‖ - pos a σ s z / ‖pos a σ s q‖‖ ≤ 288 * M ^ 2 * θ * K := fun s hts hsc => by
    have hg := S.gap_pos h hq n1 hts hsc
    exact ⟨hg s hts le_rfl, (tail h σ hts hg hq.im hz.im S.hK hM hs S.slow S.al az S.near h1).2⟩
  have hev : ∀ᶠ s in lc a p, t ≤ s ∧ (s : ℝ≥0∞) < closeTime a p := (lc_ge htc).and (lc_lt a p)
  have hside : p.side = σ := side_eq h hq (hev.mono fun s hs' => by
    obtain ⟨k1, -, k3, -⟩ := key s hs'.1 hs'.2
    refine ⟨k1, k3.trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right n1 k1.le])
  have hne := lc_neBot' h.toReg hq.1
  -- the closing times agree
  have hT : closeTime a p = closeTime a p' := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = _ := ⟨_, ENNReal.coe_toNNReal (ne_top_of_lt hlt)⟩
      have h2 := hz.lt h.toReg az
      rw [← hT] at hlt h2
      have h3 := hz.lt h.toReg (key T (ENNReal.coe_le_coe.1 h2.le) hlt).2.1
      rw [← hT] at h3
      exact lt_irrefl _ h3
    · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = _ := ⟨_, ENNReal.coe_toNNReal (ne_top_of_lt hlt)⟩
      have h2 := hz.alive h.toReg (t := T) (by rw [hT]; exact hlt)
      have h3 := pos_lim h.toReg hq (T := T) (by rw [hT])
      rw [hside] at h3
      have h4 := h3.const_mul (2 * M)
      rw [mul_zero] at h4
      refine not_alive h.toReg (L := lc a p) (T := T) (hev.mono fun s hs' => ENNReal.coe_le_coe.1 (hT ▸ hs'.2.le)) σ hz.im
        (squeeze_zero' (.of_forall fun s => norm_nonneg _) (hev.mono fun s hs' => (key s hs'.1 hs'.2).2.2.2.1) h4) h2
  have hlc : lc a p' = lc a p := by unfold lc; rw [hT]
  have hside' : p'.side = σ := side_eq h hz (by
    rw [hlc]
    refine hev.mono fun s hs' => ?_
    obtain ⟨k1, -, k3, k4, -⟩ := key s hs'.1 hs'.2
    refine ⟨k1, k4.trans ?_⟩
    have k5 := mul_le_mul_of_nonneg_left k3 (by linarith : 0 ≤ 2 * M)
    nlinarith [mul_le_mul_of_nonneg_right n2 k1.le])
  have hdom := dom_eq' h.toReg hq.1 hz.1 hT (hside.trans hside'.symm)
  have hzp : z ∈ localCoord p.chart '' QuantumZipper.H := by
    rw [(N4_5J.pocket_facts hq.1).2.2.2.1, hdom, ← (N4_5J.pocket_facts hz.1).2.2.2.1, hz.2.2]
    exact mem_image_of_mem _ hz.2.1
  obtain ⟨w₁, hw₁, hw₁'⟩ := hzp
  refine ⟨hside, w₁, hw₁, hw₁'.symm, ?_⟩
  have h5 := (lim h.toReg hq.1 hq.2.1).2.2.2 w₁ hw₁
  rw [← hq.2.2, hw₁', hside] at h5
  refine le_of_tendsto (tendsto_const_nhds.sub h5).norm (hev.mono fun s hs' => (key s hs'.1 hs'.2).2.2.2.2)

/-- Every point off the trace is in a pocket. -/
theorem exists_inP (h : Reg l r a) {z : ℂ} (hz : 0 < z.im) (hn : pt z ∉ a.path.trace) : ∃ p w, InP a p z w := by
  have hg := N4_5I.path_good h.gen h.simple h.top
  have hzm : z ∈ IGBlueprint.H \ a.path.finiteTrace := ⟨hz, hn⟩
  obtain ⟨p, hp, hU⟩ := N4_5H.all_pocket hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2 (A := connectedComponentIn (IGBlueprint.H \ a.path.finiteTrace) z) ⟨z, hzm, rfl⟩
  have h1 : z ∈ points p.dom := hU ▸ mem_connectedComponentIn hzm
  rw [← (N4_5J.pocket_facts hp).2.2.2.1] at h1
  obtain ⟨w, hw, e⟩ := h1
  exact ⟨p, w, hp, hw, e.symm⟩

end CriticalFK.P288.Geo
