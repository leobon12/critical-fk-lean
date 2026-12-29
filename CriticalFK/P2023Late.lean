import CriticalFK.P1771Term

/-! P2023: a caller which is stopped. The labels which lie very near the target on the right side go to children which are cut off after the stop
(`late_child`): a label which a step cuts off lies at least as deep as the side is long after this step. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2023
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694 P1771
open P965 (sideLen low)

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- **Finite maps**: a label which step I cuts off is as deep as the right side is long after this step, or longer than the right side at the start. -/
theorem fin_deep (K : Site c P x m t C i e s a v b ι θ) {k j : ℕ} (k1 : Inherits t (P873.child a k)) (k2 : Present t (P873.child a k) j) {I : ℕ → ℕ}
    (hI : Cuts x a k I) : ∀ᶠ n in (V : Filter ℕ), ∀ ca, mosaicCaller (x n) e = some ca → I n < (mosaicTrace (x n) e).length ∧
      (min (sideLen (x n) e (I n + 1) .right : ℝ) (sideLen (x n) e 0 .right) : ℝ) ≤
        Int.fract (labelAt (P1697.fin P x n) a j - labelAt (P1697.fin P x n) a (aim t a)) * ca.disk.filling.1 := by
  filter_upwards [along (P1697.kid_label K.ctx.run K.ctx.spot k1 k2 hI), along K.ctx.spot, along K.marks.aim, along (P1697.caller_ev K.ctx.run a)]
    with n ⟨d, _, u, ev, q1, q2, _, q4, _, _, q7, q8, q9, q10, _⟩ q6 q11 ⟨d₁, q12, q5, _⟩ ca hca
  obtain rfl : ca = d := Option.some.inj (hca.symm.trans q2)
  obtain rfl : ca = d₁ := Option.some.inj (q1.symm.trans q12)
  have hlen := (List.getElem?_eq_some_iff.1 q4).1
  refine ⟨hlen, ?_⟩
  have h0 := trace_len q4
  have hper : (0 : ℝ) < ca.disk.filling.1 := by exact_mod_cast q5
  obtain ⟨T, r1, r2⟩ := q11 _ hca
  have hT : (ca.disk.boundary.idxOf T : ℝ) = P965.targetAt (x n) e := by exact_mod_cast (P1697.target_place hca r1).1
  obtain ⟨z, -, -, hz, -⟩ := kid_slot q2 q4 q7 q8 q9
  have hw := P874.requestState_succ q2 q4
  obtain ⟨σ, h, s1, s2, s3, mm, s4⟩ := kid_place q2 q4 q7 q8 q9 le_rfl hz
  obtain ⟨z₀, R, hz₀⟩ := P1647.rim_of q2 h0
  obtain ⟨σ', h', s1', s2', s3', mm', s4'⟩ := kid_place q2 q4 q7 q8 q9 (Nat.zero_le _) R.state
  have : σ' = σ := by rw [s1] at s1'; injection s1' with h1 _; exact h1.symm
  subst this
  have hrim := R.per
  rw [P1645.rimLen_eq q2] at hrim
  have deep : sideLen (x n) e (I n + 1) σ' ≤ h := by
    by_contra hc
    have hc := not_le.1 hc
    have h1 : h < sideLen (x n) e (I n) σ' := by rw [P1647.sideLen_eq hz]; exact (List.getElem?_eq_some_iff.1 s2).1
    have h2 : h < low (x n) e (I n) (I n + 1) σ' := by
      obtain ⟨i, i1, i2, i3⟩ := Nat.sInf_mem (s := {k | ∃ i, I n ≤ i ∧ i ≤ I n + 1 ∧ k = sideLen (x n) e i σ'}) ⟨_, I n, le_rfl, Nat.le_succ _, rfl⟩
      unfold low
      rw [i3]
      rcases (by omega : i = I n ∨ i = I n + 1) with rfl | rfl
      · exact h1
      · exact hc
    have h3 := List.mem_of_getElem? (P1647.side_new q2 h0 (Nat.le_succ _) hz hw s2 h2)
    refine kid_gone q2 q4 q7 q8 q9 (Nat.lt_succ_self _) hw ?_
    exact (P1647.mem_boundary (P1647.valid_state q2 h0 hw)).2 (.inr (.inr ⟨σ', _, List.getElem?_idxOf h3⟩))
  change _ ≤ Int.fract (labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a j - labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a (aim t a)) * _
  rw [P1697.label_fin q12 q10, P1697.label_fin q12 r2, hT]
  cases σ' with
  | right =>
    have h4 : (h : ℝ) + 2 < ca.disk.filling.1 := by exact_mod_cast s3
    have h5 : (ca.disk.boundary.idxOf u : ℝ) = P965.targetAt (x n) e + 1 + h + mm * ca.disk.filling.1 := by
      simp only [P1647.pos] at s4; exact_mod_cast s4
    rw [h5, show ((P965.targetAt (x n) e : ℝ) + 1 + h + mm * ca.disk.filling.1) / ca.disk.filling.1 - (P965.targetAt (x n) e : ℝ) / ca.disk.filling.1 =
        ((h : ℝ) + 1) / ca.disk.filling.1 + mm by field_simp; ring, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by positivity, (div_lt_one hper).2 (by linarith)⟩,
      div_mul_cancel₀ _ hper.ne']
    have : (sideLen (x n) e (I n + 1) .right : ℝ) ≤ h := by exact_mod_cast deep
    exact (min_le_left _ _).trans (by linarith)
  | left =>
    have h4 : (h' : ℝ) + 2 < ca.disk.filling.1 := by exact_mod_cast s3'
    have h5 : (ca.disk.boundary.idxOf u : ℝ) = P965.targetAt (x n) e - 1 - h' + mm' * ca.disk.filling.1 := by
      simp only [P1647.pos] at s4'; exact_mod_cast s4'
    have h6 : h' < sideLen (x n) e 0 .left := by rw [P1647.sideLen_eq R.state]; exact (List.getElem?_eq_some_iff.1 s2').1
    rw [h5, show ((P965.targetAt (x n) e : ℝ) - 1 - h' + mm' * ca.disk.filling.1) / ca.disk.filling.1 - (P965.targetAt (x n) e : ℝ) / ca.disk.filling.1 =
        (ca.disk.filling.1 - ((h' : ℝ) + 1)) / ca.disk.filling.1 + ((mm' - 1 : ℤ) : ℝ) by push_cast; field_simp; ring, Int.fract_add_intCast,
      Int.fract_eq_self.2 ⟨div_nonneg (by linarith) hper.le, (div_lt_one hper).2 (by linarith [(Nat.cast_nonneg h' : (0 : ℝ) ≤ h')])⟩,
      div_mul_cancel₀ _ hper.ne']
    refine (min_le_right _ _).trans ?_
    have h7 : sideLen (x n) e 0 .left + sideLen (x n) e 0 .right + 2 = ca.disk.filling.1 := by omega
    have h8 : (sideLen (x n) e 0 .left : ℝ) + sideLen (x n) e 0 .right + 2 = ca.disk.filling.1 := by exact_mod_cast h7
    have h9 : (h' : ℝ) + 1 ≤ sideLen (x n) e 0 .left := by exact_mod_cast h6
    linarith

/-- **Limit**: with the time τ of the step. -/
theorem lim_deep (K : Site c P x m t C i e s a v b ι θ) {k j : ℕ} (k1 : Inherits t (P873.child a k)) (k2 : Present t (P873.child a k) j) (hj : j ≠ aim t a)
    (hk : ¬ After c P x m e s a k) : ∃ τ ≤ θ, min (path v τ 1) (path v 0 1) ≤ Int.fract (labelAt t a j - labelAt t a (aim t a)) * tot (path v) 0 := by
  have hL := K.ctx.run.fine.extra.labels
  obtain ⟨H, g, hF⟩ := K.ctx.run.base
  have hP0 : ∀ n, 0 < P n := fun n => zero_lt_one.trans (K.ctx.run.big n)
  obtain ⟨I, τ, h0, hA, hI⟩ := P1483.kid_step g hF K.ctx.node k
  have hI : Cuts x a k I := hI
  have hτ := P1697.jump_life K.ctx.run K.ctx.node h0
  have hT : ∀ n, 0 < F05.peelingTime (P n) := fun n => P163.clock_pos (K.ctx.run.big n)
  -- the time of the step
  have early : ∀ᶠ n in (V : Filter ℕ), I n < stp c P x m e s n := by
    rcases after_or K.ctx k hI with h | h
    · exact absurd h.1 hk
    · exact h.2
  have hIτ : Tendsto (fun n => (I n : ℝ) / F05.peelingTime (P n)) V (𝓝 τ) := by
    refine (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [along (hA.near g K.ctx.node (half_pos hε))] with n hn
    exact (Real.dist_eq _ _).trans_lt (lt_of_le_of_lt hn (half_lt_self hε))
  have hle : τ ≤ θ := by
    rw [← NNReal.coe_le_coe]
    refine le_of_tendsto_of_tendsto hIτ K.time ?_
    filter_upwards [early] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn.le) (hT n).le
  refine ⟨τ, hle, ?_⟩
  -- the limits
  have hper : Tendsto (fun n => (P594.diskPerimeter a (x n) : ℝ) / P n) V (𝓝 (tot (path v) 0)) := by
    have h1 := (perim_lim g K.ctx.run.fine a).mono_left V_le
    rw [K.ctx.node] at h1
    exact h1
  have hdiff := ((P1697.label_lim K.ctx.run a j).sub (P1697.label_lim K.ctx.run a (aim t a))).mono_left V_le
  have up := hL.up a k j
  change Inherits t (P873.child a k) → Present t (P873.child a k) j → _ at up
  have hnon := label_apart (a := a) hL (up k1 k2) (aim_spec hL a).1 hj
  have hfr := ((continuousAt_fract (hnon _)).tendsto.comp hdiff).mul hper
  have conv : ∀ {f : ℕ → ℕ} {ρ : ℝ≥0}, (ρ : ℝ≥0∞) < life v → (∀ᶠ n in (V : Filter ℕ), f n ≤ (mosaicTrace (x n) e).length) →
      (∀ ε > 0, ∀ᶠ n in atTop, |(P1644.len (seqData P x t H) () a n (f n) 1 : ℝ) / P n - path v ρ 1| ≤ ε) →
      Tendsto (fun n => (sideLen (x n) e (f n) .right : ℝ) / P n) V (𝓝 (path v ρ 1)) := by
    intro f ρ _ h1 h2
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h1, along (h2 (ε / 2) (half_pos hε)), along K.ctx.spot, K.stops] with n q1 q2 q3 ⟨ca, z, q4⟩
    have e1 : sideLen (x n) e (f n) .right = P1644.len (seqData P x t H) () a n (f n) 1 := P1644.sideLen_eq (p := seqData P x t H) (ω := ()) q4.1 q3 q1 .right
    rw [e1]
    exact (Real.dist_eq _ _).trans_lt (lt_of_le_of_lt q2 (half_lt_self hε))
  have hd := fin_deep K k1 k2 hI
  have l1 := conv (f := fun n => I n + 1) hτ (by
    filter_upwards [hd, K.stops] with n q1 ⟨ca, z, q4⟩ using (q1 ca q4.1).1) fun ε hε => by
      obtain ⟨δ, hδ, h1⟩ := P1644.split_raw g K.ctx.node hτ (I := I) (fun _ => hA) hε
      have h2 : Tendsto (fun n => (1 : ℝ) / F05.peelingTime (P n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (T_atTop (p := seqData P x t H) g.scale)
      filter_upwards [h1, hA.near g K.ctx.node (half_pos hδ), h2.eventually_lt_const (half_pos hδ)] with n ⟨y, y1, y2⟩ h3 h4
      have h5 : ((I n + 1 : ℕ) : ℝ) / F05.peelingTime (P n) = I n / F05.peelingTime (P n) + 1 / F05.peelingTime (P n) := by push_cast; ring
      have h6 : (0 : ℝ) < 1 / F05.peelingTime (P n) := by have := hT n; positivity
      have h3 : |(I n : ℝ) / F05.peelingTime (P n) - τ| ≤ δ / 2 := h3
      refine (y2 (I n + 1) ?_ 1).2 ?_
      · change |((I n + 1 : ℕ) : ℝ) / F05.peelingTime (P n) - τ| ≤ δ
        rw [h5, abs_le]; rw [abs_le] at h3; constructor <;> linarith [h3.1, h3.2]
      · rw [y1 h0]; push_cast; exact le_rfl
  have hl0 : ((0 : ℝ≥0) : ℝ≥0∞) < life v := by simpa using P1697.life_pos K.ctx.run K.ctx.node
  have l2 := conv (f := fun _ => 0) hl0 (.of_forall fun _ => Nat.zero_le _) fun ε hε => by
      obtain ⟨δ, hδ, h1⟩ := P1644.split_raw g K.ctx.node hl0 (I := fun _ => 0) (fun h => absurd (P1697.G_zero v) h) hε
      filter_upwards [h1] with n ⟨y, _, h2⟩
      have h3 := h2 0 (by simpa using hδ.le) 1
      rw [P143.leftLim_zero] at h3
      rcases lt_or_ge (((0 : ℕ) : ℝ) / T (seqData P x t H) n) y with h4 | h4
      · exact h3.1 h4
      · exact h3.2 h4
  refine le_of_tendsto_of_tendsto (l1.min l2) hfr ?_
  filter_upwards [hd, along K.ctx.spot, K.stops] with n q1 q3 ⟨ca, z, q4⟩
  have q5 := (q1 ca q4.1).2
  have e1 : (P594.diskPerimeter a (x n) : ℝ) = ca.disk.filling.1 := by simp [P594.diskPerimeter, q3.symm.trans q4.1]
  simp only [Function.comp, e1]
  rw [← mul_div_assoc, le_div_iff₀ (hP0 n), min_mul_of_nonneg _ _ (hP0 n).le, div_mul_cancel₀ _ (hP0 n).ne', div_mul_cancel₀ _ (hP0 n).ne']
  exact q5

/-- The right side stays away from 0 up to the stop. -/
theorem side_low (hal : ∀ s : ℝ≥0, s ≤ θ → 0 < path v s 1 ∧ (0 < s → 0 < Function.leftLim (fun r => path v r 1) s)) : ∃ ε > 0, ∀ s ≤ θ, ε ≤ path v s 1 := by
  have key : ∀ A : Set ℝ≥0, IsCompact A → A ⊆ Iic θ → ∃ ε > 0, ∀ s ∈ A, ε ≤ path v s 1 := by
    intro A hA hAθ
    refine hA.induction_on (p := fun B => ∃ ε > 0, ∀ s ∈ B, ε ≤ path v s 1) ⟨1, one_pos, by simp⟩ (fun B B' h ⟨ε, h1, h2⟩ => ⟨ε, h1, fun s hs => h2 s (h hs)⟩)
      (fun B B' ⟨ε, h1, h2⟩ ⟨ε', h1', h2'⟩ => ⟨min ε ε', lt_min h1 h1', fun s hs => hs.elim (fun h => (min_le_left _ _).trans (h2 s h))
        fun h => (min_le_right _ _).trans (h2' s h)⟩) fun s hs => ?_
    obtain ⟨p1, p2⟩ := hal s (hAθ hs)
    have c1 : ContinuousWithinAt (fun r => path v r 1) (Ici s) s := by
      have h1 : Tendsto (fun q => path v q 1) (𝓝[>] s) (𝓝 (path v s 1)) :=
        ((show Continuous fun u : E2 => u 1 by fun_prop).tendsto _).comp ((path v).cadlag.isRightContinuous s)
      exact continuousWithinAt_Ioi_iff_Ici.1 h1
    have r1 : ∀ᶠ r in 𝓝[≥] s, path v s 1 / 2 ≤ path v r 1 := (c1.eventually (lt_mem_nhds (half_lt_self p1))).mono fun r h => h.le
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (s := {r | path v 0 1 / 2 ≤ path v r 1}) ?_, _, half_pos p1, fun r hr => hr⟩
      have : Ici (0 : ℝ≥0) = univ := by ext; simp
      rwa [this, nhdsWithin_univ] at r1
    · have p2 := p2 (pos_iff_ne_zero.2 hs0)
      have hleft : Tendsto (fun r => path v r 1) (𝓝[<] s) (𝓝 (Function.leftLim (fun r => path v r 1) s)) := by
        have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs0⟩
        have h1 : Tendsto (fun r => path v r 1) (𝓝[<] s) (𝓝 (Function.leftLim (fun r => path v r) s 1)) :=
          ((show Continuous fun u : E2 => u 1 by fun_prop).tendsto _).comp (P1694.left_tendsto (path v) s)
        rwa [leftLim_eq_of_tendsto h1]
      have l1 : ∀ᶠ r in 𝓝[<] s, Function.leftLim (fun r => path v r 1) s / 2 ≤ path v r 1 :=
        (hleft.eventually (lt_mem_nhds (half_lt_self p2))).mono fun r h => h.le
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (s := {r | min (path v s 1 / 2) (Function.leftLim (fun r => path v r 1) s / 2) ≤ path v r 1}) ?_, _,
        lt_min (half_pos p1) (half_pos p2), fun r hr => hr⟩
      rw [← nhdsLT_sup_nhdsGE s]
      exact ⟨l1.mono fun r h => (min_le_right _ _).trans h, r1.mono fun r h => (min_le_left _ _).trans h⟩
  obtain ⟨ε, h1, h2⟩ := key (Icc 0 θ) isCompact_Icc fun s hs => hs.2
  exact ⟨ε, h1, fun s hs => h2 s ⟨zero_le, hs⟩⟩

/-- **A child which is cut off after the stop and keeps labels.** -/
theorem late_child (K : Site c P x m t C i e s a v b ι θ) (H : Known t)
    (hc : ∀ n : ℕ, ∃ j, j ≠ aim t a ∧ Present t a j ∧ Int.fract (labelAt t a j - labelAt t a (aim t a)) < 1 / ((n : ℝ) + 1)) :
    ∃ k, After c P x m e s a k ∧ Inherits t (P873.child a k) ∧ ∃ j, Present t (P873.child a k) j := by
  have hL := K.ctx.run.fine.extra.labels
  have hθ : (θ : ℝ≥0∞) < life v := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_iff_lt_toReal θ.2 K.ctx.good.life_top).2 K.early
  obtain ⟨ε, h1, h2⟩ := side_low (v := v) (θ := θ) fun s hs => H.proper.alive a v K.ctx.node s ((ENNReal.coe_le_coe.2 hs).trans_lt hθ) 1
  have hal := fun q => (H.proper.alive a v K.ctx.node 0 (by rw [ENNReal.coe_zero]; exact (P1771.node_good K.ctx.run K.ctx.node).life_pos) q).1
  have hT : 0 < tot (path v) 0 := add_pos (hal 0) (hal 1)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos h1 hT)
  obtain ⟨j, j1, j2, j3⟩ := hc n
  obtain ⟨k, ⟨k1, k2⟩, -⟩ := (aim_spec hL a).2.2.2 j j1 j2
  refine ⟨k, ?_, k1, j, k2⟩
  by_contra hk
  obtain ⟨τ, h3, h4⟩ := lim_deep K k1 k2 j1 hk
  have h5 : ε ≤ Int.fract (labelAt t a j - labelAt t a (aim t a)) * tot (path v) 0 := (le_min (h2 τ h3) (h2 0 zero_le)).trans h4
  have h6 := mul_lt_mul_of_pos_right (j3.trans hn) hT
  rw [div_mul_cancel₀ _ hT.ne'] at h6
  linarith

end
end CriticalFK.P2023
