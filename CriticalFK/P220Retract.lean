import CriticalFK.P220Index

/-! Pushing a closed plane path out of a null family of closed disks, without passing over a
point outside them. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric
namespace CriticalFK.P220

/-- Winding numbers do not change in a homotopy of closed paths off the point. -/
theorem Turns.homotopy {F : ℝ → ℝ → ℂ} {z : ℂ} {n : ℤ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F s t ≠ z)
    (h01 : ∀ s ∈ Icc (0 : ℝ) 1, F s 0 = F s 1) (h : Turns (F 0) z n) : Turns (F 1) z n := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hcs : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (F s) (Icc 0 1) := fun s hs =>
    hF.comp (f := fun t => (s, t)) (by fun_prop) fun t ht => ⟨hs, ht⟩
  have hu := hK.uniformContinuousOn_of_continuous hF
  obtain ⟨m, hm, hmin⟩ : ∃ m > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖F s t - z‖ := by
    obtain ⟨p, hp, hpm⟩ := hK.exists_isMinOn ⟨(0, 0), by simp⟩
      ((hF.sub (continuousOn_const (c := z))).norm)
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hz _ hp.1 _ hp.2)), fun s hs t ht => hpm (Set.mk_mem_prod hs ht)⟩
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1 hu m hm
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| < δ → Turns (F s) z n →
      Turns (F s') z n := by
    intro s hs s' hs' hd hT
    refine hT.close (hcs s hs) (hcs s' hs') (h01 s hs) (h01 s' hs') fun t ht => ?_
    refine lt_of_lt_of_le ?_ (hmin s hs t ht)
    have := hδF (s, t) ⟨hs, ht⟩ (s', t) ⟨hs', ht⟩ (by simpa [Prod.dist_eq, Real.dist_eq, hδ] using hd)
    rw [dist_comm, dist_eq_norm] at this
    simpa using this
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hall : ∀ k : ℕ, k ≤ N → Turns (F ((k : ℝ) / N)) z n := by
    intro k
    induction k with
    | zero => intro _; simpa using h
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      refine hstep _ ⟨by positivity, (div_le_one hN0).2 (by linarith)⟩ _
        ⟨by positivity, (div_le_one hN0).2 (by push_cast; exact hk')⟩ ?_ (ih (by omega))
      rw [← sub_div, abs_div, abs_of_pos hN0]
      push_cast
      rw [show (k : ℝ) - (k + 1) = -1 by ring, abs_neg, abs_one, div_lt_iff₀ hN0]
      rw [div_lt_iff₀ hδ] at hN; linarith
  simpa [div_self hN0.ne'] using hall N le_rfl

/-- A counterclockwise circle, from the angle `α`. -/
def circ (c : ℂ) (r α : ℝ) (t : ℝ) : ℂ := c + r * Complex.exp ((α + 2 * Real.pi * t : ℝ) * Complex.I)

theorem circ_continuous (c : ℂ) (r α : ℝ) : Continuous (circ c r α) := by unfold circ; fun_prop

theorem circ_dist {r : ℝ} (hr : 0 ≤ r) (c : ℂ) (α t : ℝ) : ‖circ c r α t - c‖ = r := by
  simp only [circ, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem circ_closed (c : ℂ) (r α : ℝ) : circ c r α 0 = circ c r α 1 := by
  simp only [circ, mul_zero, add_zero, mul_one]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem circ_turns {r : ℝ} (hr : 0 < r) (c : ℂ) (α : ℝ) : Turns (circ c r α) c 1 := by
  refine ⟨fun t => (Real.log r : ℂ) + ((α + 2 * Real.pi * t : ℝ) : ℂ) * Complex.I,
    ⟨by fun_prop, fun t _ => ?_⟩, by push_cast; ring⟩
  simp only [circ, add_sub_cancel_left, Complex.exp_add]
  rw [← Complex.ofReal_exp, Real.exp_log hr]

/-- A path which turns zero times about a point can be contracted off it; so this is kept by a
homeomorphism of the plane. -/
theorem Turns.image {g : ℝ → ℂ} {z : ℂ} (h : Turns g z 0) (Φ : ℂ ≃ₜ ℂ) : Turns (Φ ∘ g) (Φ z) 0 := by
  obtain ⟨L, hL, he⟩ := h
  have he' : L 1 = L 0 := by simpa [sub_eq_zero] using he
  let F : ℝ → ℝ → ℂ := fun s t => Φ (z + Complex.exp ((s : ℂ) * L t))
  have hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    refine Φ.continuous.comp_continuousOn (continuousOn_const.add
      (Complex.continuous_exp.comp_continuousOn (ContinuousOn.mul (by fun_prop) ?_)))
    exact hL.1.comp continuousOn_snd fun p hp => hp.2
  have h0 : Turns (F 0) (Φ z) 0 := by
    have hne : F 0 0 ≠ Φ z := by simp [F]
    refine ⟨fun _ => Complex.log (F 0 0 - Φ z), ⟨continuousOn_const, fun t _ => ?_⟩, by simp⟩
    rw [Complex.exp_log (sub_ne_zero.2 hne)]; simp [F]
  have h1 := h0.homotopy hF (fun s _ t _ hh => by
      have := Φ.injective hh
      simp at this) (fun s _ => by simp [F, he'])
  obtain ⟨M, hM, hMe⟩ := h1
  refine ⟨M, ⟨hM.1, fun t ht => ?_⟩, hMe⟩
  rw [hM.2 t ht]
  simp only [F, Function.comp, Complex.ofReal_one, one_mul]
  rw [hL.2 t ht]; simp

/-- The image of a circle under a homeomorphism of the plane turns about the image of the centre. -/
theorem image_circ_turns (Φ : ℂ ≃ₜ ℂ) {r : ℝ} (hr : 0 < r) (c : ℂ) (α : ℝ) :
    ∃ n : ℤ, n ≠ 0 ∧ Turns (Φ ∘ circ c r α) (Φ c) n := by
  have hc := circ_continuous c r α
  have h01 := circ_closed c r α
  have hne : ∀ t, circ c r α t ≠ c := fun t h => by
    have := circ_dist hr.le c α t
    rw [h, sub_self, norm_zero] at this
    exact hr.ne this
  obtain ⟨n, hn⟩ := exists_turns (g := Φ ∘ circ c r α) (z := Φ c)
    (Φ.continuous.comp hc).continuousOn (congrArg Φ h01) fun t _ h => hne t (Φ.injective h)
  refine ⟨n, ?_, hn⟩
  rintro rfl
  have := hn.image Φ.symm
  simp only [← Function.comp_assoc, Homeomorph.symm_comp_self, Function.id_comp,
    Homeomorph.symm_apply_apply] at this
  exact one_ne_zero ((circ_turns hr c α).unique this)

/-! ### Holes -/
section Holes
variable {ι : Type*} (G : ι → ℂ ≃ₜ ℂ)

/-- The motion of a closed disk, less its centre, to its rim. -/
def slide (Φ : ℂ ≃ₜ ℂ) (s : ℝ) (w : ℂ) : ℂ :=
  Φ (((1 - s + s / ‖Φ.symm w‖ : ℝ) : ℂ) * Φ.symm w)

theorem slide_norm (Φ : ℂ ≃ₜ ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : w ≠ Φ 0) :
    ‖Φ.symm (slide Φ s w)‖ = (1 - s) * ‖Φ.symm w‖ + s := by
  have h0 : Φ.symm w ≠ 0 := fun h => hw (by rw [← h, Φ.apply_symm_apply])
  have hp := norm_pos_iff.2 h0
  rw [slide, Φ.symm_apply_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (add_nonneg (by linarith [hs.2]) (div_nonneg hs.1 hp.le)), add_mul, div_mul_cancel₀ _ hp.ne']

theorem slide_rim (Φ : ℂ ≃ₜ ℂ) (s : ℝ) {w : ℂ} (hw : ‖Φ.symm w‖ = 1) : slide Φ s w = w := by
  simp [slide, hw]

theorem slide_zero (Φ : ℂ ≃ₜ ℂ) (w : ℂ) : slide Φ 0 w = w := by simp [slide]

theorem slide_continuousAt (Φ : ℂ ≃ₜ ℂ) {s : ℝ} {w : ℂ} (hw : w ≠ Φ 0) :
    ContinuousAt (fun p : ℝ × ℂ => slide Φ p.1 p.2) (s, w) := by
  have h0 : Φ.symm w ≠ 0 := fun h => hw (by rw [← h, Φ.apply_symm_apply])
  have h2 : ContinuousAt (fun p : ℝ × ℂ => Φ.symm p.2) (s, w) :=
    (Φ.symm.continuous.comp continuous_snd).continuousAt
  refine Φ.continuous.continuousAt.comp (ContinuousAt.mul
    (Complex.continuous_ofReal.continuousAt.comp ?_) h2)
  exact (continuousAt_const.sub continuousAt_fst).add
    (continuousAt_fst.div h2.norm (norm_ne_zero_iff.2 h0))

open Classical in
/-- Push out of all the disks at once. -/
def sweepOut (s : ℝ) (w : ℂ) : ℂ :=
  if h : ∃ k, ‖(G k).symm w‖ < 1 then slide (G h.choose) s w else w

variable {G}
theorem sweepOut_in (hd : ∀ i j w, ‖(G i).symm w‖ < 1 → ‖(G j).symm w‖ < 1 → i = j)
    {k : ι} {w : ℂ} (hw : ‖(G k).symm w‖ < 1) (s : ℝ) : sweepOut G s w = slide (G k) s w := by
  have h : ∃ k, ‖(G k).symm w‖ < 1 := ⟨k, hw⟩
  rw [sweepOut, dite_eq_left h, hd _ _ _ h.choose_spec hw]

theorem sweepOut_off {w : ℂ} (hw : ∀ k, 1 ≤ ‖(G k).symm w‖) (s : ℝ) : sweepOut G s w = w := by
  rw [sweepOut, dite_eq_right]
  rintro ⟨k, hk⟩
  exact absurd hk (not_lt.2 (hw k))

theorem mem_disk {Φ : ℂ ≃ₜ ℂ} {w : ℂ} (h : ‖Φ.symm w‖ ≤ 1) : w ∈ Φ '' closedBall 0 1 :=
  ⟨Φ.symm w, by simpa using h, Φ.apply_symm_apply w⟩

theorem slide_mem {Φ : ℂ ≃ₜ ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (h0 : w ≠ Φ 0)
    (h : ‖Φ.symm w‖ ≤ 1) : slide Φ s w ∈ Φ '' closedBall 0 1 := by
  refine mem_disk ?_
  rw [slide_norm Φ hs h0]
  nlinarith [hs.1, hs.2]

theorem slide_close {Φ : ℂ ≃ₜ ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (h0 : w ≠ Φ 0)
    (h : ‖Φ.symm w‖ ≤ 1) : dist (slide Φ s w) w ≤ diam (Φ '' closedBall 0 1) :=
  dist_le_diam_of_mem ((isCompact_closedBall _ _).image Φ.continuous).isBounded
    (slide_mem hs h0 h) (mem_disk h)

theorem sweepOut_continuous (hd : ∀ i j w, ‖(G i).symm w‖ < 1 → ‖(G j).symm w‖ < 1 → i = j)
    (hnull : ∀ ε > 0, {k | ε ≤ diam (G k '' closedBall 0 1)}.Finite) :
    ContinuousOn (fun p : ℝ × ℂ => sweepOut G p.1 p.2) (Icc 0 1 ×ˢ {w | ∀ k, w ≠ G k 0}) := by
  rintro ⟨s, w⟩ ⟨hs, hw⟩
  by_cases hin : ∃ k, ‖(G k).symm w‖ < 1
  · obtain ⟨k, hk⟩ := hin
    refine ((slide_continuousAt (G k) (s := s) (hw k)).congr ?_).continuousWithinAt
    have ho : IsOpen {p : ℝ × ℂ | ‖(G k).symm p.2‖ < 1} :=
      isOpen_lt ((G k).symm.continuous.comp continuous_snd).norm continuous_const
    filter_upwards [ho.mem_nhds hk] with p hp
    exact (sweepOut_in hd hp p.1).symm
  · have hoff : ∀ k, 1 ≤ ‖(G k).symm w‖ := fun k => not_lt.1 fun h => hin ⟨k, h⟩
    show Tendsto _ _ (𝓝 (sweepOut G s w))
    rw [sweepOut_off hoff, Metric.tendsto_nhds]
    intro ε hε
    have hfin := hnull (ε / 2) (by positivity)
    have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, w), ∀ k ∈ {k | ε / 2 ≤ diam (G k '' closedBall 0 1)},
        ‖(G k).symm p.2‖ < 1 → dist (slide (G k) p.1 p.2) w < ε := by
      refine (hfin.eventually_all).2 fun k _ => ?_
      rcases (hoff k).lt_or_eq with h | h
      · have ho : IsOpen {p : ℝ × ℂ | 1 < ‖(G k).symm p.2‖} :=
          isOpen_lt continuous_const ((G k).symm.continuous.comp continuous_snd).norm
        filter_upwards [ho.mem_nhds h] with p hp hp'
        exact absurd hp (not_lt.2 hp'.le)
      · have := (slide_continuousAt (G k) (s := s) (hw k)).tendsto
        simp only [slide_rim (G k) s h.symm] at this
        filter_upwards [Metric.tendsto_nhds.1 this ε hε] with p hp _ using hp
    have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, w), dist p.2 w < ε / 2 :=
      (continuous_snd.tendsto (s, w)).eventually (ball_mem_nhds w (by positivity))
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with p hp1 hp2 hp
    by_cases hpin : ∃ k, ‖(G k).symm p.2‖ < 1
    · obtain ⟨k, hk⟩ := hpin
      rw [sweepOut_in hd hk]
      by_cases hkF : ε / 2 ≤ diam (G k '' closedBall 0 1)
      · exact hp1 k hkF hk
      · have := slide_close hp.1 (hp.2 k) hk.le
        linarith [dist_triangle (slide (G k) p.1 p.2) p.2 w, not_le.1 hkF]
    · rw [sweepOut_off fun k => not_lt.1 fun h => hpin ⟨k, h⟩]
      linarith

/-- **Out of the holes.** A closed path which misses the centres of a null family of disjoint
disks is pushed onto the complement of the open disks; about a point off the closed disks it
turns as before. -/
theorem push_out (hd : ∀ i j w, ‖(G i).symm w‖ < 1 → ‖(G j).symm w‖ < 1 → i = j)
    (hnull : ∀ ε > 0, {k | ε ≤ diam (G k '' closedBall 0 1)}.Finite)
    {C : ℝ → ℂ} (hC : Continuous C) (h01 : C 0 = C 1) (hCc : ∀ t k, C t ≠ G k 0)
    {z : ℂ} (hz : ∀ k, z ∉ G k '' closedBall 0 1) {n : ℤ} (hT : Turns C z n) :
    ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = g 1 ∧ Turns g z n ∧
      (∀ t, (∀ k, 1 ≤ ‖(G k).symm (C t)‖) → g t = C t) ∧
      (∀ t k, ‖(G k).symm (C t)‖ < 1 → ‖(G k).symm (g t)‖ = 1 ∧
        dist (g t) (C t) ≤ diam (G k '' closedBall 0 1)) := by
  have hc := sweepOut_continuous hd hnull
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hF : ContinuousOn (fun p : ℝ × ℝ => sweepOut G p.1 (C p.2)) (Icc 0 1 ×ˢ univ) :=
    hc.comp (f := fun p : ℝ × ℝ => (p.1, C p.2)) (by fun_prop) fun p hp => ⟨hp.1, hCc p.2⟩
  have hoff : ∀ s, sweepOut G s ∘ C = fun t => sweepOut G s (C t) := fun _ => rfl
  have h0 : ∀ t, sweepOut G 0 (C t) = C t := by
    intro t
    by_cases hin : ∃ k, ‖(G k).symm (C t)‖ < 1
    · obtain ⟨k, hk⟩ := hin
      rw [sweepOut_in hd hk, slide_zero]
    · exact sweepOut_off (fun k => not_lt.1 fun h => hin ⟨k, h⟩) 0
  refine ⟨fun t => sweepOut G 1 (C t), ?_, by simp only [h01], ?_, fun t ht => sweepOut_off ht 1,
    fun t k hk => ?_⟩
  · rw [← continuousOn_univ]
    exact hF.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) fun t _ => ⟨h1, mem_univ _⟩
  · refine Turns.homotopy (F := fun s t => sweepOut G s (C t))
      (hF.mono (prod_mono le_rfl (subset_univ _))) ?_ (fun s _ => by simp only [h01])
      (by simpa only [h0] using hT)
    intro s hs t ht hh
    by_cases hin : ∃ k, ‖(G k).symm (C t)‖ < 1
    · obtain ⟨k, hk⟩ := hin
      rw [sweepOut_in hd hk] at hh
      exact hz k (hh ▸ slide_mem hs (hCc t k) hk.le)
    · rw [sweepOut_off fun k => not_lt.1 fun h => hin ⟨k, h⟩] at hh
      exact hT.off ht hh
  · simp only [sweepOut_in hd hk]
    refine ⟨?_, slide_close h1 (hCc t k) hk.le⟩
    rw [slide_norm _ h1 (hCc t k)]; ring

end Holes
end CriticalFK.P220
