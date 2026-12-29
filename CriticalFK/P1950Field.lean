import CriticalFK.P231Unique
import CriticalFK.P231Mean

/-! P1950: **the mean of a disk inside another disk** (`mean_inside`, deterministic). The chart q' of a smaller caller is the chart q of the larger one after
a conformal map f of the disk into itself and an automorphism (`exists_inside`). The field read in q' is the field read in q, moved by f, plus a constant,
off the point which q' sends to infinity (`reading_inside`). The boundary mean `P231.Tr` does not see one inner point (`tr_off`), so nothing has to be
proved about parts of the field at this point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal Classical
namespace CriticalFK.P1950
open S11 P223 P231
open S04 (DiskAut autMap autField automorphismLaw sourceInverse sourceInverse_left)

/-! ### The boundary value does not see an inner point -/

theorem bv_local {k k' : Fld hWin} {O : Window} (hO : O ≤ hWin) {p : ℂ} (hp : 0 < p.im) (hpO : ∀ z ∈ points hWin, z ≠ p → z ∈ points O)
    (e : restrictField O k = restrictField O k') {I : Set ℝ} {b : ℝ} (h : boundaryValue k I b) : boundaryValue k' I b := by
  intro K hK hKH hKI Φ hs hb
  obtain ⟨h1, h2⟩ := h K hK hKH hKI Φ hs hb
  refine ⟨h1, h2.congr' ?_⟩
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have h3 : ∀ᶠ n : ℕ in atTop, M < (2:ℝ)^n * p.im :=
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).atTop_mul_const hp).eventually_gt_atTop M
  filter_upwards [h1, h3] with n a1 a2
  have h4 : tsupport (thinTest (Φ n) n) ⊆ points O := by
    intro z hz
    refine hpO z (a1 hz) fun hzp => ?_
    have h5 : tsupport (thinTest (Φ n) n) ⊆ (fun z : ℂ => ((z.re : ℂ) + ↑((2:ℝ)^n*z.im)*Complex.I)) ⁻¹' K := by
      refine closure_minimal (fun w hw => ?_) (hK.isClosed.preimage (by fun_prop))
      refine hs n (subset_tsupport _ fun h0 => hw ?_)
      show (2:ℝ)^n * Φ n _ = 0
      rw [h0, mul_zero]
    have h6 := hM _ (h5 hz)
    have h7 := (Complex.abs_im_le_norm _).trans h6
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] at h7
    rw [hzp] at h7
    exact absurd ((le_abs_self _).trans h7) (not_le.2 a2)
  -- the test is a test on O
  have key : k (asTest hWin (thinTest (Φ n) n)) = k' (asTest hWin (thinTest (Φ n) n)) := by
    let φ : Test hWin := ⟨thinTest (Φ n) n, N59_2Fin.thin_contDiff _ _, N59_2Fin.thin_compact, a1⟩
    let ψ : Test O := ⟨thinTest (Φ n) n, N59_2Fin.thin_contDiff _ _, N59_2Fin.thin_compact, h4⟩
    have h5 : asTest hWin (thinTest (Φ n) n) = φ := P231.asTest_of φ fun _ => rfl
    have h8 : asTest hWin (ψ : ℂ → ℝ) = φ := P231.asTest_of φ fun _ => rfl
    have h7 := congrArg (fun h : Fld O => h ψ) e
    rw [S03F1.restrict_eval hO, S03F1.restrict_eval hO, h8] at h7
    rw [h5]; exact h7
  rw [key]

/-- Fields which agree off one point of the disk have the same boundary value in all charts. -/
theorem moved_local {h h' : Fld dWin} {O : Window} (hO : O ≤ dWin) {p : ℂ} (hp : p ∈ points dWin) (hpO : ∀ z ∈ points dWin, z ≠ p → z ∈ points O)
    (e : restrictField O h = restrictField O h') (g : DiskAut) {I : Set ℝ} {b : ℝ} (hb : boundaryValue (P88.moved 0 g (half h)) I b) :
    boundaryValue (P88.moved 0 g (half h')) I b := by
  set F : ℂ → ℂ := S04.cayley ∘ P88.act g with hF
  have hFc : Conf F hWin dWin := P88.conf_cayley.comp (P88.conf_act g)
  have em (k : Fld dWin) : P88.moved 0 g (half k) = chg 0 hWin F k := MoT.chg_comp 0 P88.conf_cayley (P88.conf_act g) k
  obtain ⟨p', hp', hpp⟩ : ∃ p' ∈ points hWin, F p' = p := by
    obtain ⟨w, hw, h1⟩ := conf_cayley_bij.2.2.2 hp
    obtain ⟨v, hv, h2⟩ := (act_bij g).2.2.2 hw
    exact ⟨v, hv, by show S04.cayley (P88.act g v) = p; rw [h2, h1]⟩
  have ho : IsOpen (points hWin ∩ F ⁻¹' points O) := hFc.diff.continuousOn.isOpen_inter_preimage hWin.isOpen O.isOpen
  let O' : Window := ⟨_, ho⟩
  have hO' : O' ≤ hWin := fun z hz => hz.1
  have hc : Conf F O' O := ⟨hFc.diff.mono hO', hFc.inj.mono hO', fun z hz => hz.2⟩
  have hr (k : Fld dWin) : restrictField O' (chg 0 hWin F k) = chg 0 O' F (restrictField O k) := by
    rw [S03S2.rest_chg 0 hFc hO', S03S2.chg_rest 0 hc hO]
  rw [em] at hb ⊢
  refine bv_local hO' (p := p') (show 0 < p'.im from hp') (fun z hz hne => ⟨hz, hpO _ (hFc.maps hz) fun e1 => hne ?_⟩) ?_ hb
  · exact hFc.inj hz hp' (e1.trans hpp.symm)
  · rw [hr, hr, e]

/-- **The mean is seen although a point is missing.** -/
theorem tr_off {h h' : Fld dWin} (H : Tr h) (H' : Tr h') {O : Window} (hO : O ≤ dWin) {p : ℂ} (hp : p ∈ points dWin)
    (hpO : ∀ z ∈ points dWin, z ≠ p → z ∈ points O) {A : DiskAut} {c : ℝ}
    (e : restrictField O h' = restrictField O (shift (autField 0 A h) c)) : c = 0 := by
  have h1 := (tr_aut A).2 H
  have h3 : ∀ᵐ _g ∂automorphismLaw, c = 0 := by
    filter_upwards [h1.ae, H'.ae] with g g1 g2
    have g2 := moved_local hO hp hpO e g g2
    rw [half_shift, moved_shift] at g2
    have g3 := N62_8Fin.bv_shift (c := c) g1
    have := N59_2Fin.boundaryValue_unique isOpen_Ioi ⟨1, mem_Ioi.2 one_pos⟩ g3 g2
    linarith
  exact h3.exists.choose_spec

/-! ### The chart of a smaller caller -/

variable {q q' : QuantumChart} {D D' : Window} {f : ℂ → ℂ}

theorem back_diff (h : Fits q D) {w : ℂ} (hwD : w ∈ points D) : DifferentiableAt ℂ (fun y => q.inverse (pt y)) w := by
  let I : ℂ → ℂ := fun y => q.inverse (pt y)
  have hI : ∀ y ∈ points D, I y ∈ IGBlueprint.D ∧ q.embed (I y) = pt y := fun y hy => by
    obtain ⟨v, hv, hv'⟩ := h.mem_iff.2 hy
    have h3 : I y = v := by
      show q.inverse (pt y) = v
      rw [← hv']; exact q.inverse_embed h.2 (D_cB hv)
    rw [h3]; exact ⟨hv, hv'⟩
  have hIc : ContinuousAt I w := by
    have h3 : ContinuousOn I (points D) :=
      h.inverse_cont.comp OnePoint.continuous_coe.continuousOn fun y hy => image_mono (fun _ => D_cB) (h.mem_iff.2 hy)
    exact h3.continuousAt (D.isOpen.mem_nhds hwD)
  have hne : q.embed (I w) ≠ pole := by rw [(hI w hwD).2]; exact OnePoint.coe_ne_infty w
  have hd := h.coord_diff (hI w hwD).1 hne
  have hd0 : deriv q.coord (I w) ≠ 0 := by
    have hc := h.coord_conf
    refine QuantumZipper.CA.deriv_ne_zero_of_injOn (offPole q).isOpen hc.diff hc.inj ?_
    show I w ∈ points (offPole q)
    rw [points_offPole, poles_closed]
    exact ⟨(hI w hwD).1, hne⟩
  have hleft : ∀ᶠ y in 𝓝 w, q.coord (I y) = y := by
    filter_upwards [D.isOpen.mem_nhds hwD] with y hy
    unfold QuantumChart.coord; rw [(hI y hy).2]; rfl
  exact (hd.hasDerivAt.of_local_left_inverse hIc hd0 hleft).differentiableAt

theorem coord_pt {y : ℂ} (hy : q.embed y ≠ pole) : pt (q.coord y) = q.embed y := by
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hy
  unfold QuantumChart.coord; rw [← hu]; rfl

/-- **The chart of the smaller caller** is f after an automorphism. -/
theorem exists_inside (h : Fits q D) (h' : Fits q' D') (hf : Conf f dWin dWin)
    (e : q'.embed '' IGBlueprint.D = q.embed '' (f '' IGBlueprint.D)) :
    ∃ A : DiskAut, ∀ z ∈ IGBlueprint.D, q'.embed z = q.embed (f (autMap A z)) := by
  have dD : points dWin = IGBlueprint.D := by ext z; exact P88.mem_disk.trans mem_D.symm
  have fD : f '' IGBlueprint.D ⊆ IGBlueprint.D := by rintro _ ⟨z, hz, rfl⟩; rw [← dD] at hz ⊢; exact hf.maps hz
  let ψ : ℂ → ℂ := transit q' q
  have hψ : ∀ z ∈ IGBlueprint.D, ψ z ∈ f '' IGBlueprint.D ∧ q.embed (ψ z) = q'.embed z := fun z hz => by
    obtain ⟨v, hv, hv'⟩ : q'.embed z ∈ q.embed '' (f '' IGBlueprint.D) := e ▸ mem_image_of_mem _ hz
    have h3 : ψ z = v := by
      show q.inverse (q'.embed z) = v
      rw [← hv']; exact q.inverse_embed h.2 (D_cB (fD hv))
    rw [h3]; exact ⟨hv, hv'⟩
  have hc : ContinuousOn ψ IGBlueprint.D := by
    refine h.inverse_cont.comp q'.continuous_embed.continuousOn fun z hz => ?_
    rw [← (hψ z hz).2]; exact mem_image_of_mem _ (D_cB (fD (hψ z hz).1))
  have off : ∀ z ∈ IGBlueprint.D, q'.embed z ≠ pole → DifferentiableAt ℂ ψ z := fun z hz hp => by
    have hw : q'.coord z ∈ points D := by
      refine h.mem_iff.1 ?_
      rw [coord_pt hp, ← (hψ z hz).2]; exact mem_image_of_mem _ (fD (hψ z hz).1)
    refine (DifferentiableAt.comp z (back_diff h hw) (h'.coord_diff hz hp)).congr_of_eventuallyEq ?_
    filter_upwards [q'.continuous_embed.continuousAt.eventually_ne hp] with y hy
    show q.inverse (q'.embed y) = q.inverse (pt (q'.coord y))
    rw [coord_pt hy]
  have hd : ∀ z ∈ IGBlueprint.D, DifferentiableAt ℂ ψ z := fun z hz => by
    by_cases hp : q'.embed z = pole
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [open_disk.mem_nhds hz] with y hy hyz
        exact off y hy fun e => hyz (h'.2 (D_cB hy) (D_cB hz) (e.trans hp.symm))
      · exact hc.continuousAt (open_disk.mem_nhds hz)
    · exact off z hz hp
  let b : ℂ → ℂ := sourceInverse dWin f
  have hb : ∀ z ∈ IGBlueprint.D, b (f z) = z := fun z hz => sourceInverse_left hf (dD ▸ hz)
  have hB : ∀ z ∈ IGBlueprint.D, b (ψ z) ∈ IGBlueprint.D ∧ f (b (ψ z)) = ψ z := fun z hz => by
    obtain ⟨v, hv, hv'⟩ := (hψ z hz).1
    rw [← hv', hb v hv]; exact ⟨hv, rfl⟩
  have hbij : BijOn (b ∘ ψ) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun z hz => (hB z hz).1, fun z hz w hw hzw => ?_, fun v hv => ?_⟩
    · have h1 : ψ z = ψ w := by rw [← (hB z hz).2, ← (hB w hw).2]; exact congrArg f hzw
      exact h'.2 (D_cB hz) (D_cB hw) (by rw [← (hψ z hz).2, ← (hψ w hw).2, h1])
    · obtain ⟨z, hz, hz'⟩ : q.embed (f v) ∈ q'.embed '' IGBlueprint.D := e ▸ mem_image_of_mem _ (mem_image_of_mem _ hv)
      refine ⟨z, hz, ?_⟩
      have h1 : ψ z = f v := h.2 (D_cB (fD (hψ z hz).1)) (D_cB (fD (mem_image_of_mem _ hv))) ((hψ z hz).2.trans hz')
      show b (ψ z) = v
      rw [h1, hb v hv]
  obtain ⟨A, hA⟩ := P100.exists_aut_ball (fun z hz => (DifferentiableAt.comp z
    (P88.source_hasDeriv hf (by rw [dD]; exact (hψ z hz).1)) (hd z hz)).differentiableWithinAt) hbij
  refine ⟨A, fun z hz => ?_⟩
  rw [← hA hz]
  show _ = q.embed (f (b (ψ z)))
  rw [(hB z hz).2, (hψ z hz).2]

/-- **The field of the smaller caller**, off the point at infinity. -/
theorem reading_inside (h : Fits q D) (h' : Fits q' D') (hf : Conf f dWin dWin) {A : DiskAut}
    (hA : ∀ z ∈ IGBlueprint.D, q'.embed z = q.embed (f (autMap A z))) (hD : D' ≤ D) {U U' : Window} (hU : D ≤ U) (hU' : D' ≤ U') {L : Fld U} {L' : Fld U'} {k k' : Fld dWin} {c : ℝ}
    (hp : q.Pulls 0 L k) (hp' : q'.Pulls 0 L' k') (e : restrictField D' L' = shift (restrictField D' L) c) :
    restrictField (offPole q') k' = restrictField (offPole q') (shift (autField 0 A (pullAdd dWin f (fun _ => 0) k)) c) := by
  have Q0 : Q 0 = 0 := by unfold Q QuantumZipper.Qc; simp
  rw [← Q0] at hp hp'
  have dD : points dWin = IGBlueprint.D := by ext z; exact P88.mem_disk.trans mem_D.symm
  have le : ∀ q : QuantumChart, offPole q ≤ dWin := fun q z hz => by
    have hz : z ∈ points (offPole q) := hz
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  have hfa : Conf (f ∘ autMap A) dWin dWin := hf.comp (P88.conf_aut A)
  have ho : Conf (f ∘ autMap A) (offPole q') (offPole q) := by
    refine ⟨hfa.diff.mono (le q'), hfa.inj.mono (le q'), fun z hz => ?_⟩
    have h1 := hfa.maps (le q' hz)
    rw [points_offPole, poles_closed] at hz ⊢
    refine ⟨dD ▸ h1, ?_⟩
    show q.embed (f (autMap A z)) ≠ pole
    rw [← hA z hz.1]; exact hz.2
  have hc := coord_into h
  have hc' := coord_into h'
  have e0 : autField 0 A (pullAdd dWin f (fun _ => 0) k) = chg 0 dWin (f ∘ autMap A) k := by
    rw [← corr_zero f]
    exact MoT.chg_comp 0 hf (P88.conf_aut A) k
  have e1 : restrictField (offPole q') (shift (chg 0 dWin (f ∘ autMap A) k) c) =
      shift (restrictField (offPole q') (chg 0 dWin (f ∘ autMap A) k)) c := Lib.N21_2.restrict_shift (le q') _ _
  have e2 : chg 0 (offPole q') q'.coord (shift (restrictField D' L) c) = shift (chg 0 (offPole q') q'.coord (restrictField D' L)) c :=
    S03S2.chg_add 0 hc' _ continuousOn_const
  have e3 : chg 0 (offPole q') q'.coord (restrictField D' L) = chg 0 (offPole q') q'.coord (restrictField D L) := by
    rw [S03S2.chg_rest 0 hc' (hD.trans hU), S03S2.chg_rest 0 ⟨hc'.diff, hc'.inj, fun z hz => hD (hc'.maps hz)⟩ hU]
  rw [e0, e1, pulls_off h' 0 hU' hp', e, e2, S03S2.rest_chg 0 hfa (le q'), ← S03S2.chg_rest 0 ho (le q), pulls_off h 0 hU hp,
    MoT.chg_comp 0 hc ho, e3]
  congr 1
  refine S03S2.chg_congr' 0 (fun z hz => ?_) _
  have hz : z ∈ points (offPole q') := hz
  rw [points_offPole] at hz
  show value _ = value _
  rw [hA z hz.1]; rfl

/-- **The mean inside**: if both fields are lifts of one field modulo the period, the means m and m' agree modulo the period. -/
theorem mean_inside (h : Fits q D) (h' : Fits q' D') (hf : Conf f dWin dWin) (hi : q'.embed '' IGBlueprint.D = q.embed '' (f '' IGBlueprint.D))
    (hD : D' ≤ D) {U U' : Window} (hU : D ≤ U) (hU' : D' ≤ U') {L : Fld U} {L' : Fld U'} {k k' : Fld dWin} {c m m' : ℝ} (hp : q.Pulls 0 L k) (hp' : q'.Pulls 0 L' k')
    (e : restrictField D' L' = shift (restrictField D' L) c) (H : Tr (shift (pullAdd dWin f (fun _ => 0) k) (-m))) (H' : Tr (shift k' (-m'))) :
    m' = m + c := by
  obtain ⟨A, hA⟩ := exists_inside h h' hf hi
  have h1 := reading_inside h h' hf hA hD hU hU' hp hp' e
  have le : offPole q' ≤ dWin := fun z hz => by
    have hz : z ∈ points (offPole q') := hz
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  set T := pullAdd dWin f (fun _ => 0) k
  have h2 : restrictField (offPole q') (shift k' (-m')) = restrictField (offPole q') (shift (autField 0 A (shift T (-m))) (m + c - m')) := by
    have a1 : autField 0 A (shift T (-m)) = shift (autField 0 A T) (-m) := S03S2.chg_add 0 (P88.conf_aut A) T continuousOn_const
    rw [a1, N25_2Pin.shift_shift, Lib.N21_2.restrict_shift le, h1, ← Lib.N21_2.restrict_shift le, N25_2Pin.shift_shift]
    congr 2; ring
  obtain ⟨p, hp1, hp2⟩ : ∃ p ∈ points dWin, ∀ z ∈ points dWin, z ≠ p → z ∈ points (offPole q') := by
    have dD : points dWin = IGBlueprint.D := by ext z; exact P88.mem_disk.trans mem_D.symm
    rw [dD]
    by_cases hq : q'.poles = ∅
    · exact ⟨0, mem_D.2 (by simp), fun z hz _ => by rw [points_offPole, hq, sdiff_empty]; exact hz⟩
    · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hq
      refine ⟨p, hp.1, fun z hz hne => ?_⟩
      rw [points_offPole]
      exact ⟨hz, fun hz' => hne (h'.2 (D_cB hz) (D_cB hp.1) (hz'.2.trans hp.2.symm))⟩
  have := tr_off H H' le hp1 hp2 h2
  linarith

end CriticalFK.P1950
#print axioms CriticalFK.P1950.mean_inside
