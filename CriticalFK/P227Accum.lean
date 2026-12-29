import CriticalFK.P227FanLayer
import CriticalFK.P227NearTarget
import CriticalFK.P227SlotDisc

/-! P227: the contacts of every path of a sampled fan accumulate at the source. For fixed ends an initial arc without
contact would lie on one crosscut, which ends at the source; this contradicts the ordinary-point clause of L6.5. The
law of the half-plane path does not depend on the ends, so the same holds for random ends. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- Real points at distance between 1/(l+1) and 1/(m+1) from zero. -/
def realRing (m l : ℕ) : Set Sph := pt '' {z : ℂ | z.im = 0 ∧ 1 / ((l : ℝ) + 1) ≤ |z.re| ∧ |z.re| ≤ 1 / ((m : ℝ) + 1)}

theorem realRing_closed (m l : ℕ) : IsClosed (realRing m l) := by
  have h1 : IsClosed {z : ℂ | z.im = 0 ∧ 1 / ((l : ℝ) + 1) ≤ |z.re| ∧ |z.re| ≤ 1 / ((m : ℝ) + 1)} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter ((isClosed_le continuous_const Complex.continuous_re.abs).inter
      (isClosed_le Complex.continuous_re.abs continuous_const))
  have h2 : IsCompact {z : ℂ | z.im = 0 ∧ 1 / ((l : ℝ) + 1) ≤ |z.re| ∧ |z.re| ≤ 1 / ((m : ℝ) + 1)} := by
    refine (isCompact_closedBall (0 : ℂ) (1 / ((m : ℝ) + 1))).of_isClosed_subset h1 fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [hz.1, abs_zero, add_zero]; exact hz.2.2
  exact (h2.image OnePoint.continuous_coe).isClosed

/-- The curve has no real point near zero. -/
def Lift0 : Set Curve := ⋃ m, ⋂ l, (hits (realRing m l))ᶜ

theorem measurable_lift0 : MeasurableSet Lift0 :=
  .iUnion fun m => .iInter fun l => (measurable_hits (realRing_closed m l)).compl

theorem notMem_lift0 {c : Curve} : c ∉ Lift0 ↔ ∀ m, ∃ l, (c.trace ∩ realRing m l).Nonempty := by
  simp only [Lift0, mem_iUnion, mem_iInter, mem_compl_iff, not_exists, not_forall, not_not, hits, mem_ofPred_eq, not_disjoint_iff_nonempty_inter]

section
variable {x y : ℂ} (hE : Ends (x, y)) {c : Curve} (hs : c.Simple) (hc : halfChord c)
include hE hs hc

theorem image_disc_iff {u : ℂ} (hu : 0 ≤ u.im) : discChord x y (pt u) ∈ disc ↔ 0 < u.im := by
  obtain ⟨h1, h2, h3⟩ := hE
  have h0 := shift_ne h1 h2 h3 hu
  rw [discChord_pt h0, ← discChord_norm h1 h2 h3 h0]
  constructor
  · rintro ⟨w, hw, e⟩
    rw [← OnePoint.coe_injective e]; exact mem_ball_zero_iff.1 hw
  · exact fun h => ⟨_, mem_ball_zero_iff.2 h, rfl⟩

theorem lift0_of_contacts (H : ∀ O : Set Sph, IsOpen O → pt x ∈ O → ∃ z ∈ (c.map (discChord x y)).trace ∩ O, z ≠ pt x ∧ z ∉ disc) : c ∉ Lift0 := by
  have hE' : Ends (x, y) := hE
  obtain ⟨h1, h2, h3⟩ : ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ x ≠ y := hE
  have hF := continuous_discChord h1 h2 h3
  have hi := injective_discChord h1 h2 h3
  refine notMem_lift0.2 fun m => ?_
  have hO : IsOpen (pt '' Metric.ball (0 : ℂ) (1 / ((m : ℝ) + 1))) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hK : IsCompact (closure half \ pt '' Metric.ball (0 : ℂ) (1 / ((m : ℝ) + 1))) := (isClosed_closure.sdiff hO).isCompact
  obtain ⟨z, ⟨hz, hzO⟩, hzx, hzd⟩ := H _ (hK.image hF).isClosed.isOpen_compl (by
    rintro ⟨w, ⟨-, hw⟩, e⟩
    rw [← discChord_zero h1 h2 h3] at e
    exact hw ⟨0, Metric.mem_ball_self (by positivity), (hi e).symm⟩)
  rw [(image_chord hE' hs hc).2.2.2.2] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hwc := hc.2.2 hw
  obtain ⟨u, hu, rfl⟩ : w ∈ pt '' Metric.ball (0 : ℂ) (1 / ((m : ℝ) + 1)) := by
    by_contra hh; exact hzO ⟨w, ⟨hwc, hh⟩, rfl⟩
  have hi0 : 0 ≤ u.im := N6_3Fin.closure_half_coe hwc
  have him : u.im = 0 := le_antisymm (not_lt.1 fun h => hzd ((image_disc_iff hE' hs hc hi0).2 h)) hi0
  have hre : 0 < |u.re| := abs_pos.2 fun h => hzx (by rw [show u = 0 from Complex.ext h him]; exact discChord_zero h1 h2 h3)
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hre
  refine ⟨l, _, hw, u, ⟨him, hl.le, ?_⟩, rfl⟩
  exact (Complex.abs_re_le_norm u).trans (mem_ball_zero_iff.1 hu).le

theorem contacts_of_lift0 (h : c ∉ Lift0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (0 : ℝ) ε, t < 1 ∧ (c.map (discChord x y)).run t ∉ disc := by
  have hE' : Ends (x, y) := hE
  obtain ⟨h1, h2, h3⟩ : ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ x ≠ y := hE
  have hF := continuous_discChord h1 h2 h3
  have hi := injective_discChord h1 h2 h3
  obtain ⟨i1, i2, i3, i4, i5⟩ := image_chord hE' hs hc
  set P := c.map (discChord x y) with hP
  let δ := min ε 1 / 2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by have := min_le_right ε 1; simp only [δ]; linarith
  have hδε : δ < ε := by have := min_le_left ε 1; simp only [δ]; linarith
  have hK : IsCompact (P.run '' Icc δ 1) := isCompact_Icc.image (P222.continuous_run P)
  have hO : IsOpen (discChord x y ⁻¹' (P.run '' Icc δ 1)ᶜ) := hK.isClosed.isOpen_compl.preimage hF
  have h0 : pt 0 ∈ discChord x y ⁻¹' (P.run '' Icc δ 1)ᶜ := by
    show discChord x y (pt 0) ∉ _
    rw [discChord_zero h1 h2 h3]
    rintro ⟨t, ht, e⟩
    have : t = 0 := i1 ⟨hδ.le.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans i2.symm)
    rw [this] at ht; exact absurd ht.1 (not_le.2 hδ)
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 (hO.preimage OnePoint.continuous_coe) 0 h0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ
  obtain ⟨l, _, hw, u, ⟨him, hl, hu⟩, rfl⟩ := notMem_lift0.1 h m
  have hnd : discChord x y (pt u) ∉ disc := fun hh => by
    have := (image_disc_iff hE' hs hc him.ge).1 hh; rw [him] at this; exact lt_irrefl _ this
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re, abs_zero] at hl
    exact absurd hl (not_le.2 (by positivity))
  have hub : u ∈ Metric.ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((Complex.norm_le_abs_re_add_abs_im u).trans ?_) hm
    rw [him, abs_zero, add_zero]; exact hu
  obtain ⟨t, ht, e⟩ : discChord x y (pt u) ∈ P.trace := i5 ▸ mem_image_of_mem _ hw
  have ht0 : t ≠ 0 := by
    rintro rfl
    have e2 : discChord x y (pt 0) = discChord x y (pt u) := (discChord_zero h1 h2 h3).trans (i2.symm.trans e)
    exact hu0 (OnePoint.coe_injective (hi e2)).symm
  have htδ : t < δ := by
    by_contra hh
    exact hρO hub ⟨t, ⟨not_lt.1 hh, ht.2⟩, e⟩
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), htδ.trans hδε⟩, by linarith, by rw [e]; exact hnd⟩
end

/-- For fixed ends. -/
theorem fixed_contacts (h65 : S10.L6_5_crosscuts) (h65i : S10.L6_5_identification) (h65p : S10.L6_5_point) {e : CallerEndpoints} (he : DenseList e) :
    ∀ᵐ h ∂gffLaw dWin (fun _ => 0), ∀ O : Set Sph, IsOpen O → pt e.1 ∈ O → ∃ z ∈ (fan0 e h 0).trace ∩ O, z ≠ pt e.1 ∧ z ∉ disc := by
  have hμ : IsProbabilityMeasure (Measure.dirac e) := inferInstance
  have hd : ∀ᵐ e' ∂Measure.dirac e, DenseList e' := (ae_dirac_eq e).symm ▸ he
  have g1 := S10.ae_of_dirac e _ (fresh_geometric h65 _ hμ hd)
  have hid := h65i.fixed S10.round_isJordanWindow 0 (fun _ => pt e.1) (fun _ i => pt (e.2 i)) fun _ => ordinary_of_good he.1 he.2
  have hx : e.1 ∈ frontier (points dWin) := by
    have h1 : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [mem_ball_zero_iff]; exact P88.mem_disk
    rw [h1, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]
    exact he.1.1
  have hpo := h65p dWin S10.round_isJordanWindow 0 e.1 hx
  rw [zero_mul] at hid hpo
  filter_upwards [g1, hid, hpo] with h g1 g2 g3 O hO hxO
  by_contra hno
  push Not at hno
  obtain ⟨a1, -, -, -, a5, -, -, -⟩ := g1
  obtain ⟨b1, b2, b3, b4⟩ := a5 0
  set P := fan0 e h 0 with hP
  have hcont := P222.continuous_run P
  rw [S10.onSphere_dWin] at b3 b4 a1
  have hdo : IsOpen (disc : Set Sph) := SphereRiemann.isRegion_disc.1
  have h0O : P.run 0 ∈ O := by rw [show P.run 0 = pt e.1 from b2]; exact hxO
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO.preimage hcont) 0 h0O
  let t₀ := min ε 1 / 2
  have ht0 : 0 < t₀ := by positivity
  have ht1 : t₀ < 1 := by have := min_le_right ε 1; simp only [t₀]; linarith
  have htε : t₀ < ε := by have := min_le_left ε 1; simp only [t₀]; linarith
  have hin : ∀ t, 0 < t → t ≤ t₀ → P.run t ∈ disc := fun t h1 h2 => by
    have tI : t ∈ unitInterval := ⟨h1.le, h2.trans ht1.le⟩
    refine hno _ ⟨⟨t, tI, rfl⟩, hεO ?_⟩ fun hh => ?_
    · rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos h1]; linarith
    · exact h1.ne' (b1 tI ⟨le_rfl, zero_le_one⟩ (hh.trans b2.symm))
  let T : Set ℝ := Icc t₀ 1 ∩ P.run ⁻¹' discᶜ
  have hT : IsClosed T := isClosed_Icc.inter (hdo.isClosed_compl.preimage hcont)
  have h1T : (1 : ℝ) ∈ T := ⟨⟨ht1.le, le_rfl⟩, fun hh => (hdo.frontier_eq ▸ b3).2 hh⟩
  have hbd : BddBelow T := ⟨t₀, fun t ht => ht.1.1⟩
  have hs := hT.csInf_mem ⟨1, h1T⟩ hbd
  set τ := sInf T with hτ
  have hτ0 : 0 < τ := ht0.trans_le hs.1.1
  have hopen : ∀ t ∈ Ioo 0 τ, P.run t ∈ disc := fun t ht => by
    rcases le_total t t₀ with h1 | h1
    · exact hin t ht.1 h1
    · by_contra hh
      exact absurd (csInf_le hbd (show t ∈ T from ⟨⟨h1, ht.2.le.trans hs.1.2⟩, hh⟩)) (not_le.2 ht.2)
  have ha : P.part 0 τ ∈ S10.fanExcursions dWin (S10.fan dWin 0 (pt e.1) (fun i => pt (e.2 i)) h) := by
    refine ⟨0, 0, τ, le_rfl, hτ0, hs.1.2, rfl, ?_, ?_, ?_⟩
    · rw [N31_6.start_part, S10.onSphere_dWin]; exact (show P.run 0 = pt e.1 from b2).symm ▸ a1
    · rw [N31_6.finish_part, S10.onSphere_dWin, hdo.frontier_eq]
      exact ⟨b4 ⟨τ, ⟨hτ0.le, hs.1.2⟩, rfl⟩, hs.2⟩
    · rw [P222.openTrace_part b1 le_rfl hτ0 hs.1.2, S10.onSphere_dWin]
      rintro _ ⟨t, ht, rfl⟩; exact hopen t ht
  obtain ⟨n, n1, -, n2⟩ := g2.2.2.2 0 _ ha 1 (Or.inr rfl)
  obtain ⟨w, hw, e'⟩ := n2 (show pt e.1 ∈ (P.part 0 τ).trace by
    rw [N15_1.trace_part _ le_rfl hτ0.le hs.1.2]; exact ⟨0, ⟨le_rfl, hτ0.le⟩, b2⟩)
  rw [OnePoint.coe_injective e'] at hw
  exact g3 n n1 (frontier_subset_closure hw)

theorem lift0_null (h65 : S10.L6_5_crosscuts) (h65i : S10.L6_5_identification) (h65p : S10.L6_5_point) {e : CallerEndpoints} (he : DenseList e) :
    chordal 4 lineWord Lift0 = 0 := by
  have hm : Measurable fun h : Fld dWin => halfPath (h, (e.1, e.2 0)) := measurable_halfPath.comp (measurable_id.prodMk measurable_const)
  rw [← halfPath_map (e.1, e.2 0), Measure.map_apply hm measurable_lift0]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [fixed_contacts h65 h65i h65p he, halfPath_law (e.1, e.2 0) ae_simple_chord] with h h1 h2
  refine lift0_of_contacts (he.1.ends 0) h2.1 h2.2 ?_
  have : fan0 e h 0 = _ := branch_eq (he.1.ends 0) h
  rwa [this] at h1

/-- **Contacts accumulate at the source.** -/
theorem fresh_accum (h65 : S10.L6_5_crosscuts) (h65i : S10.L6_5_identification) (h65p : S10.L6_5_point) : FreshFact Accum := by
  intro μ hμ hd
  obtain ⟨e₀, he₀⟩ := hd.exists
  have h0 := lift0_null h65 h65i h65p he₀
  let N := toMeasurable (chordal 4 lineWord) {c | ¬ (c.Simple ∧ halfChord c)}
  have hN0 : chordal 4 lineWord N = 0 := (measure_toMeasurable _).trans (ae_iff.1 ae_simple_chord)
  have h1 : ∀ k, ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), halfPath (w.2, (w.1.1, w.1.2 k)) ∉ N ∧ halfPath (w.2, (w.1.1, w.1.2 k)) ∉ Lift0 := by
    intro k
    have hk : Measurable fun e : CallerEndpoints => (e.1, e.2 k) := measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    exact (ae_random μ hk (S := Prod.snd ⁻¹' N) (measurable_snd (measurableSet_toMeasurable _ _)) fun ω => measure_eq_zero_iff_ae_notMem.1 hN0).and
      (ae_random μ hk (S := Prod.snd ⁻¹' Lift0) (measurable_snd measurable_lift0) fun ω => measure_eq_zero_iff_ae_notMem.1 h0)
  filter_upwards [ae_all_iff.2 h1, Measure.quasiMeasurePreserving_fst.ae hd] with w hw hd j ε hε
  obtain ⟨a, b⟩ := hw j
  have a' : (halfPath (w.2, (w.1.1, w.1.2 j))).Simple ∧ halfChord (halfPath (w.2, (w.1.1, w.1.2 j))) := by
    by_contra hn; exact a (subset_toMeasurable _ _ hn)
  have : fan0 w.1 w.2 j = _ := branch_eq (hd.1.ends j) w.2
  rw [this]
  exact contacts_of_lift0 (hd.1.ends j) a'.1 a'.2 b hε

end CriticalFK.P227
#print axioms CriticalFK.P227.fresh_accum
