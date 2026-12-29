import CriticalFK.P1904Rim
import CriticalFK.P1862Marks
import CriticalFK.P1863Caller

/-! P1904, part 4: almost surely every branch of a fresh disk is a good critical cut (`Fine`), and any two of them fork. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1904
open S07 P1862
open S10 (MarkSample heightGap)
open S44 (cutMix SplitLaw critLaw levelLaw)
open P475 (un mkd)

/-- Almost every critical cut is good. -/
theorem fine_mix (h5 : S44.P5_3) (hx : S44.P5_3_mixed) (hd : S44.Q13_dense) (hc : S44.Q17_clock) {σ : Measure (ℝ × ℝ)} (hσ : SplitLaw σ) :
    ∀ᵐ p ∂cutMix σ, Fine p := by
  filter_upwards [P472.ae_smp (P474.critMap_exists_of h5) P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new)
      (P460.Q13_meet_of P201.U6_1a_new) hd hc hσ, P1860.zero_mix h5 hσ, hx σ hσ, P472.ae_geo P474.critLaw_endpoints hσ]
    with p ⟨h, g₀, S, e⟩ hz hm he
  have e1 : cutReadout 2 p = cutReadout 2 (p.1, g₀) := P472.same_run e
  have e2 : S05.quantumClock 2 p.1 p.2 = S05.quantumClock 2 p.1 g₀ := by
    funext s; unfold S05.quantumClock; rw [P472.same_raw e]
  exact ⟨S.marks, (P472.same_gen e S.crit.gen).fair, he, e2 ▸ S.mono, hm.2.2.2.2.1, by rw [e1]; exact S.corner, hm.1, hz⟩

/-- The marks of one branch. -/
def mark (j : ℕ) (m : MarkSample) : S05.MarkedD := ((m.1, m.2.1), m.2.2 j)

theorem mark_meas (j : ℕ) : Measurable (mark j) :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk ((measurable_pi_apply j).comp measurable_snd.snd)

/-- The law of the marks of one branch: random length, uniform source and target. -/
theorem mark_law {P : Measure MarkSample} (hP : FreshMarks P) : ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ l ∂ρ, 0 < l) ∧
    ∀ j, P.map (mark j) ≪ mkd (ρ.bind (S05.K 2)) := by
  obtain ⟨-, ρ, pρ, hρ, h⟩ := hP
  refine ⟨ρ, pρ, hρ, fun j => .mk fun N mN hN => ?_⟩
  have h1 : ∀ᵐ d ∂mkd (ρ.bind (S05.K 2)), d ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map P229.measurable_fresh.aemeasurable h1)
  have h3 := Measure.ae_ae_of_ae_bind P475.meas_K.aemeasurable h2
  have h4 := fresh_null h ((mark_meas j) mN) (by
    filter_upwards [h3, hρ] with l a hl
    exact P1863.ends_ae hl mN.compl a j)
  rw [Measure.map_apply (mark_meas j) mN]
  exact measure_eq_zero_iff_ae_notMem.2 h4

/-- **Transfer** of the properties of critical cuts to all branches of a fresh disk. -/
theorem branches {q : CutSample → Prop} (h : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → (∀ᵐ l ∂ρ, 0 < l) → ∀ᵐ p ∂P1863.cutsOf ρ, q p) :
    OnFresh fun m c J => ∀ j, q (S44.signedSample (c * heightGap) (mark j m, J)) := by
  intro P hP c
  have := hP.1
  have := P475.level_prob (c * heightGap)
  obtain ⟨ρ, pρ, hρ, hl⟩ := mark_law hP
  refine ae_all_iff.2 fun j => ?_
  have h1 := P475.sample_law P463.Q13_transport_of (c * heightGap) (mkd (ρ.bind (S05.K 2))) (P475.mkd_marks (P475.ae_OK_bind hρ))
  have h2 := P475.ae_pull (P475.sample_meas P463.Q13_transport_of (c * heightGap)) h1 (h ρ inferInstance hρ)
  have h3 : ∀ᵐ w ∂(P.map (mark j)).prod (levelLaw (c * heightGap)), q (S44.signedSample (c * heightGap) w) :=
    ((hl j).prod Measure.AbsolutelyContinuous.rfl).ae_le h2
  have h4 : (P.prod (levelLaw (c * heightGap))).map (Prod.map (mark j) id) = (P.map (mark j)).prod (levelLaw (c * heightGap)) := by
    have := Measure.map_prod_map P (levelLaw (c * heightGap)) (mark_meas j) measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  exact P475.ae_pull ((mark_meas j).prodMap measurable_id) h4 h3

/-- Any two branches fork. -/
theorem forks (hf : S44.Q13_fork) (hL : S04.L4_4_limit) :
    OnFresh fun m c J => (∀ j, ‖m.2.2 j‖ = 1) ∧ ∀ j i, m.2.2 j ≠ m.2.2 i → P474.ForkAtMarks (c * heightGap) (m.2.1, m.2.2 j, m.2.2 i) J := by
  intro P hP c
  have := hP.1
  have := P475.level_prob (c * heightGap)
  have ho : ∀ᵐ m ∂P, ∀ j, S44.GoodMarks m.2.1 (m.2.2 j) := (ordinary hL hP).2.mono fun m hm j => P212.ordinary_marks hm j
  filter_upwards [P474.fork_on_random_list hf P (c * heightGap) (X := fun m : MarkSample => m.2.1) (Y := fun m => m.2.2)
    measurable_snd.fst measurable_snd.snd ho, Measure.quasiMeasurePreserving_fst.ae ho] with w a b
  exact ⟨fun j => (b j).2.1, a⟩

end CriticalFK.P1904
