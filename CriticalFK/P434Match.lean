import CriticalFK.P291Match
import CriticalFK.P289Geom
import CriticalFK.P284Chain
import CriticalFK.P285Law
import CriticalFK.P280Density
import CriticalFK.P283Pack
import CriticalFK.S41StatementsSecond

/-! P434, part 15: **`Q9_match`** from the law identities `Q9_first` and `Q9_reflect`, by `P291.match_of`. What is checked here: the disk and the
chain on the two sides of the line have the prescribed length on the line; lengths and area of the disk of weight 3 are finite. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P434
open S41 P291

theorem q3_lengths : CriticalFK.S41.Q3_lengths := P280.Q3_lengths_of
theorem q3_chain : CriticalFK.S41.Q3_chain := P284.Q3_chain_of P280.Q3_lengths_of P280.Q3_density_of

/-- One invariant Borel set for the disks of weight 2 and 3. -/
theorem exists_inv_both : ∃ G : Set HField, P291.Inv G ∧ (∀ᵐ h ∂beadLaw 2 2, h ∈ G) ∧ ∀ᵐ h ∂beadLaw 2 3, h ∈ G := by
  obtain ⟨G, g, h2⟩ := exists_inv 2
  obtain ⟨G', g', h3⟩ := exists_inv 3
  refine ⟨G ∪ G', ⟨g.meas.union g'.meas, fun h hh => hh.elim (g.nice h) (g'.nice h), fun a ha h => ?_, fun c h => ?_⟩,
    h2.mono fun h hh => Or.inl hh, h3.mono fun h hh => Or.inr hh⟩
  · exact or_congr (g.dil a ha h) (g'.dil a ha h)
  · exact or_congr (g.shift c h) (g'.shift c h)

instance (c : ℝ) : (ae (S41.heightLaw c)).NeBot := by
  refine ae_neBot.2 fun h => ?_
  have h1 := (withDensity_eq_zero_iff (μ := (volume : Measure ℝ)) (f := fun m => ENNReal.ofReal (Real.exp (-c * m)))
    (by fun_prop)).1 h
  obtain ⟨x, hx⟩ := h1.exists
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx

/-- What holds for almost all beads, and does not change if a constant is added, holds for almost all shapes. -/
theorem shape_of_bead {G : Set HField} (hG : P291.Inv G) {W : ℝ} (h : ∀ᵐ h ∂beadLaw 2 W, h ∈ G) : ∀ᵐ ω ∂noise, beadShape 2 W ω ∈ G := by
  have h1 : ∀ᵐ q ∂noise.prod (S41.heightLaw (wedgeDrift 2 W)), beadOf 2 (wedgeDrift 2 W) 2 q ∈ G :=
    ae_of_ae_map (aemeasurable_beadOf 2 W) h
  have h2 := Measure.ae_ae_of_ae_prod h1
  filter_upwards [h2, P291.ae_shift W] with ω k1 k2
  obtain ⟨m, hm⟩ := k1.exists
  rw [k2 m] at hm
  exact (hG.shift _ _).1 hm

theorem disk_bead {G : Set HField} (hG : P291.Inv G) (h : ∀ᵐ h ∂beadLaw 2 2, h ∈ G) (s : Side) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ h ∂beadBy 2 2 s T, h ∈ G ∧ len 2 s h = ENNReal.ofReal T := by
  have hQ := (q3_lengths (fun _ => 2) (Or.inl rfl) 2 P291.near_two s).2.2.2.2.1 T hT
  refine Filter.Eventually.and ?_ (hQ.2.2.2.mono fun h hh => hh.1)
  unfold beadBy
  refine Measure.ae_smul_measure ?_ _
  refine (ae_map_iff (hQ.1.mono_ac (withDensity_absolutelyContinuous _ _)) hG.meas).2 ?_
  exact (withDensity_absolutelyContinuous _ _).ae_le ((shape_of_bead hG h).mono fun ω hω => (hG.shift _ _).2 hω)

theorem trunk_disk {G : Set HField} (hG : P291.Inv G) (h : ∀ᵐ h ∂beadLaw 2 2, h ∈ G) (s : Side) : TrunkLen G s (diskBy 2 2 s) := fun T hT => by
  have hS : MeasurableSet {r : RawChain HField | (∀ n p, r n = some p → p.2 ∈ G) ∧ chainLen 2 s r = ENNReal.ofReal T} := by
    have e : {r : RawChain HField | ∀ n p, r n = some p → p.2 ∈ G} = plainBeads 2 ⁻¹' allIn G := by
      ext r; exact (mem_allIn hG r).symm
    have m1 : MeasurableSet {r : RawChain HField | ∀ n p, r n = some p → p.2 ∈ G} := by
      rw [e]; exact measurable_plainBeads 2 (measurable_allIn hG)
    exact m1.inter (measurable_chainLen s (measurableSet_singleton _))
  have ms : Measurable (RawChain.single : HField → RawChain HField) := measurable_pi_iff.2 fun n => by
    unfold RawChain.single
    by_cases hn : n = 0
    · subst hn; simp only [ite_true]; exact measurable_some.comp (measurable_const.prodMk measurable_id)
    · simp only [hn, ite_false]; exact measurable_const
  unfold diskBy
  refine (ae_map_iff ms.aemeasurable hS).2 ((disk_bead hG h s hT).mono fun k hk => ⟨fun n p hp => ?_, ?_⟩)
  · unfold RawChain.single at hp
    split_ifs at hp with hn
    · obtain rfl := Option.some_injective _ hp
      exact hk.1
  · unfold chainLen
    rw [tsum_eq_single 0 fun n hn => by simp [RawChain.single, hn]]
    simpa [RawChain.single] using hk.2

theorem len_three : ∀ᵐ h ∂D3, ∀ s, len 2 s h < ⊤ := by
  have h := P285.ae_good q3_lengths P291.near_two
  rw [show beadWeight 2 = 3 by norm_num [beadWeight]] at h
  exact h.mono fun x hx s => (hx s).2

/-- The total area of `D_3` is positive and finite. -/
theorem area_three : ∀ᵐ h ∂D3, 0 < S41.area 2 h univ ∧ S41.area 2 h univ < ⊤ := by
  have hG : MeasurableSet {h : HField | 0 < S01.criticalChaos h univ ∧ S01.criticalChaos h univ < ⊤} := by
    have m : Measurable fun h : HField => S01.criticalChaos h univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_criticalChaos hWin)
    exact (measurableSet_lt measurable_const m).inter (measurableSet_lt m measurable_const)
  simp only [area_two]
  refine (ae_map_iff (aemeasurable_beadOf 2 3) hG).2 ?_
  have hfin : ∀ᵐ ω ∂noise, P283.arM 2 (wedgeDrift 2 3) ω univ < ⊤ := by
    obtain ⟨γ₀, hγ₀, -, hp⟩ := P283.pack P149.local_chaos 1
    have hlt := hγ₀.2
    obtain ⟨u, -, hu, hul⟩ := exists_seq_strictMono_tendsto' hlt
    have hw : wedgeDrift 2 3 ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num [wedgeDrift]
    obtain ⟨_, _, h⟩ := hp u hu hul (fun _ => wedgeDrift 2 3) _ (fun _ => hw) tendsto_const_nhds
    exact h.mono fun ω hω => by rw [← P283.dA_univ]; exact hω.2.1
  have h1 : ∀ᵐ ω ∂noise, 0 < S01.criticalChaos (beadShape 2 3 ω) univ ∧ S01.criticalChaos (beadShape 2 3 ω) univ < ⊤ := by
    filter_upwards [hfin, P283.hl_chart, ag_shape 3] with ω h1 h2 h3
    have key : ∀ {W : Window} (k : Fld W), S01.criticalChaos k univ = S01.criticalChaos k (points W) := fun {W} k => by
      refine le_antisymm ?_ (measure_mono (subset_univ _))
      rw [← union_compl_self (points W)]
      refine (measure_union_le _ _).trans ?_
      rw [(P53.criticalChaos_localMeasure k).1, add_zero]
    refine ⟨?_, ?_⟩
    · rw [key]
      exact h3.2.1.2.2 _ hWin.isOpen Subset.rfl ⟨Complex.I, show 0 < Complex.I.im by simp⟩
    · have h4 : chg 2 quantumStrip Complex.exp (beadShape 2 3 ω) = P283.st (wedgeDrift 2 3) ω := by
        rw [P283.beadShape_eq]; exact h2 _ _
      have h5 : S01.criticalChaos (P283.st (wedgeDrift 2 3) ω) univ = S01.criticalChaos (beadShape 2 3 ω) univ := by
        rw [key, key, ← h4, ← P90.image_exp]
        exact (ag_chart S06O2.conf_exp h3).2 _ Subset.rfl quantumStrip.isOpen.measurableSet
      rw [← h5]
      have h6 : P283.arM 2 (wedgeDrift 2 3) ω = S01.criticalChaos (P283.st (wedgeDrift 2 3) ω) := by
        unfold P283.arM S04.stripArea; rw [ite_eq_left rfl]
      rw [← h6]; exact h1
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := noise) (ν := S41.heightLaw (wedgeDrift 2 3))).ae
    (h1.and ((P291.ae_shift 3).and (ag_shape 3)))] with q hq
  have h2 := hq.2.1 q.2
  show 0 < S01.criticalChaos (beadOf 2 (wedgeDrift 2 3) 2 (q.1, q.2)) univ ∧ S01.criticalChaos (beadOf 2 (wedgeDrift 2 3) 2 (q.1, q.2)) univ < ⊤
  rw [h2, chaos_shift hq.2.2]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hq.1.1.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq.1.2⟩

/-- **Q9, equal lengths** along the line, and all pieces. -/
theorem Q9_match_of (h1 : CriticalFK.S41.Q9_first) (h2 : CriticalFK.S41.Q9_reflect) : CriticalFK.S41.Q9_match := by
  obtain ⟨G, hG, a2, a3⟩ := exists_inv_both
  have hQ := P289.Q5_geometry_of
  have F0 : Force 0 := Or.inl rfl
  have F1 : Force (-1) := Or.inr rfl
  intro t
  cases t
  · have hP : IsProbabilityMeasure (lineTouching .left) := hQ.2.2.2 _ _ F1 F0
    have hm := line_miss (l := -1) (r := 0) (by norm_num) (by norm_num)
    exact match_of (W := 3) (μ := lineTouching .left) hG (h2 h1) (trunk_one q3_chain hG a3 .right) (trunk_disk hG a2 .left) len_three area_three
      ((hQ.1 _ _ F1 F0).mono fun c hc => hc.2) hm.1 hm.2
  · have hP : IsProbabilityMeasure (lineTouching .right) := hQ.2.2.2 _ _ F0 F1
    have hm := line_miss (l := 0) (r := -1) (by norm_num) (by norm_num)
    exact match_of (W := 3) (μ := lineTouching .right) hG h1 (trunk_disk hG a2 .right) (trunk_one q3_chain hG a3 .left) len_three area_three
      ((hQ.1 _ _ F0 F1).mono fun c hc => hc.2) hm.1 hm.2

end CriticalFK.P434
