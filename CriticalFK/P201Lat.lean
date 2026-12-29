import CriticalFK.P25List
import IGBlueprint.Lib.N78_MbgTop
import IGBlueprint.Lib.N7_4FinYCD
import MoT.S12GB

/-! P201: the contacts of a level line (κ = 4) with the real line: after a contact which ends an
excursion there are further contacts at once. This is `N78_Mbg.ae_soon`, `ae_lat` for `k = 4`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P201

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.StageMarkov
  IGBlueprint.Lib.N15_3Meet IGBlueprint.Lib.N15_3H IGBlueprint.Lib.N15_3Ret
open IGBlueprint.Lib.N79_1Cov (isClosed_beyond mem_beyond)
open IGBlueprint.Lib.N78_Mbg CriticalFK.P25

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem ae_soon4 {k a b g : ℝ} (hk4 : k = 4) (hk : ordinary k) (ha : -2 < a) (hb : -2 < b) (hba : b < avoid k) (hg0 : 0 < g) :
    ∀ᵐ c ∂adjLaw k a b, Soon g c := by
  let w : Word := Word.adjacent a b
  have hw : w.ordered := ordered_adj a b
  let w₂ : Word := N15_3.insR w 1 g
  have h1len : 1 ≤ w.right.length := le_rfl
  have hlo : ∀ i : Fin w.right.length, (i : ℕ) < 1 → w.xR i ≤ g := fun i hi => by
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 hi)
    subst hi0
    show (0 : ℝ) ≤ g; exact hg0.le
  have hhi : ∀ i : Fin w.right.length, 1 ≤ (i : ℕ) → g ≤ w.xR i := fun i hi => by
    have := i.2; change (i : ℕ) < 1 at this; omega
  have hw₂ : w₂.ordered := N15_3.ordered_insR hw h1len hg0.le hlo hhi
  have hch : chordal k w₂ = adjLaw k a b := N15_3.chordal_insR hk.1 hw h1len hg0.le hlo hhi
  rw [← hch]
  obtain ⟨e, X, hR, -, -⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw₂)
  have hpm : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hR.1
  rw [N6_3.chordal_eq_raw hk.1 hw₂ hR,
    ae_map_iff hpm.aemeasurable (measurableSet_soon g)]
  have hsim : ∀ᵐ ω ∂e.law, (Curve.ofRaw (PathMeasurable.raw (X ω))).Simple := by
    have h1 := IGBlueprint.R11w.Redrawn.ae_chord_up (k := k) (w := w) hk (N7_1.legal_adj ha hb)
    rw [show chordal k w = chordal k w₂ from hch.symm, N6_3.chordal_eq_raw hk.1 hw₂ hR] at h1
    exact (ae_of_ae_map hpm.aemeasurable h1).mono fun _ h => h.1
  obtain ⟨hXm, ⟨F, Bm, hEv⟩, hae⟩ := hR
  have := hEv.1
  -- Drop the passive mark at `1` to get a two-seed evolution with the same driver `W`
  have hlenR : w.right.length + 1 = w₂.right.length := N15_3.len_insR h1len g
  let eL : Fin 1 ↪o Fin w₂.left.length := OrderIso.refl _ |>.toOrderEmbedding
  let eR : Fin 1 ↪o Fin w₂.right.length := N15_3.skip 1 hlenR
  have hEv2 : InteractingSLE.IsIntegratedSLEEvolution k
      InteractingSLE.LP.twoSeedXL InteractingSLE.LP.twoSeedXR (fun _ => a) (fun _ => b)
      e.law F (fun t ω => (X ω).W t)
      (fun i t ω => (X ω).toDrive.left w₂ (eL i) t)
      (fun j t ω => (X ω).toDrive.right w₂ (eR j) t) Bm (fun ω => (X ω).life) := by
    refine N1_1.evo_congr (xL' := InteractingSLE.LP.twoSeedXL) (xR' := InteractingSLE.LP.twoSeedXR)
      (ρL' := fun _ => a) (ρR' := fun _ => b) ?_ ?_ ?_ ?_ (hEv.2.compEmb eL eR ?_ ?_)
    · funext i; fin_cases i; rfl
    · funext j; fin_cases j; rfl
    · funext i; fin_cases i; rfl
    · funext j; fin_cases j; rfl
    · intro i hi; exact absurd ⟨i, rfl⟩ hi
    · intro j hj
      have hj1 := N15_3.range_skip h1len g j hj
      have hje : j = ⟨1, by rw [← hlenR]; omega⟩ := Fin.ext hj1
      show (w₂.right.get j).2 = 0
      rw [hje, N15_3.get_insR_self h1len]
  have hlife : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ :=
    InteractingSLE.Sec2.Assembly2.ae_lifetime_eq_top_twoSeed hk.1 hEv2 ha hb
  have hswal : ∀ᵐ ω ∂e.law, ∃ T : ℝ≥0,
      InteractingSLE.ZhanGT4.IsSwallowedBy (fun s => (X ω).W s.toNNReal) g T := by
    filter_upwards [InteractingSLE.RLCJ.ae_swallowed_twoSeed hk.1 ha hb hba hEv2] with ω h
    exact h g hg0
  have hinj : ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} :=
    by subst hk4; exact N2_8Four.injAtFour w₂ e X ⟨hXm, ⟨F, Bm, hEv⟩, hae⟩
  let j0 : Fin w₂.right.length := ⟨1, by rw [← hlenR]; omega⟩
  have hj0 : w₂.xR j0 = g := N15_3.xR_ins_self h1len g
  -- Collect good pathwise swallow & meet data
  have hgood : ∀ᵐ ω ∂e.law, ∃ t0 : ℝ≥0, 0 < t0 ∧ (X ω).toDrive.swallows g t0 ∧
      meetT w₂ j0 X ω = t0 ∧ ((X ω).reword w₂ t0).cum .right 0 < avoid k ∧
      (X ω).generated ∧ (X ω).toDrive.frozen w₂ ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ ∧
      Function.Injective (X ω).η := by
    filter_upwards [hae, hEv.2.2.2.2.2, hlife, hswal, hinj] with ω hfg hp hl ⟨T, hT⟩ hi
    obtain ⟨hfr, hg⟩ := hfg
    have hW : Continuous (X ω).W := hfr.1
    have hWc : Continuous fun s : ℝ => (X ω).W s.toNNReal := hW.comp continuous_real_toNNReal
    have hW0 : (fun s : ℝ => (X ω).W s.toNNReal) 0 = 0 := by
      show (X ω).W (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero]
      exact hp.1
    obtain ⟨σ, ⟨hσ0, _⟩, hσ⟩ :=
      InteractingSLE.exists_realSwallowAt hWc hW0 hg0 T.2 hT
    set t0 : ℝ≥0 := σ.toNNReal
    have ht0_coe : (t0 : ℝ) = σ := Real.coe_toNNReal _ hσ0.le
    have ht0_pos : 0 < t0 := by rw [← NNReal.coe_pos, ht0_coe]; exact hσ0
    have ht0_lt : (t0 : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
    have hsw : (X ω).toDrive.swallows g t0 := by
      refine ⟨ht0_pos.ne', ht0_lt.le, ?_, ?_⟩
      · intro hex; exact hσ.2.2 (ht0_coe ▸ hex)
      · intro v hv
        exact hσ.2.1 v ⟨v.2, by rw [← ht0_coe]; exact hv⟩
    obtain ⟨hc0, hb0⟩ := contact_at hp hW (hfr.2.1 .right j0) (by rw [hj0]; exact hg0)
      ht0_lt (by rw [hj0]; exact hsw)
    have hmeet : meetT w₂ j0 X ω = t0 := firstMeet_eq ht0_lt hc0.le hb0
    have hR0 : ∀ j, (X ω).W t0 ≤ (X ω).toDrive.right w₂ j t0 := fun j =>
      hp.2.2.2.2.2.2.2.2.1 t0 ht0_lt j
    have hmono : Monotone fun j => (X ω).toDrive.right w₂ j t0 :=
      hp.2.2.2.2.2.2.2.2.2.1 t0 ht0_lt
    have hcum_r : ((X ω).reword w₂ t0).cum .right 0 = b := by
      rw [N15_3.cum_reword_right (X ω) w₂ t0 hR0 0]
      have hc0_r : (X ω).toDrive.right w₂ j0 t0 = (X ω).W t0 := hc0
      have h0eq : (X ω).toDrive.right w₂ ⟨0, by rw [← hlenR]; omega⟩ t0 = (X ω).W t0 := by
        have h1 := hR0 ⟨0, by rw [← hlenR]; omega⟩
        have h2 := hmono (show (⟨0, by rw [← hlenR]; omega⟩ : Fin w₂.right.length) ≤ j0 from by
          simp [j0])
        linarith [hc0_r]
      have hlen2 : w₂.right.length = 2 := by rw [← hlenR]; rfl
      rw [← Fin.sum_congr' (fun j => if (X ω).toDrive.right w₂ j t0 - (X ω).W t0 ≤ 0 then w₂.ρR j else 0) hlen2.symm,
        Fin.sum_univ_two]
      have hρ0 : w₂.ρR (Fin.cast hlen2.symm 0) = b := rfl
      have hρ1 : w₂.ρR (Fin.cast hlen2.symm 1) = 0 := rfl
      have hc0' : (X ω).toDrive.right w₂ (Fin.cast hlen2.symm 0) t0 - (X ω).W t0 = 0 := by
        change (X ω).toDrive.right w₂ ⟨0, _⟩ t0 - (X ω).W t0 = 0
        rw [h0eq, sub_self]
      have hc1' : (X ω).toDrive.right w₂ (Fin.cast hlen2.symm 1) t0 - (X ω).W t0 = 0 := by
        change (X ω).toDrive.right w₂ j0 t0 - (X ω).W t0 = 0
        rw [hc0_r, sub_self]
      rw [hc0', hc1', ite_eq_left le_rfl, ite_eq_left le_rfl, hρ0, hρ1, add_zero]
    have hinj' : Function.Injective (X ω).η := fun u v huv =>
      hi (show (u : ℝ≥0∞) ≤ (X ω).life by rw [hl]; exact le_top)
        (show (v : ℝ≥0∞) ≤ (X ω).life by rw [hl]; exact le_top) huv
    exact ⟨t0, ht0_pos, hsw, hmeet, hcum_r.symm ▸ hba, hg, hfr, hp.1, hl, hinj'⟩
  have hM := ae_rpath_meet hk.1 ⟨hXm, ⟨F, Bm, hEv⟩, hae⟩ j0 (fun w' => w'.cum .right 0 < avoid k)
    N15_5.measurableSet_early_right
    (fun w' hw' hq => N6_2Germ.n6_2_full k w' .right hk hw' hq)
    (by
      filter_upwards [hgood] with ω h t0 ht0 _ _
      obtain ⟨t1, -, -, hmeet, hq, -⟩ := h
      have : t1 = t0 := by exact_mod_cast hmeet.symm.trans ht0
      rw [← this]
      exact hq)
  filter_upwards [hgood, hM, hsim] with ω h hm hs
  obtain ⟨t0, ht0, hsw, hmeet, -, hg, hfr, hw0, hl, hinj'⟩ := h
  have hlt : (t0 : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨T, hT, y, hy, e, hb1, hb2⟩ := first_accum hfr.1 hfr.2.1 hw0 hg hl hinj' hg0 ht0 hsw (hm t0 hmeet ht0 hlt)
  exact soon_of hs hg0 hT hy e hb1 hb2

theorem ae_latR {a b : ℝ} (ha : -2 < a) (hb : -2 < b) : ∀ᵐ c ∂ln a b, Lat c := by
  have hl := N7_1.legal_adj ha hb
  by_cases h : b < avoid 4
  · have h1 : ∀ᵐ c ∂ln a b, ∀ g : ℚ, (0:ℝ) < g → Soon g c := by
      refine ae_all_iff.2 fun g => ?_
      by_cases hg : (0:ℝ) < g
      · exact (ae_soon4 rfl ord4 ha hb h hg).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hg
    filter_upwards [h1, IGBlueprint.R11w.Redrawn.ae_chord_up ord4 hl] with c h2 h3 using lat_of ⟨h3.1, h3.2.1⟩ h2
  · have h1 := N5_1Full.n5_1_full 4 (.adjacent a b) .right (Ioi 0) b ord4 (N5_2.ready_of_legal hl)
      ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => by simpa [Side.ray, Side.sign] using hx,
        fun x _ => N3_2.cum_adjacent_side _ _ _ (abs_nonneg x)⟩ (not_lt.1 h)
    filter_upwards [h1] with c h2 T hT x hx e
    exact absurd hx (disjoint_left.1 h2 (show realPt x ∈ c.trace from ⟨T, Ioo_subset_Icc_self hT, e⟩))

/-- **The line and its mirror image.** -/
theorem ae_lat4 {l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂ln l r, Lat c ∧ Lat (c.map mirror) := by
  have ho := (N7_1.legal_adj hl hr).1
  have h2 := ae_latR hr hl
  unfold ln at h2
  rw [← N15_2Fill.swap_adjacent, ← N16_1Fin.chordal_mirror ord4.1 ho] at h2
  exact (ae_latR hl hr).and
    (ae_of_ae_map (N61_1.measurable_cmap N3_2.continuous_mirror).aemeasurable h2)

end CriticalFK.P201
