import CriticalFK.P464Times2
import CriticalFK.P464Gen

/-! P464, `Q13_grid`, 37: **the theorem**. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open S05 S44
open S07 (geometricMarks SignedRecord signedPast signedStopPast)

variable {x y : ℂ} {c : ℝ}

theorem fst_shift {S : Fld dWin → ℝ≥0} {Z : ℕ → Fld dWin → ℝ≥0} {J : Fld dWin} (h : ¬ S J < Z 0 J) :
    fst' S Z J = fst' S (fun k => Z (k + 1)) J := by
  by_cases hx : ∃ k, S J < Z (k + 1) J
  · have e1 := fst_on (S := S) (Z := fun k => Z (k + 1)) (Nat.find_spec hx) fun j hj => Nat.find_min hx hj
    rw [e1]
    refine fst_on (Nat.find_spec hx) fun j hj => ?_
    rcases j with _ | j
    · exact h
    · exact Nat.find_min hx (Nat.lt_of_succ_lt_succ hj)
  · unfold fst'
    rw [dite_eq_right hx, dite_eq_right]
    rintro ⟨_ | k, hk⟩
    · exact h hk
    · exact hx ⟨k, hk⟩

/-- **`Q13_grid`.** -/
theorem Q13_grid_of (h1 : CriticalFK.S44.Q13_transport) (hC : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_trunk)
    (h3 : CriticalFK.S44.Q13_loops) (h4 : CriticalFK.S44.Q13_dense) (hU : CriticalFK.S43.U6_1a) : CriticalFK.S44.Q13_grid := by
  intro c x y hg
  have := level_prob (c := c)
  have hF : Measurable (signedExploration c x y) := meas_F h1
  obtain ⟨ς, hm, he⟩ := exists_grid (c := c) h1 hC h2 h3 h4 hU hg
  have hS := ae_chord (c := c) h1 hg (ae_Sd hC h2 h3 h4)
  have hstop : ∀ s, AEStop c x y (ς s) := fun s => ⟨hm s, fun t => by
    obtain ⟨C, hCm, e⟩ := zJ_event (c := c) h1 hC h2 h3 h4 hU hg s t
    refine ⟨evP t ⁻¹' C, evP_past t hCm, ?_⟩
    filter_upwards [e, he] with J e he
    rw [he]; exact e⟩
  have hgeo : ∀ J, (signedExploration c x y J).geometry = S44.crit (chordField c x y J) := fun J => geometry_eq c x y J hg
  have hz : ∀ᵐ J ∂levelLaw c, ∀ s, ZeroGap (signedExploration c x y J).geometry (ς s (signedExploration c x y J)) := by
    filter_upwards [he, hS] with J he S s
    rw [hgeo, he, S.tour.zeroGap_iff]
    exact S.zet_free s
  obtain ⟨a, ha, hgen⟩ := gen_grid
  have hloc : ∀ s, LocalAt c x y (ς s) := fun s => by
    let S : Fld dWin → ℝ≥0 := fun J => ς s (signedExploration c x y J)
    let q : ℝ≥0 → Fld dWin → ℝ≥0 := fun u J => ς (u * a) (signedExploration c x y J)
    let Z : ℕ → ℕ → Fld dWin → ℝ≥0 := fun n k => q ((k : ℝ≥0) / 2 ^ n)
    let Z' : ℕ → ℕ → Fld dWin → ℝ≥0 := fun n k => Z n (k + 1)
    have hSm : Measurable S := (hm s).comp hF
    have h0 : ∀ᵐ J ∂levelLaw c, ZeroGap (signedExploration c x y J).geometry (S J) := hz.mono fun J hJ => hJ s
    have hq : ∀ᵐ J ∂levelLaw c, StrictMono (fun u => q u J) ∧ (∀ u, ContinuousWithinAt (fun u => q u J) (Ici u) u) ∧
        (∀ ε > 0, ∃ u, S J < q u J ∧ q u J < S J + ε) ∧ ¬ S J < q 0 J := by
      filter_upwards [he, hS] with J he D
      have e1 : (fun u => q u J) = fun u => zJ c x y (u * a) J := funext fun u => he _
      have e2 : S J = zJ c x y s J := he _
      have m1 : StrictMono fun u : ℝ≥0 => u * a := fun u v huv => mul_lt_mul_of_pos_right huv ha
      have c1 : ∀ u, ContinuousWithinAt (fun u => zJ c x y (u * a) J) (Ici u) u := fun u =>
        (D.zet_right (u * a)).comp (f := fun u : ℝ≥0 => u * a) (continuous_id.mul continuous_const).continuousWithinAt fun v hv => m1.monotone hv
      refine ⟨e1 ▸ (D.zet_mono.comp m1), e1 ▸ c1, fun ε hε => ?_, ?_⟩
      · have e3 : s / a * a = s := div_mul_cancel₀ _ ha.ne'
        have h3 : ∀ᶠ u in 𝓝[≥] (s / a), zJ c x y (u * a) J < S J + ε := (c1 (s / a)).eventually (gt_mem_nhds (by
          show zJ c x y (s / a * a) J < _
          rw [e3, ← e2]; exact lt_add_of_pos_right _ hε))
        obtain ⟨v, hv, h4⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (show s / a < s / a + 1 from lt_add_one _)).1 h3
        obtain ⟨t, h5, h6⟩ := exists_between (show s / a < v from hv)
        refine ⟨t, ?_, ?_⟩
        · rw [show q t J = _ from congrFun e1 t, e2]
          exact D.zet_mono (by rw [← e3]; exact m1 h5)
        · rw [show q t J = _ from congrFun e1 t]; exact h4 ⟨h5.le, h6⟩
      · rw [show q 0 J = _ from congrFun e1 0, e2, zero_mul]
        exact not_lt.2 (D.zet_mono.monotone zero_le)
    have hsh : ∀ᵐ J ∂levelLaw c, ∀ n, fst' S (Z n) J = fst' S (Z' n) J := by
      filter_upwards [hq] with J hJ n
      exact fst_shift (by show ¬ S J < q (((0 : ℕ) : ℝ≥0) / 2 ^ n) J; rw [Nat.cast_zero, zero_div]; exact hJ.2.2.2)
    have hnear : ∀ᵐ J ∂levelLaw c, Tendsto (fun n => fst' S (Z' n) J) atTop (𝓝[≥] (S J)) := by
      filter_upwards [hq, hsh] with J hJ hs
      exact (fst_near (S := S) (q := q) hJ.1 hJ.2.1 hJ.2.2.1).congr hs
    have hex : ∀ n, ∀ᵐ J ∂levelLaw c, ∃ k, S J < Z' n k J := fun n => by
      filter_upwards [hq] with J hJ
      obtain ⟨u, hu, -⟩ := hJ.2.2.1 1 one_pos
      exact ⟨⌊u * 2 ^ n⌋₊, hu.trans (hJ.1 (by have := lt_up n u; unfold up at this; push_cast; exact this))⟩
    have hl : ∀ n k, Loc c x y (Z' n k) := fun n k =>
      grid_loc h1 hC h2 h3 h4 hU hg (T := ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n * a) (by positivity) (hgen n (k + 1) (Nat.succ_pos k)) ((hm _).comp hF)
        (he.mono fun J hJ => hJ _)
    have hstep := fun (A : Set (Fld dWin)) (hA : MeasurableSet[Pst c x y S] A) (φ : Test dWin) (n : ℕ) =>
      loc_step h1 hg hSm (stp_of (hstop s)) h0 (Z := Z' n) (fun k => (hm _).comp hF) (fun k => stp_of (hstop _))
        (hl n) (fun k => hz.mono fun J hJ => hJ _)
        (fun j k hjk => hq.mono fun J hJ => hJ.1 (by gcongr)) (hex n) hA φ
    refine ⟨?_, fun B hB φ => ?_⟩
    · filter_upwards [ae_reg h1 hg] with J hR
      dsimp only
      rw [rev_eq hg]
      exact ⟨valid_rev hR _, rev_trace, fun n _ => rule_rev hR _ n⟩
    · have hA : MeasurableSet[Pst c x y S] (signedExploration c x y ⁻¹' B) := by rw [pst_eq]; exact ⟨B, hB, rfl⟩
      have hlim : Tendsto (fun n => ∫ h in signedExploration c x y ⁻¹' B, at' c x y φ (fst' S (Z' n)) h ∂levelLaw c) atTop
          (𝓝 (∫ h in signedExploration c x y ⁻¹' B, at' c x y φ S h ∂levelLaw c)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hstep _ hA φ n).1.restrict) (integrable_const _)
          (fun n => ae_restrict_of_ae ((ae_reg h1 hg).mono fun J hJ => at_norm hg hJ φ _)) (ae_restrict_of_ae ?_)
        filter_upwards [ae_reg h1 hg, h0, hnear] with J hR h0 hn
        unfold at'
        simp only [rev_eq hg]
        exact (chr_right hR (c := c) h0 φ).comp hn
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hstep _ hA φ n).2) hlim
  refine ⟨ς, fun s => ⟨hstop s, hloc s⟩, ?_⟩
  filter_upwards [he, hz, hS] with J he hz D
  have e1 : (fun s => ς s (signedExploration c x y J)) = fun s => zJ c x y s J := funext he
  refine ⟨?_, ?_, hz, fun t ht ε hε => ?_⟩
  · show StrictMono fun s => ς s (signedExploration c x y J)
    rw [e1]; exact D.zet_mono
  · show ∀ s, ContinuousWithinAt (fun s => ς s (signedExploration c x y J)) (Ici s) s
    rw [e1]; exact D.zet_right
  · obtain ⟨k1, k2⟩ := ht
    rw [hgeo, D.tour.zeroGap_iff] at k1
    rw [hgeo] at k2
    obtain ⟨s, h5, h6⟩ := D.zet_near k1 k2 hε
    exact ⟨s, by show t < ς s _; rw [he]; exact h5, by show ς s _ < _; rw [he]; exact h6⟩

end CriticalFK.P464
