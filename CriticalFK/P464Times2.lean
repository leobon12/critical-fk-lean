import CriticalFK.P464Atoms
import CriticalFK.P464Local

/-! P464, `Q13_grid`, 36: **the times as Borel functions of the record** (`exists_grid`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open S44
open S07 (SignedRecord signedPast)

variable {x y : ℂ} {c : ℝ}

/-- An event of the past, read at rational times. -/
def evP (t : ℝ≥0) (e : SignedRecord) (q : ℕ) : ℂ := e.geometry.full (min (S05.rationalTime q) t)

theorem evP_past (t : ℝ≥0) : Measurable[signedPast t] (evP t) := by
  have h : Measurable fun p : ℝ≥0 → ℂ × S10.Layer => fun q : ℕ => (p (S05.rationalTime q)).1 :=
    measurable_pi_iff.2 fun q => measurable_fst.comp (measurable_pi_apply _)
  exact h.comp (comap_measurable (fun e : SignedRecord => fun s : ℝ≥0 => (e.geometry.full (min s t), e.revealed (min s t))))

theorem evP_meas (t : ℝ≥0) : Measurable (evP t) :=
  measurable_pi_iff.2 fun _ => (P106.measurable_full _).comp (measurable_fst.comp (comap_measurable fun e : SignedRecord => (e.geometry, e.revealed)))

/-- **A time whose events are events of the past is a Borel function of the record.** -/
theorem rec_time {T : Fld dWin → ℝ≥0} (H : ∀ t, ∃ C : Set (ℕ → ℂ), MeasurableSet C ∧
    ∀ᵐ J ∂levelLaw c, T J ≤ t ↔ evP t (signedExploration c x y J) ∈ C) :
    ∃ τ : SignedRecord → ℝ≥0, Measurable τ ∧ ∀ᵐ J ∂levelLaw c, τ (signedExploration c x y J) = T J := by
  choose C hC e using H
  let E : ℕ → Set SignedRecord := fun q => evP (S05.rationalTime q) ⁻¹' C (S05.rationalTime q)
  have hE : ∀ q, MeasurableSet (E q) := fun q => evP_meas _ (hC _)
  refine ⟨fun r => (⨅ q : ℕ, if r ∈ E q then (S05.rationalTime q : ℝ≥0∞) else ⊤).toNNReal, ?_, ?_⟩
  · refine ENNReal.measurable_toNNReal.comp ?_
    exact Measurable.iInf fun q => Measurable.ite (hE q) measurable_const measurable_const
  · filter_upwards [ae_all_iff.2 fun q => e (S05.rationalTime q)] with J e1
    set r := signedExploration c x y J
    have h : (⨅ q : ℕ, if r ∈ E q then (S05.rationalTime q : ℝ≥0∞) else ⊤) = (T J : ℝ≥0∞) := by
      refine le_antisymm (le_of_forall_gt fun b hb => ?_) (le_iInf fun q => ?_)
      · obtain ⟨u, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
        obtain ⟨t, ⟨h3, h4⟩, q, rfl⟩ := rat_dense.inter_open_nonempty (Ioo (T J) u) isOpen_Ioo
          (nonempty_Ioo.2 (ENNReal.coe_lt_coe.1 h1))
        refine (iInf_le _ q).trans_lt ?_
        rw [ite_eq_left (show r ∈ E q from (e1 q).1 h3.le)]
        exact (ENNReal.coe_lt_coe.2 h4).trans h2
      · split_ifs with hq
        · exact ENNReal.coe_le_coe.2 ((e1 q).2 hq)
        · exact le_top
    show (⨅ q : ℕ, if r ∈ E q then (S05.rationalTime q : ℝ≥0∞) else ⊤).toNNReal = T J
    rw [h, ENNReal.toNNReal_coe]

/-- The time of the capacity `s`, for the field in the disk. -/
def zJ (c : ℝ) (x y : ℂ) (s : ℝ≥0) (J : Fld dWin) : ℝ≥0 := zet (chordField c x y J) (S44.crit (chordField c x y J)) s

section
variable (h1 : Q13_transport) (hC : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_dense) (hU : S43.U6_1a) (hd : GoodMarks x y)
include h1 hd

theorem ae_chord {P : HField → Prop} (H : ∀ᵐ h ∂zeroLaw, P h) : ∀ᵐ J ∂levelLaw c, P (chordField c x y J) := by
  obtain ⟨m, e⟩ := h1.2.1 c x y hd
  have H : ∀ᵐ h ∂gffLaw hWin (fun _ => 0), P h := H
  rw [← e] at H
  exact ae_of_ae_map m.aemeasurable H

include hC h2 h3 h4 hU

/-- `{zJ s ≤ t}` is an event of the path up to `t`. -/
theorem zJ_event (s t : ℝ≥0) : ∃ C : Set (ℕ → ℂ), MeasurableSet C ∧
    ∀ᵐ J ∂levelLaw c, zJ c x y s J ≤ t ↔ evP t (signedExploration c x y J) ∈ C := by
  have hP := level_prob (c := c)
  have i1 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have hS := ae_chord (c := c) h1 hd (ae_Sd hC h2 h3 h4)
  have hN := ae_chord (c := c) h1 hd (ae_nb hU hC h2 h3 h4 s)
  obtain ⟨C, hCm, hCe⟩ := P465.determined (P := levelLaw c) (Y := fun J => evP t (signedExploration c x y J)) ((evP_meas t).comp (meas_F h1))
    (X := fun J => chordField c x y J ∈ capEv s t) hS (fun J J' S S' k => by
      refine propext ?_
      rw [capEv_iff S, capEv_iff S']
      refine S.cap_iff S' (fun r hr => ?_) s
      have hc : ∀ J : Fld dWin, Continuous fun r => (signedExploration c x y J).geometry.full (min r t) := fun J =>
        (steady_signed c x y J).1.comp (continuous_id.min continuous_const)
      have := congrFun (Continuous.ext_on rat_dense (hc J) (hc J') (by rintro _ ⟨q, rfl⟩; exact congrFun k q)) r
      simp only [min_eq_left hr, geometry_eq c x y _ hd] at this
      exact this) (B := {True}) (by
      have : (fun J => chordField c x y J ∈ capEv s t) ⁻¹' {True} = chordField c x y ⁻¹' capEv s t := by ext J; simp
      rw [this]; exact (h1.2.1 c x y hd).1 (capEv_meas hC h2 s t))
  refine ⟨C, hCm, ?_⟩
  filter_upwards [hCe, hS, hN] with J a S N
  rw [← a, mem_singleton_iff, eq_iff_iff, iff_true, capEv_iff S]
  exact S.zet_le N

/-- **The grid.** -/
theorem exists_grid : ∃ ς : ℝ≥0 → SignedRecord → ℝ≥0, (∀ s, Measurable (ς s)) ∧
    ∀ᵐ J ∂levelLaw c, ∀ s, ς s (signedExploration c x y J) = zJ c x y s J := by
  choose τ hτ e using fun q : ℕ => rec_time (c := c) (x := x) (y := y) fun t => zJ_event h1 hC h2 h3 h4 hU hd (S05.rationalTime q) t
  refine ⟨fun s r => (⨅ q : ℕ, if s < S05.rationalTime q then (τ q r : ℝ≥0∞) else ⊤).toNNReal, fun s => ?_, ?_⟩
  · refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun q => ?_)
    by_cases h : s < S05.rationalTime q
    · simp only [h, ite_true]; exact (hτ q).coe_nnreal_ennreal
    · simp only [h, ite_false]; exact measurable_const
  · filter_upwards [ae_all_iff.2 e, ae_chord (c := c) h1 hd (ae_Sd hC h2 h3 h4)] with J e S s
    set r := signedExploration c x y J
    have h : (⨅ q : ℕ, if s < S05.rationalTime q then (τ q r : ℝ≥0∞) else ⊤) = (zJ c x y s J : ℝ≥0∞) := by
      refine le_antisymm (le_of_forall_gt fun b hb => ?_) (le_iInf fun q => ?_)
      · obtain ⟨u, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
        have h3 : ∀ᶠ v in 𝓝[≥] s, zJ c x y v J < u := (S.zet_right s).eventually (gt_mem_nhds (ENNReal.coe_lt_coe.1 h1))
        obtain ⟨v, hv, h4⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (show s < s + 1 from lt_add_one s)).1 h3
        obtain ⟨t, ⟨h5, h6⟩, q, rfl⟩ := rat_dense.inter_open_nonempty (Ioo s v) isOpen_Ioo (nonempty_Ioo.2 hv)
        refine (iInf_le _ q).trans_lt ?_
        rw [ite_eq_left h5, e]
        exact (ENNReal.coe_lt_coe.2 (h4 ⟨h5.le, h6⟩)).trans h2
      · split_ifs with hq
        · rw [e]; exact ENNReal.coe_le_coe.2 (S.zet_mono hq).le
        · exact le_top
    show (⨅ q : ℕ, if s < S05.rationalTime q then (τ q r : ℝ≥0∞) else ⊤).toNNReal = zJ c x y s J
    rw [h, ENNReal.toNNReal_coe]

end
end CriticalFK.P464
