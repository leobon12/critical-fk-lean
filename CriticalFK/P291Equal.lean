import CriticalFK.P291Time
import CriticalFK.P291Law
import CriticalFK.P291Sep

/-! P291, part 9: the two length measures on the curve are equal. If the totals of the two sides agree for the field `h + φ`, for all
potentials `φ` of the countable family `fam`, then the integrals of `e^φ` along the curve agree, hence the measures. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41 MoT.S13V

/-! ## The same pieces for another field -/

/-- The same list of pieces, with the field `h'`. -/
def re (h' : HField) (e : CutData) : CutData :=
  ⟨e.idx, e.piece, fun m => (e.out m).map fun q => (q.1, chg 2 hWin (localCoord (e.piece m).F) h')⟩

variable {p : Cut} {s : Side} {e : CutData}

theorem re_some (h' : HField) (e : CutData) (m : ℕ) : ((re h' e).out m).isSome = (e.out m).isSome := by simp [re]

theorem re_lab (h' : HField) (e : CutData) (m : ℕ) : lab (re h' e).out m = lab e.out m := by
  unfold lab re; simp only [Option.map_map]; rfl

theorem re_field (h' : HField) {m : ℕ} (hm : (e.out m).isSome) : fieldAt (re h' e).out m = chg 2 hWin (localCoord (e.piece m).F) h' := by
  obtain ⟨⟨l, g⟩, hl⟩ := Option.isSome_iff_exists.1 hm
  have : (re h' e).out m = some (l, chg 2 hWin (localCoord (e.piece m).F) h') := by simp [re, hl]
  exact fieldAt_eq this

theorem lab_raw (p p' : Cut) (n : ℕ) : lab p.raw n = lab p'.raw n := by
  unfold lab Cut.raw RawChain.single; split_ifs <;> rfl

theorem re_of (h' : HField) (h : e.Of 2 half (walls (sideOf s)) p.raw) : (re h' e).Of 2 half (walls (sideOf s)) (Cut.raw (h', p.2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun m l' g hg => ?_, fun m m' hm hm' => ?_, fun i l h c hi q hq => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨q, hq, e1⟩ := Option.map_eq_some_iff.1 (show (e.out m).map (fun q => (q.1, chg 2 hWin (localCoord (e.piece m).F) h')) = some (l', g) from hg)
    obtain ⟨l, h0, c, e2, e3, -⟩ := h1 m q.1 q.2 hq
    obtain ⟨i0, -, -, rfl⟩ := raw_some e2
    refine ⟨0, h', fun _ => p.2, ?_, e3, ?_⟩
    · show Cut.raw (h', p.2) (e.idx m) = _
      rw [i0]; exact raw_zero _
    · exact (congrArg Prod.snd e1).symm
  · rw [re_some] at hm hm'; exact h2 m m' hm hm'
  · obtain ⟨rfl, -, -, rfl⟩ := raw_some hi
    obtain ⟨m, k1, k2, k3⟩ := h3 0 0 p.1 _ (raw_zero p) q hq
    exact ⟨m, by rw [re_some]; exact k1, k2, k3⟩
  · rw [re_some] at hm hm'
    rw [re_lab, re_lab, lab_raw (h', p.2) p, lab_raw (h', p.2) p]
    exact h4 m m' hm hm'

theorem re_cut (h' : HField) {d : Side → CutData} (h : S41.IsCut 2 p.raw d) : S41.IsCut 2 (Cut.raw (h', p.2)) fun s => re h' (d s) :=
  fun s => re_of h' (h s)

/-! ## The integral along the curve -/

theorem measurable_value : Measurable (value : Sph → ℂ) := by
  refine measurable_of_continuousOn_compl_singleton pole ?_
  intro q hq
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
  exact (value_cont z).continuousWithinAt

theorem measurable_cv (c : Curve) : Measurable (cv c) := measurable_value.comp (Lib.N17_2Window.continuous_run c).measurable

/-- **The total length for `h + φ`** is the integral of `e^φ` along the curve. -/
theorem total_shift (hL : Lst p s e) (hN : ∀ m, (e.out m).isSome → CG {0}ᶜ (fieldAt e.out m)) {u : ℂ → ℝ} (hu : Continuous u) :
    chainLen 2 s.opp (re (p.1 + regular hWin u) e).out = ∫⁻ t, ENNReal.ofReal (Real.exp (u (cv p.2 t))) ∂tm e s := by
  have hg : Measurable fun t => ENNReal.ofReal (Real.exp (u (cv p.2 t))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hu.measurable.comp (measurable_cv p.2)))
  unfold tm chainLen
  rw [lintegral_sum_measure]
  refine tsum_congr fun m => ?_
  by_cases hm : (e.out m).isSome
  · have h1 := shift_rule hL.good (hL.piece m hm) (h := p.1) (by rw [← hL.fld m hm]; exact hN m hm) hu
    rw [ite_eq_left hm]
    unfold tb
    rw [lintegral_map' hg.aemeasurable (hL.aem hm), hL.fld m hm, ← h1, ← re_field _ hm]
    obtain ⟨⟨l, g⟩, hl⟩ := Option.isSome_iff_exists.1 (show ((re (p.1 + regular hWin u) e).out m).isSome by rw [re_some]; exact hm)
    rw [fieldAt_eq hl, hl]; rfl
  · rw [ite_eq_right hm, lintegral_zero_measure]
    simp [re, Option.not_isSome_iff_eq_none.1 hm]

/-- **Equal integrals give equal measures.** -/
theorem time_eq {μ ν : Measure ℝ} {c : Curve} (hc : Good c) (h1 : μ (Ioo 0 1)ᶜ = 0) (h2 : ν (Ioo 0 1)ᶜ = 0) (f1 : μ univ < ⊤) (f2 : ν univ < ⊤)
    (h : ∀ ρ ∈ fam, ∫⁻ t, ENNReal.ofReal (Real.exp (pote ρ (cv c t))) ∂μ = ∫⁻ t, ENNReal.ofReal (Real.exp (pote ρ (cv c t))) ∂ν) : μ = ν := by
  have r1 : μ.restrict (Ioo 0 1) = μ := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h1)
  have r2 : ν.restrict (Ioo 0 1) = ν := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h2)
  have fin : ∀ κ : Measure ℝ, κ univ < ⊤ → IsFiniteMeasure (κ.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ)) := fun κ hκ =>
    ⟨by rw [comap_subtype_coe_apply measurableSet_Ioo]; exact (measure_mono (subset_univ _)).trans_lt hκ⟩
  have := fin μ f1
  have := fin ν f2
  have e : ∀ (κ : Measure ℝ) (g : ℝ → ℝ≥0∞), ∫⁻ x : Ioo (0 : ℝ) 1, g x ∂κ.comap (↑) = ∫⁻ t in Ioo 0 1, g t ∂κ := fun κ g =>
    lintegral_subtype_comap measurableSet_Ioo g
  have : PolishSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  have key : μ.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) = ν.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) := by
    refine ext_exp (f := fun t : Ioo (0 : ℝ) 1 => cv c t) (continuousOn_iff_continuous_domRestrict.1 (cv_cont hc))
      (fun t t' h => Subtype.ext (cv_inj hc t.2 t'.2 h)) (fun t => cv_im hc t.2) fun ρ hρ => ?_
    rw [e μ fun t => ENNReal.ofReal (Real.exp (pote ρ (cv c t))), e ν fun t => ENNReal.ofReal (Real.exp (pote ρ (cv c t))), r1, r2]
    exact h ρ hρ
  rw [← r1, ← r2, ← map_comap_subtype_coe measurableSet_Ioo, ← map_comap_subtype_coe measurableSet_Ioo, key]

variable {G : Set HField}

/-- **The seam.** The totals agree for the field and for the field plus every potential of the family: the lengths on the two sides of
every arc agree. -/
theorem seam_ok (hG : Inv G) (hc : Good p.2) (h0 : volume p.2.realTrace = 0) (h1 : Even G p)
    (h2 : ∀ ρ ∈ fam, Even G (p.1 + regular hWin (pote ρ), p.2)) {d : Side → CutData} (hd : S41.IsCut 2 p.raw d) :
    SeamMatched 2 (d .left) .right (d .right) .left := by
  have hl : ∀ s, Lst p s (d s) := fun s => lst hc h0 (hd s)
  obtain ⟨k1, k2, k3⟩ := h1 d hd
  have hN : ∀ s m, ((d s).out m).isSome → Nice (fieldAt (d s).out m) := fun s m hm => by
    obtain ⟨l, e⟩ := some_eq hm
    exact hG.nice _ (k1 s m _ e)
  have f1 : tm (d .left) .left univ < ⊤ := by rw [(hl .left).tm_univ]; exact k3
  have f2 : tm (d .right) .right univ < ⊤ := by rw [(hl .right).tm_univ]; exact k2 ▸ k3
  refine seam_of hl (time_eq hc (hl .left).tm_out (hl .right).tm_out f1 f2 fun ρ hρ => ?_) f1 fun m hm O hO hOn hO0 => ?_
  · obtain ⟨-, k4, -⟩ := h2 ρ hρ _ (re_cut (p.1 + regular hWin (pote ρ)) hd)
    have e1 := total_shift (hl .left) (fun m hm => (hN .left m hm).cg) (pote_cont ρ)
    have e2 := total_shift (hl .right) (fun m hm => (hN .right m hm).cg) (pote_cont ρ)
    exact e1.symm.trans (k4.trans e2)
  · exact bank_full (hN .left m hm) .right hO hOn hO0

end CriticalFK.P291
