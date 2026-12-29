import CriticalFK.P464Back
import CriticalFK.P464State
import CriticalFK.P464Stop
import CriticalFK.P465Soft
import CriticalFK.P465Read

/-! P464, `Q13_grid`, 33: **the local set at a generic time of the grid** (`grid_loc`): the record at this time is a function of the splitting, and the field
given the splitting is free in its cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open S44 CriticalFK.P25
open S10 (Layer)

/-- The record at the time `S`. -/
def Rc (c : ℝ) (p q : ℂ) (S : Fld dWin → ℝ≥0) (J : Fld dWin) : ℝ≥0 × (ℝ≥0 → ℂ × Layer) := (S J, stp c p q (S J) J)

variable {p q : ℂ} {c : ℝ} {S : Fld dWin → ℝ≥0}

theorem meas_geo (h1 : Q13_transport) : Measurable fun J => (signedExploration c p q J).geometry :=
  (measurable_fst.comp (comap_measurable fun e : S07.SignedRecord => (e.geometry, e.revealed))).comp (meas_F h1)

theorem all_tame (hC : CritMap_exists) (hd : GoodMarks p q) (J : Fld dWin) : P103.Tame (signedExploration c p q J).geometry := by
  rw [geometry_eq c p q J hd]
  have h := (crit_spec hC).2.1 (chordField c p q J)
  exact ⟨h.1.1, h.2⟩

theorem meas_rev' (h1 : Q13_transport) (hC : CritMap_exists) (hd : GoodMarks p q) (hS : Measurable S) :
    Measurable fun J => (signedExploration c p q J).revealed (S J) := by
  have := P465.revealed_meas (x := p) (y := q) c (meas_geo h1) (all_tame hC hd) (fun J => ⟨(steady_signed c p q J).2.2.1, (steady_signed c p q J).2.2.2⟩) hS
  rwa [show (fun J => (signedExploration c p q J).revealed (S J)) = fun J => revealedLayer c p q (signedExploration c p q J).geometry (S J) from
    funext fun J => rev_eq hd J _]

theorem Rc_meas (h1 : Q13_transport) (hC : CritMap_exists) (hd : GoodMarks p q) (hS : Measurable S) : Measurable (Rc c p q S) := by
  refine hS.prodMk (measurable_pi_iff.2 fun s => ?_)
  have hm : Measurable fun J => min s (S J) := measurable_const.min hS
  refine Measurable.prodMk ?_ (meas_rev' h1 hC hd hm)
  exact meas_eval (u := fun r J => (signedExploration c p q J).geometry.full r) (fun J => (steady_signed c p q J).1)
    (fun r => (P106.measurable_full r).comp (meas_geo h1)) hm

/-- Fields with the same splitting have the same record. -/
theorem rec_same (hd : GoodMarks p q) {T : ℝ≥0} {x : X2} {J J' : Fld dWin}
    (H : KG T x (chordField c p q J)) (D : Sd (chordField c p q J) (crit (chordField c p q J)))
    (H' : KG T x (chordField c p q J')) (D' : Sd (chordField c p q J') (crit (chordField c p q J')))
    (e : S J = zet (chordField c p q J) (crit (chordField c p q J)) T) (e' : S J' = zet (chordField c p q J') (crit (chordField c p q J')) T) :
    Rc c p q S J = Rc c p q S J' := by
  obtain ⟨h1, h2⟩ := state_same D D' H H'
  rw [← e, ← e'] at h1
  rw [← e] at h2
  unfold Rc
  rw [← h1]
  refine Prod.ext rfl (funext fun s => ?_)
  show stp c p q (S J) J s = stp c p q (S J) J' s
  unfold stp
  rw [rev_eq hd, rev_eq hd, geometry_eq c p q J hd, geometry_eq c p q J' hd]
  exact Prod.ext (h2 _ (min_le_right _ _)) (D.revealed_same hd D' h2 (min_le_right _ _) c)

theorem grid_loc (h1 : Q13_transport) (hC : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_dense) (hU : S43.U6_1a)
    (hd : GoodMarks p q) {T : ℝ≥0} (h0 : 0 < T) (hG : ∀ᵐ c ∂chordal 4 w1, c ∈ Gc T) (hS : Measurable S)
    (he : ∀ᵐ J ∂levelLaw c, S J = zet (chordField c p q J) (crit (chordField c p q J)) T) : Loc c p q S := by
  rintro A ⟨B, hB, e⟩ φ
  rw [setIntegral_congr_set e, setIntegral_congr_set e]
  obtain ⟨E, hE, rfl⟩ := hB
  have hP := level_prob (c := c)
  obtain ⟨N, hN, hl', hk⟩ := exists_KG hU h0 hG
  have hl : (m2 ⊗ₘ N).map Prod.snd = S44.zeroLaw := hl'
  have := hN.mar
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hb := mo_bij' hd
  have hcut := kcut h0 hG
  have hprob : IsProbabilityMeasure m2 := hcut.prob
  set M := m2 ⊗ₘ N with hM
  let Jf : X2 × HField → Fld dWin := fun w => fU hb c w.2
  have hJm : Measurable Jf := (measurable_fU hb c).comp measurable_snd
  have hJl : M.map Jf = levelLaw c := by
    rw [← chart_law h1 hd c, ← hl, Measure.map_map (measurable_fU hb c) measurable_snd]; rfl
  obtain ⟨mch, lch⟩ := h1.2.1 c p q hd
  have hback : ∀ᵐ h ∂zeroLaw, chordField c p q (fU hb c h) = h := by
    show ∀ᵐ h ∂gffLaw hWin (fun _ => 0), _
    rw [← lch]
    refine (ae_map_iff mch.aemeasurable (measurableSet_eq_fun (mch.comp (measurable_fU hb c)) measurable_id)).2 (ae_of_all _ fun J => ?_)
    exact congrArg (chordField c p q) (chart_back hd c J)
  have hz : ∀ {P : HField → Prop}, (∀ᵐ h ∂zeroLaw, P h) → ∀ᵐ w ∂M, P w.2 := fun {P} h => by
    rw [← hl] at h; exact ae_of_ae_map measurable_snd.aemeasurable h
  have hSd := hz (ae_Sd hC h2 h3 h4)
  have hS' : ∀ᵐ w ∂M, S (Jf w) = zet (chordField c p q (Jf w)) (crit (chordField c p q (Jf w))) T := by
    rw [← hJl] at he; exact ae_of_ae_map hJm.aemeasurable he
  have hx : ∀ {P : X2 → Prop}, (∀ᵐ x ∂m2, P x) → ∀ᵐ w ∂M, P w.1 := fun {P} h => by
    have e4 : M.map Prod.fst = m2 := Measure.fst_compProd _ _
    rw [← e4] at h; exact ae_of_ae_map measurable_fst.aemeasurable h
  have hgood : ∀ᵐ w ∂M, (KG T w.1 (chordField c p q (Jf w)) ∧ Sd (chordField c p q (Jf w)) (crit (chordField c p q (Jf w)))) ∧
      S (Jf w) = zet (chordField c p q (Jf w)) (crit (chordField c p q (Jf w))) T := by
    filter_upwards [hk, hSd, hS', hz hback] with w a b d e
    refine ⟨?_, d⟩
    have e' : chordField c p q (Jf w) = w.2 := e
    exact ⟨e'.symm ▸ a, e'.symm ▸ b⟩
  obtain ⟨C, hCm, hCe⟩ := P465.determined (P := M) (Y := Prod.fst) measurable_fst (X := fun w => Rc c p q S (Jf w)) hgood
    (fun w w' a b k => rec_same hd (k ▸ a.1.1 : KG T w'.1 _) a.1.2 b.1.1 b.1.2 a.2 b.2) (B := E) ((Rc_meas (c := c) h1 hC hd hS).comp hJm hE)
  have hRm := Rc_meas (c := c) h1 hC hd hS hE
  have hset : (Jf ⁻¹' (Rc c p q S ⁻¹' E) : Set (X2 × HField)) =ᵐ[M] Prod.fst ⁻¹' C := by
    filter_upwards [hCe] with w hw using propext hw
  have hat : AEStronglyMeasurable (at' c p q φ S) (levelLaw c) := ((meas_chr φ).comp (meas_rev' h1 hC hd hS)).aestronglyMeasurable
  have hCls := cls2 T
  let g : X2 → ℂ := C.indicator fun _ => 1
  have hg : Measurable g := measurable_const.indicator hCm
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ C
    · simp [g, hx]
    · simp [g, hx]
  set Φ := tH hb φ
  set k : ℂ := cis (∫ z, c * φ z)
  let G : X2 → ℂ := fun x => gc (rgn (A2 T) (F2 T) x) (val (A2 T) (F2 T) (fun j _ => lab j) x) Φ
  have hGm : Measurable G := hCls.mgc Φ
  -- the left side
  have hL : ∫ J in Rc c p q S ⁻¹' E, cis (J φ) ∂levelLaw c = k * ∫ x, g x * G x ∂m2 := by
    rw [← hJl, setIntegral_map hRm (by rw [hJl]; exact (cis_meas φ).aestronglyMeasurable) hJm.aemeasurable, setIntegral_congr_set hset,
      ← hN.char Φ hg hg1, ← integral_const_mul, ← integral_indicator (hCm.preimage measurable_fst)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have e1 : cis (Jf w φ) = k * Complex.exp (Complex.I * (w.2 Φ : ℂ)) := by
      show cis (fU hb c w.2 φ) = _
      rw [fU_apply]
      show Complex.exp _ = Complex.exp _ * _
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    show (Prod.fst ⁻¹' C : Set (X2 × HField)).indicator _ w = _
    by_cases hw : w.1 ∈ C
    · rw [indicator_of_mem (show w ∈ Prod.fst ⁻¹' C from hw), e1]; simp [g, hw]
    · rw [indicator_of_notMem (show w ∉ Prod.fst ⁻¹' C from hw)]; simp [g, hw]
  have hR : ∫ J in Rc c p q S ⁻¹' E, at' c p q φ S J ∂levelLaw c = k * ∫ x, g x * G x ∂m2 := by
    have e5 : ∫ x, g x * G x ∂m2 = ∫ w, g w.1 * G w.1 ∂M := by
      have e4 : M.map Prod.fst = m2 := Measure.fst_compProd _ _
      conv_lhs => rw [← e4]
      have hgG : Measurable fun x => g x * G x := hg.mul hGm
      exact integral_map measurable_fst.aemeasurable hgG.aestronglyMeasurable
    rw [e5, ← integral_const_mul]
    conv_lhs => rw [← hJl]
    rw [setIntegral_map hRm (by rw [hJl]; exact hat) hJm.aemeasurable, setIntegral_congr_set hset, ← integral_indicator (hCm.preimage measurable_fst)]
    refine integral_congr_ae ?_
    filter_upwards [hgood, hx hcut.full] with w a b
    show (Prod.fst ⁻¹' C : Set (X2 × HField)).indicator _ w = _
    by_cases hw : w.1 ∈ C
    · rw [indicator_of_mem (show w ∈ Prod.fst ⁻¹' C from hw)]
      have e6 : at' c p q φ S (Jf w) = k * G w.1 := by
        unfold at'
        rw [rev_eq hd, geometry_eq c p q _ hd, a.2]
        exact chr_state hd a.1.2 a.1.1 c b φ
      rw [e6]; simp [g, hw]
    · rw [indicator_of_notMem (show w ∉ Prod.fst ⁻¹' C from hw)]; simp [g, hw]
  exact hL.trans hR.symm

end CriticalFK.P464
