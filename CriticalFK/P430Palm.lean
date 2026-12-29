import CriticalFK.P430Mecke
import CriticalFK.P430Cut
import CriticalFK.S41StatementsSecond

/-! P430: the Palm formula Q7 for chains of beads of weight 3: Mecke's formula for lists (`mecke_raw`), the cut at a label (`cut_law`) and
`∫ du ∫_0^u dt = ∫ dt ∫ dv`, `v = u - t`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace CriticalFK.P430
open MoT MoT.Sk04 S41

theorem sigmaFinite_D3 : SigmaFinite D3 := by
  have hc : wedgeDrift 2 3 = 1 / 2 := by norm_num [wedgeDrift]
  have h1 : SigmaFinite (diskField 2 3) := SRO3.sigmaFinite_bead 2 (c := wedgeDrift 2 3) (by rw [hc]; norm_num)
  have h2 := diskField_eq (γ := 2) (W := 3) (by rw [hc]; norm_num)
  have h3 : D3 = (2 : ℝ≥0) • diskField 2 3 := by
    have h4 : (2 : ℝ≥0∞) * ENNReal.ofReal (wedgeDrift 2 3) = 1 := by
      rw [hc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    show _ = ((2 : ℝ≥0) : ℝ≥0∞) • diskField 2 3
    rw [h2, smul_smul]
    show _ = ((2 : ℝ≥0∞) * _) • _
    rw [h4, one_smul]
  rw [h3]; infer_instance

theorem chainLaw_eq : chainLaw 2 1 = poissonSeq (inten D3) := by
  have key : ∀ W : ℝ, W = 3 → poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw 2 W)) = poissonSeq (inten D3) := by
    rintro _ rfl; rfl
  exact key _ (by norm_num)

theorem measurable_upTo : Measurable fun q : ℝ × RawChain HField => S41.upTo q.1 q.2 :=
  keep_measurable (A := {x : (ℝ × RawChain HField) × ℝ | x.2 ≤ x.1.1}) (measurableSet_le measurable_snd measurable_fst.fst) measurable_snd

theorem measurable_pu : Measurable fun q : ℝ × RawChain HField => plainBeads 2 (S41.upTo q.1 q.2) :=
  (measurable_plainBeads 2).comp measurable_upTo

theorem lintegral_D1 {f : RawChain HField → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂D1 = ∫⁻ u in Ioi 0, ∫⁻ r, f (S41.upTo u r) ∂poissonSeq (inten D3) := by
  have := sigmaFinite_D3
  show ∫⁻ r, f r ∂((volume.restrict (Ioi (0 : ℝ))).prod (chainLaw 2 1)).map (fun p => S41.upTo p.1 p.2) = _
  rw [chainLaw_eq, lintegral_map hf measurable_upTo]
  exact lintegral_prod _ (hf.comp measurable_upTo).aemeasurable

/-- A chain of length `u` with its bead `p`: before, bead, after. -/
def pick (F : Chain (Bead 2) × HField × Chain (Bead 2) → ℝ≥0∞) (u : ℝ) (q : (ℝ × HField) × RawChain HField) : ℝ≥0∞ :=
  if q.1.1 ≤ u then F (plainBeads 2 (keep (Iio q.1.1) q.2), q.1.2, plainBeads 2 (keep (Ioc q.1.1 u) q.2)) else 0

variable {F : Chain (Bead 2) × HField × Chain (Bead 2) → ℝ≥0∞} (hF : Measurable F)
include hF

theorem measurable_pick (u : ℝ) : Measurable (pick F u) := by
  refine Measurable.ite (measurableSet_le measurable_fst.fst measurable_const) (hF.comp (Measurable.prodMk ?_ (measurable_fst.snd.prodMk ?_)))
    measurable_const
  · exact (measurable_plainBeads 2).comp (keep_measurable (A := {x : ((ℝ × HField) × RawChain HField) × ℝ | x.2 < x.1.1.1})
      (measurableSet_lt measurable_snd measurable_fst.fst.fst) measurable_snd)
  · exact (measurable_plainBeads 2).comp (keep_measurable (A := {x : ((ℝ × HField) × RawChain HField) × ℝ | x.1.1.1 < x.2 ∧ x.2 ≤ u})
      ((measurableSet_lt measurable_fst.fst.fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const)) measurable_snd)

theorem measurable_sum : Measurable fun r : RawChain HField =>
    ∑' n, (r n).elim 0 (fun p => F (plainBeads 2 (beforeBead r n), p.2, plainBeads 2 (afterBead r n))) := by
  refine Measurable.tsum fun n => ?_
  have e : (fun r : RawChain HField => (r n).elim 0 (fun p => F (plainBeads 2 (beforeBead r n), p.2, plainBeads 2 (afterBead r n)))) =
      fun r => if (r n).isSome then F (plainBeads 2 (beforeBead r n), fieldAt r n, plainBeads 2 (afterBead r n)) else 0 := by
    funext r
    rcases h : r n with _ | p
    · simp
    · simp [fieldAt, h]
  rw [e]
  refine Measurable.ite (S04C2E.measurableSet_isSome n) (hF.comp (Measurable.prodMk ?_ ((S04C2E.measurable_fieldAt n).prodMk ?_)))
    measurable_const
  · exact (measurable_plainBeads 2).comp (keep_measurable (A := {x : RawChain HField × ℝ | x.2 < lab x.1 n})
      (measurableSet_lt measurable_snd ((S04C2E.measurable_lab n).comp measurable_fst)) measurable_id)
  · exact (measurable_plainBeads 2).comp (keep_measurable (A := {x : RawChain HField × ℝ | lab x.1 n < x.2})
      (measurableSet_lt ((S04C2E.measurable_lab n).comp measurable_fst) measurable_snd) measurable_id)

omit hF in
theorem sum_upTo (u : ℝ) (r : RawChain HField) :
    ∑' n, (S41.upTo u r n).elim 0 (fun p => F (plainBeads 2 (beforeBead (S41.upTo u r) n), p.2, plainBeads 2 (afterBead (S41.upTo u r) n))) =
      ∑' n, (r n).elim 0 fun p => pick F u (p, r) := by
  refine tsum_congr fun n => ?_
  rcases h : r n with _ | p
  · rw [upTo_eq, keep_none h]; rfl
  · by_cases hp : p.1 ≤ u
    · have e : S41.upTo u r n = some p := by rw [upTo_eq, keep_some h]; exact ite_eq_left hp
      have e1 : beforeBead (S41.upTo u r) n = keep (Iio p.1) r := by
        rw [before_eq, lab_some e, upTo_eq, keep_keep]
        congr 1; ext x; exact ⟨fun h => h.1, fun h => ⟨h, (le_of_lt h).trans hp⟩⟩
      have e2 : afterBead (S41.upTo u r) n = keep (Ioc p.1 u) r := by
        rw [after_eq, lab_some e, upTo_eq, keep_keep]; rfl
      rw [e, e1, e2]
      exact (ite_eq_left (show ((p, r) : (ℝ × HField) × RawChain HField).1.1 ≤ u from hp)).symm
    · have e : S41.upTo u r n = none := by rw [upTo_eq, keep_some h]; exact ite_eq_right hp
      rw [e]
      exact (ite_eq_right (show ¬((p, r) : (ℝ × HField) × RawChain HField).1.1 ≤ u from hp)).symm

theorem mecke_pick (u : ℝ) : ∫⁻ r, ∑' n, (r n).elim 0 (fun p => pick F u (p, r)) ∂poissonSeq (inten D3) =
    ∫⁻ p, ∫⁻ r, pick F u (p, r) ∂poissonSeq (inten D3) ∂inten D3 := by
  have := sigmaFinite_D3
  have := hstd
  refine mecke_raw (measurable_pick hF u) (fun p r s hrs => ?_) fun p r => ?_
  · unfold pick
    rw [plain_keep_same measurableSet_Iio hrs, plain_keep_same measurableSet_Ioc hrs]
  · have key : ∀ S : Set ℝ, p.1 ∉ S → plainBeads 2 (keep S (cons p r)) = plainBeads 2 (keep S r) := fun S hS => by
      refine (plain_of_inj (f := Nat.succ) Nat.succ_injective 0 (fun n => ?_) fun m hm => ?_).symm
      · show keep S r n = _
        simp
      · obtain rfl : m = 0 := by
          by_contra h
          exact hm ⟨m - 1, by show m - 1 + 1 = m; omega⟩
        rw [keep_some (p := p) rfl]; exact ite_eq_right hS
    unfold pick
    simp only [key (Iio p.1) (fun h => lt_irrefl p.1 h), key (Ioc p.1 u) (fun h => lt_irrefl p.1 h.1)]

/-- The three independent parts, the lengths of the two chains fixed. -/
theorem measurable_parts : Measurable fun q : ((ℝ × ℝ) × HField × RawChain HField) × RawChain HField =>
    F (plainBeads 2 (S41.upTo q.1.1.1 q.1.2.2), q.1.2.1, plainBeads 2 (S41.upTo q.1.1.2 q.2)) :=
  hF.comp ((measurable_pu.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd.snd)).prodMk (measurable_fst.snd.fst.prodMk
    (measurable_pu.comp (measurable_fst.fst.snd.prodMk measurable_snd))))

theorem measurable_K : Measurable fun q : (ℝ × ℝ) × HField × RawChain HField => ∫⁻ s,
    F (plainBeads 2 (S41.upTo q.1.1 q.2.2), q.2.1, plainBeads 2 (S41.upTo q.1.2 s)) ∂poissonSeq (inten D3) :=
  (measurable_parts hF).lintegral_prod_right'

/-- The mass with the two lengths `t`, `v`. -/
def two (F : Chain (Bead 2) × HField × Chain (Bead 2) → ℝ≥0∞) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ h, ∫⁻ r, ∫⁻ s, F (plainBeads 2 (S41.upTo q.1 r), h, plainBeads 2 (S41.upTo q.2 s)) ∂poissonSeq (inten D3) ∂poissonSeq (inten D3) ∂D3

theorem measurable_two : Measurable (two F) := by
  have := sigmaFinite_D3
  have h : Measurable fun q : (ℝ × ℝ) × HField => ∫⁻ r, ∫⁻ s, F (plainBeads 2 (S41.upTo q.1.1 r), q.2, plainBeads 2 (S41.upTo q.1.2 s))
      ∂poissonSeq (inten D3) ∂poissonSeq (inten D3) :=
    Measurable.lintegral_prod_right' (f := fun x : ((ℝ × ℝ) × HField) × RawChain HField => ∫⁻ s,
      F (plainBeads 2 (S41.upTo x.1.1.1 x.2), x.1.2, plainBeads 2 (S41.upTo x.1.1.2 s)) ∂poissonSeq (inten D3))
      ((measurable_K hF).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact h.lintegral_prod_right'

theorem left_u (u : ℝ) : ∫⁻ p, ∫⁻ r, pick F u (p, r) ∂poissonSeq (inten D3) ∂inten D3 =
    ∫⁻ t in Ioi 0, if t ≤ u then two F (t, u - t) else 0 := by
  have := sigmaFinite_D3
  have hm : Measurable fun p => ∫⁻ r, pick F u (p, r) ∂poissonSeq (inten D3) := (measurable_pick hF u).lintegral_prod_right'
  refine (lintegral_prod _ hm.aemeasurable).trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  by_cases htu : t ≤ u
  · simp only [ite_eq_left htu]
    refine lintegral_congr fun h => ?_
    have e : ∀ r, pick F u ((t, h), r) = F (plainBeads 2 (keep (Iio t) r), h, plainBeads 2 (keep (Ioc t u) r)) := fun r => ite_eq_left htu
    simp only [e]
    exact cut_law D3 (le_of_lt ht) (F := fun q => F (q.1, h, q.2)) (hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  · simp only [ite_eq_right htu]
    have e : ∀ h r, pick F u ((t, h), r) = 0 := fun h r => ite_eq_right htu
    simp only [e, lintegral_zero]

omit hF in
theorem sub_int {L : ℝ × ℝ → ℝ≥0∞} (hL : Measurable L) : ∫⁻ u in Ioi 0, ∫⁻ t in Ioi 0, (if t ≤ u then L (t, u - t) else 0) =
    ∫⁻ t in Ioi 0, ∫⁻ v in Ioi (0 : ℝ), L (t, v) := by
  have hm : Measurable fun q : ℝ × ℝ => if q.2 ≤ q.1 then L (q.2, q.1 - q.2) else 0 :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) (hL.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd)))
      measurable_const
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  show ∫⁻ u in Ioi 0, (if t ≤ u then L (t, u - t) else 0) = _
  have e : ∀ u, (Ioi (0 : ℝ)).indicator (fun u => if t ≤ u then L (t, u - t) else 0) u = (Ici (0 : ℝ)).indicator (fun v => L (t, v)) (u - t) :=
    fun u => by
      by_cases h : t ≤ u
      · rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from ht.trans_le h), indicator_of_mem (show u - t ∈ Ici (0 : ℝ) from sub_nonneg.2 h)]
        exact ite_eq_left h
      · rw [indicator_of_notMem (show u - t ∉ Ici (0 : ℝ) from fun h' => h (sub_nonneg.1 h')), indicator_apply]
        simp [h]
  rw [← lintegral_indicator measurableSet_Ioi, lintegral_congr e, lintegral_sub_right_eq_self (fun v => (Ici (0 : ℝ)).indicator _ v) t,
    lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici]

theorem right_t (t : ℝ) : ∫⁻ v in Ioi (0 : ℝ), two F (t, v) = ∫⁻ r, ∫⁻ h, (∫⁻ v in Ioi (0 : ℝ), ∫⁻ s,
    F (plainBeads 2 (S41.upTo t r), h, plainBeads 2 (S41.upTo v s)) ∂poissonSeq (inten D3)) ∂D3 ∂poissonSeq (inten D3) := by
  have := sigmaFinite_D3
  have hK := measurable_K hF
  let K : ℝ → HField → RawChain HField → ℝ≥0∞ := fun v h r =>
    ∫⁻ s, F (plainBeads 2 (S41.upTo t r), h, plainBeads 2 (S41.upTo v s)) ∂poissonSeq (inten D3)
  have m : ∀ {Ω : Type} [MeasurableSpace Ω] {a : Ω → ℝ} {b : Ω → HField} {c : Ω → RawChain HField}, Measurable a → Measurable b →
      Measurable c → Measurable fun ω => K (a ω) (b ω) (c ω) := fun ha hb hc =>
    hK.comp ((measurable_const.prodMk ha).prodMk (hb.prodMk hc))
  show ∫⁻ v in Ioi (0 : ℝ), ∫⁻ h, ∫⁻ r, K v h r ∂poissonSeq (inten D3) ∂D3 =
    ∫⁻ r, ∫⁻ h, (∫⁻ v in Ioi (0 : ℝ), K v h r) ∂D3 ∂poissonSeq (inten D3)
  have s1 : ∀ v, ∫⁻ h, ∫⁻ r, K v h r ∂poissonSeq (inten D3) ∂D3 = ∫⁻ r, ∫⁻ h, K v h r ∂D3 ∂poissonSeq (inten D3) := fun v =>
    lintegral_lintegral_swap (m measurable_const measurable_fst measurable_snd).aemeasurable
  simp only [s1]
  rw [lintegral_lintegral_swap (f := fun v r => ∫⁻ h, K v h r ∂D3)
    (Measurable.lintegral_prod_right' (f := fun x : (ℝ × RawChain HField) × HField => K x.1.1 x.2 x.1.2)
      (m measurable_fst.fst measurable_snd measurable_fst.snd)).aemeasurable]
  refine lintegral_congr fun r => ?_
  exact lintegral_lintegral_swap (m measurable_fst measurable_snd measurable_const).aemeasurable

omit hF in
/-- **Q7, Palm formula.** -/
theorem Q7_palm_of : CriticalFK.S41.Q7_palm := by
  intro F hF
  have := sigmaFinite_D3
  have mR : Measurable fun q : RawChain HField × HField => ∫⁻ v in Ioi (0 : ℝ), ∫⁻ s,
      F (plainBeads 2 q.1, q.2, plainBeads 2 (S41.upTo v s)) ∂poissonSeq (inten D3) := by
    refine Measurable.lintegral_prod_right' (f := fun x : (RawChain HField × HField) × ℝ => ∫⁻ s,
      F (plainBeads 2 x.1.1, x.1.2, plainBeads 2 (S41.upTo x.2 s)) ∂poissonSeq (inten D3)) ?_
    refine Measurable.lintegral_prod_right' (f := fun x : ((RawChain HField × HField) × ℝ) × RawChain HField =>
      F (plainBeads 2 x.1.1.1, x.1.1.2, plainBeads 2 (S41.upTo x.1.2 x.2))) ?_
    exact hF.comp (((measurable_plainBeads 2).comp measurable_fst.fst.fst).prodMk (measurable_fst.fst.snd.prodMk
      (measurable_pu.comp (measurable_fst.snd.prodMk measurable_snd))))
  have R1 : ∀ r h, ∫⁻ r', F (plainBeads 2 r, h, plainBeads 2 r') ∂D1 = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ s,
      F (plainBeads 2 r, h, plainBeads 2 (S41.upTo v s)) ∂poissonSeq (inten D3) := fun r h =>
    lintegral_D1 (hF.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_plainBeads 2))))
  simp only [R1]
  rw [lintegral_D1 (measurable_sum hF), lintegral_D1 (f := fun r => ∫⁻ h, (∫⁻ v in Ioi (0 : ℝ), ∫⁻ s,
      F (plainBeads 2 r, h, plainBeads 2 (S41.upTo v s)) ∂poissonSeq (inten D3)) ∂D3) mR.lintegral_prod_right']
  simp only [sum_upTo, mecke_pick hF, left_u hF]
  rw [sub_int (measurable_two hF)]
  simp only [right_t hF]

end CriticalFK.P430
