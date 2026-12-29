import CriticalFK.P435Uniq
import CriticalFK.P285Chain

/-! P435, second cut, part 32: the welding as a measure on a standard space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open MoT.S05M5 (Occ ob len_occ)
open CriticalFK.S41 (len bank D2 D3 beadBy chainBy chainLen lineTouching diskBy weldInt setLen rate noise beadShape)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

theorem measurable_beadBy₂ {X : Type} [MeasurableSpace X] (W : ℝ) (s : Side) {G : X × HField → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : X × ℝ => ∫⁻ h, G (p.1, h) ∂beadBy 2 W s p.2 := by
  have e : ∀ p : X × ℝ, ∫⁻ h, G (p.1, h) ∂beadBy 2 W s p.2 = _ := fun p => lintegral_beadBy W s p.2 (hG.comp measurable_prodMk_left)
  rw [funext e]
  have : IsProbabilityMeasure (noise.map (beadShape 2 W)) := P281.shape_prob 2 W
  have m1 : Measurable fun q : ℝ × HField => setLen 2 s q.1 q.2 :=
    S08I.measurable_shiftBy measurable_snd
      (measurable_const.mul (Real.measurable_log.comp (measurable_fst.div ((P281.measurable_len 2 s).comp measurable_snd).ennreal_toReal)))
  have m3 : Measurable fun q : (X × ℝ) × HField => G (q.1.1, setLen 2 s q.1.2 q.2) := by
    have : Measurable fun q : (X × ℝ) × HField => (q.1.1, setLen 2 s q.1.2 q.2) :=
      measurable_fst.fst.prodMk (Measurable.comp (g := fun q : ℝ × HField => setLen 2 s q.1 q.2) (f := fun q : (X × ℝ) × HField => (q.1.2, q.2)) m1
        (measurable_fst.snd.prodMk measurable_snd))
    exact hG.comp this
  have m2 : Measurable fun q : (X × ℝ) × HField => len 2 s q.2 ^ rate 2 W * G (q.1.1, setLen 2 s q.1.2 q.2) :=
    (((P281.measurable_len 2 s).comp measurable_snd).pow_const _).mul m3
  exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_snd.pow_const _))).mul m2.lintegral_prod_right'

/-- The two families with the length `T` on the line. -/
def kap (T : ℝ) : Measure (HField × RawChain HField) := if 0 < T then (beadBy 2 2 .right T).prod (chainBy 2 1 .left T) else 0

theorem fin_ch {T : ℝ} (hT : 0 < T) : IsFiniteMeasure (chainBy 2 1 .left T) := by
  have h := (P434.q3_chain 2 P291.near_two).2.2.1 .left T hT
  rw [P291.weight_two] at h; exact h.1

theorem fin_bd {T : ℝ} (hT : 0 < T) : IsFiniteMeasure (beadBy 2 2 .right T) :=
  ((P280.Q3_lengths_of (fun _ => 2) (Or.inl rfl) 2 P291.near_two .right).2.2.2.2.1 T hT).2.1

theorem kap_lint {T : ℝ} (hT : 0 < T) {F : HField × RawChain HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂kap T = ∫⁻ h, ∫⁻ r, F (h, r) ∂chainBy 2 1 .left T ∂beadBy 2 2 .right T := by
  have := fin_ch hT
  have := fin_bd hT
  unfold kap
  rw [ite_eq_left hT, lintegral_prod _ hF.aemeasurable]

theorem measurable_kap : Measurable kap := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have mF : Measurable (B.indicator (1 : HField × RawChain HField → ℝ≥0∞)) := measurable_one.indicator hB
  have m1 : Measurable fun p : (ℝ × HField) × ℝ => ∫⁻ r, B.indicator (1 : HField × RawChain HField → ℝ≥0∞) (p.1.2, r) ∂chainBy 2 1 .left p.2 :=
    measurable_chainBy₂ .left (G := fun q : (ℝ × HField) × RawChain HField => B.indicator 1 (q.1.2, q.2)) (mF.comp (measurable_fst.snd.prodMk measurable_snd))
  have m2 : Measurable fun q : ℝ × HField => ∫⁻ r, B.indicator (1 : HField × RawChain HField → ℝ≥0∞) (q.2, r) ∂chainBy 2 1 .left q.1 :=
    Measurable.comp (g := fun p : (ℝ × HField) × ℝ => ∫⁻ r, B.indicator (1 : HField × RawChain HField → ℝ≥0∞) (p.1.2, r) ∂chainBy 2 1 .left p.2)
      (f := fun q : ℝ × HField => (q, q.1)) m1 (measurable_id.prodMk measurable_fst)
  have m3 : Measurable fun T : ℝ => ∫⁻ h, ∫⁻ r, B.indicator (1 : HField × RawChain HField → ℝ≥0∞) (h, r) ∂chainBy 2 1 .left T ∂beadBy 2 2 .right T :=
    Measurable.comp (g := fun p : ℝ × ℝ => ∫⁻ h, ∫⁻ r, B.indicator (1 : HField × RawChain HField → ℝ≥0∞) (h, r) ∂chainBy 2 1 .left p.1 ∂beadBy 2 2 .right p.2)
      (f := fun T : ℝ => (T, T)) (measurable_beadBy₂ 2 .right m2) (measurable_id.prodMk measurable_id)
  refine (congrArg Measurable (funext fun T : ℝ => ?_)).mp (m3.indicator (measurableSet_Ioi (a := (0 : ℝ))))
  by_cases hT : 0 < T
  · rw [indicator_of_mem (show T ∈ Ioi (0 : ℝ) from hT), ← lintegral_indicator_one hB, kap_lint hT mF]
  · rw [indicator_of_notMem (show T ∉ Ioi (0 : ℝ) from hT)]; unfold kap; rw [ite_eq_right hT]; simp

/-- **The welding as a measure.** -/
def nuW : Measure (HField × RawChain HField) := (volume.restrict (Ioi (0 : ℝ))).bind kap

theorem nuW_lint {F : HField × RawChain HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂nuW = ∫⁻ T in Ioi 0, ∫⁻ h, ∫⁻ r, F (h, r) ∂chainBy 2 1 .left T ∂beadBy 2 2 .right T := by
  unfold nuW
  rw [Measure.lintegral_bind measurable_kap.aemeasurable hF.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi fun T hT => kap_lint hT hF

/-- The pair of chains. -/
def pch (q : HField × RawChain HField) : Chain (Bead 2) × Chain (Bead 2) := (plainBeads 2 (RawChain.single q.1), plainBeads 2 q.2)
theorem measurable_pch : Measurable pch :=
  (((measurable_plainBeads 2).comp RawChain.measurable_single).comp measurable_fst).prodMk ((measurable_plainBeads 2).comp measurable_snd)

theorem weld_eq {F : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞} (hF : Measurable F) :
    weldInt (diskBy 2 2 .right) (chainBy 2 1 .left) (fun r r' => F (plainBeads 2 r, plainBeads 2 r')) = ∫⁻ q, F (pch q) ∂nuW := by
  refine Eq.trans ?_ (nuW_lint (F := fun q => F (pch q)) (hF.comp measurable_pch)).symm
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  have := fin_ch hT
  have m : Measurable fun r => ∫⁻ r', F (plainBeads 2 r, plainBeads 2 r') ∂chainBy 2 1 .left T := by
    have : Measurable fun q : RawChain HField × RawChain HField => F (plainBeads 2 q.1, plainBeads 2 q.2) :=
      hF.comp (((measurable_plainBeads 2).comp measurable_fst).prodMk ((measurable_plainBeads 2).comp measurable_snd))
    exact this.lintegral_prod_right'
  show ∫⁻ r, _ ∂diskBy 2 2 .right T = _
  unfold diskBy
  rw [lintegral_map m RawChain.measurable_single]; rfl

/-! ## Almost all pairs of the welding are good -/

theorem pr_of {h : HField} (B : Bd h) {r : RawChain HField} (C : Gc r) (hr : chainLen 2 .left r ≠ 0) : Pr (pch (h, r)) := by
  let i : Occ (RawChain.single h) := ⟨0, by simp [RawChain.single]⟩
  have hi : ∀ j : Occ (RawChain.single h), j = i := fun j => Subtype.ext (by
    by_contra h0
    have := j.2
    simp [RawChain.single, show (j : ℕ) ≠ 0 from h0] at this)
  have e : h = ob (RawChain.single h) i := (S13C0.single_eq (S05M5.eq_some (RawChain.single h) i)).2
  have hr0 : r ≠ fun _ => none := fun h0 => hr (by rw [h0]; simp [S41.chainLen])
  obtain ⟨n, hn⟩ := Function.ne_iff.1 hr0
  have hn : (r n).isSome := Option.isSome_iff_ne_none.2 hn
  refine ⟨⟨_, i, hi, e ▸ B.area, rfl⟩, ⟨r, C.chn .right, rfl⟩, ?_, ?_, ?_⟩
  · show bb .left (0, one) (plainBeads 2 (RawChain.single h)) ≠ 0
    rw [B.gc.total .left, len_single]; exact (B.pos _).ne'
  · show bb .left (0, one) (plainBeads 2 (RawChain.single h)) ≠ ⊤
    rw [B.gc.total .left, len_single]; exact (B.fin _).ne
  · show bb .right (0, one) (plainBeads 2 r) ≠ 0
    rw [C.total .right, ← tsum_len .right (et .right) fun i => (C.bd i).et .right]
    refine ((((C.bd ⟨n, hn⟩).ry .right).et_pos.trans_eq (len_occ (et .right) r ⟨n, hn⟩).symm).trans_le (ENNReal.le_tsum n)).ne'

theorem pr_nuW : ∀ᵐ q ∂nuW, Pr (pch q) := by
  obtain ⟨G, g1, g2, g3, g4⟩ := exists_bd
  have h3 := P434.q3_chain 2 P291.near_two
  rw [P291.weight_two] at h3
  let W : Set (HField × RawChain HField) := {q | q.1 ∈ G ∧ plainBeads 2 q.2 ∈ P291.allIn G ∧ (∀ s, chainLen 2 s q.2 < ⊤) ∧
    (∀ m n, (q.2 m).isSome → (q.2 n).isSome → lab q.2 m = lab q.2 n → m = n) ∧ chainLen 2 .left q.2 ≠ 0}
  have mW : MeasurableSet W := by
    have a2 : MeasurableSet {r : RawChain HField | plainBeads 2 r ∈ P291.allIn G} := measurable_plainBeads 2 (P291.measurable_allIn g1)
    have a3 : MeasurableSet {r : RawChain HField | ∀ s, chainLen 2 s r < ⊤} := by
      have : {r : RawChain HField | ∀ s, chainLen 2 s r < ⊤} = {r | chainLen 2 .left r < ⊤} ∩ {r | chainLen 2 .right r < ⊤} := by
        ext r; exact ⟨fun h => ⟨h _, h _⟩, fun h s => by cases s; exacts [h.1, h.2]⟩
      rw [this]
      exact (measurableSet_lt (P438.measurable_chainLen .left) measurable_const).inter (measurableSet_lt (P438.measurable_chainLen .right) measurable_const)
    have a4 : MeasurableSet {r : RawChain HField | ∀ m n, (r m).isSome → (r n).isSome → lab r m = lab r n → m = n} := by
      simp only [ofPred_forall]
      refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => ?_
      by_cases hmn : m = n
      · simp [hmn]
      · have : {r : RawChain HField | (r m).isSome → (r n).isSome → lab r m = lab r n → m = n} =
          ({r | (r m).isSome} ∩ ({r | (r n).isSome} ∩ {r | lab r m = lab r n}))ᶜ := by
          ext r; simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, not_and]
          exact ⟨fun h a b c => hmn (h a b c), fun h a b c => absurd c (h a b)⟩
        have h := ((P285.measurableSet_isSome m).inter ((P285.measurableSet_isSome n).inter (measurableSet_eq_fun (P285.measurable_lab m) (P285.measurable_lab n)))).compl
        rw [← this] at h
        convert h using 1
    have a5 : MeasurableSet {r : RawChain HField | chainLen 2 .left r ≠ 0} := (P438.measurable_chainLen .left (measurableSet_singleton 0)).compl
    exact (measurable_fst g1.meas).inter ((measurable_snd a2).inter ((measurable_snd a3).inter ((measurable_snd a4).inter (measurable_snd a5))))
  have key : ∀ᵐ q ∂nuW, q ∈ W := by
    have mF : Measurable (Wᶜ.indicator (1 : HField × RawChain HField → ℝ≥0∞)) := measurable_one.indicator mW.compl
    rw [ae_iff]
    show nuW Wᶜ = 0
    rw [← lintegral_indicator_one mW.compl, nuW_lint mF]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_).trans lintegral_zero
    have hT : 0 < T := hT
    refine (lintegral_congr_ae ((P434.disk_bead g1 g2 .right hT).mono fun h hh => ?_)).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [(h3.2.2.1 .left T hT).2.2, P291.trunk_one P434.q3_chain g1 g3 .left T hT] with r k1 k2
    refine indicator_of_notMem (s := Wᶜ) (a := (h, r)) (fun hn => hn ⟨hh.1, (P291.mem_allIn g1 r).2 k2.1, k1.1.2.1, k1.1.2.2, ?_⟩) _
    show chainLen 2 .left r ≠ 0
    rw [k1.2]; exact (ENNReal.ofReal_pos.2 hT).ne'
  refine key.mono fun q hq => ?_
  obtain ⟨h, r⟩ := q
  obtain ⟨b1, b2, b3, b4, b5⟩ := hq
  exact pr_of (g4 _ b1) ⟨fun i => g4 _ ((P291.mem_allIn g1 r).1 b2 i (lab r i, ob r i) (S05M5.eq_some r i)), b3, b4⟩ b5

end CriticalFK.P435
