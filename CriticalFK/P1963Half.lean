import CriticalFK.P1963Draw
import CriticalFK.P1963Coin
import CriticalFK.P1966Move
import CriticalFK.P1699Record

/-! P1963, part 13: **the kernel Q** (`exists_half`): given loop and flag; its clauses `given` and `loops`, and what the Borel reader sees under it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 S11 S48 P223 P1942 P705
open ST3 (Loop LoopCollection)
open I01 (wallBlue flipSample)

/-- Loop and flag of a counted wall, and the painted field. -/
def shown (q : PalmSample × Bool) : (Loop × Bool) × AuxiliaryField := ((q.1.2.loop,q.2),(paint (q.1.2.loop,q.2) q.1.1).1)

theorem shown_measurable : Measurable shown := by
  have m : Measurable fun q : PalmSample × Bool => (q.1.2.loop,q.2) := (P209.measurable_loop.comp measurable_fst.snd).prodMk measurable_snd
  exact m.prodMk (paint_measurable.comp (m.prodMk measurable_fst.fst)).fst

variable (hC : S02.CLE4SphereLaw) (h6 : P6_1)
include hC h6

/-- The law of loop and flag, from the walls. -/
theorem side_eq : P1966.sideLaw = (camp.map fun x => x.2.loop).prod fairSide := by
  have hb := (h6.1 false).1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have := P1966.seen_markov hC h6
  have ml : Measurable fun x : PalmSample => x.2.loop := P209.measurable_loop.comp measurable_snd
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have k := signed_int hC h6 (f := fun p => f p.1.2) (hf.comp measurable_fst.snd)
  have e1 : ∫⁻ y, f y.1.2.2 ∂signedPalm = ∫⁻ l, f l ∂P1966.sideLaw := by
    unfold signedPalm
    rw [Measure.lintegral_compProd (f := fun y : DecoratedPalmPoint × AuxiliaryField => f y.1.2.2) (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    have m1 : Measurable fun c : ST2.State × (Loop × Bool) => f c.2 := hf.comp measurable_snd
    have e := lintegral_map (μ := criticalDecoratedPalm) m1 P1966.core_measurable
    rw [P1966.palm_core, lintegral_prod _ m1.aemeasurable] at e
    simp only [lintegral_const, measure_univ, mul_one] at e
    exact e.symm
  rw [← e1]
  refine k.trans ?_
  simp only [lintegral_const, measure_univ, mul_one]
  have e2 : (camp.map fun x => x.2.loop).prod fairSide = (camp.prod fairSide).map fun q => (q.1.2.loop,q.2) := by
    conv_lhs => rw [← Measure.map_id (μ := fairSide), Measure.map_prod_map _ _ ml measurable_id]
    rfl
  rw [e2]
  have mq : Measurable fun q : PalmSample × Bool => (q.1.2.loop,q.2) := Measurable.prodMk (ml.comp measurable_fst) measurable_snd
  exact (lintegral_map hf mq).symm

theorem sigma_loop (hσ : SigmaFinite P1966.sideLaw) : SigmaFinite (camp.map fun x => x.2.loop) := by
  have hb := (h6.1 false).1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have := P170.fairSide_prob
  rw [side_eq hC h6] at hσ
  refine P1966.sigma_right (P := fairSide) ?_
  rw [← Measure.prod_swap]
  exact MeasurableEquiv.prodComm.sigmaFinite_map

omit hC h6 in
/-- The listed loops of a good sample are the loops of the field. -/
theorem loops_good {w : WallSample} (h : P1827.Good w) : unmarked w.2 = loopsOf w.1 := by
  refine (P203.unmarked_eq_of_enumerates (S := walls false w.1) (Γ := unmarked w.2) fun L => ?_).symm
  rw [h.enum L]
  have one {S : WallSystem} (hS : ValidSystem false S) : {n | ∃ W, S n = some W ∧ W.loop = L.val}.encard ≤ 1 :=
    encard_le_one_iff.2 fun x y ⟨W, w1, w2⟩ ⟨W', w1', w2'⟩ => hS.2.1 x y W W' w1 w1' (w2.trans w2'.symm)
  have ne : {n | ∃ W, w.2 n = some W ∧ W.loop = L.val}.Nonempty ↔ {n | ∃ W, walls false w.1 n = some W ∧ W.loop = L.val}.Nonempty := by
    constructor
    · rintro ⟨n, W, w1, w2⟩
      obtain ⟨V, ⟨m, hm⟩, hs⟩ := h.same.1 W ⟨n, w1⟩
      exact ⟨m, V, hm, hs.1.symm.trans w2⟩
    · rintro ⟨n, V, w1, w2⟩
      obtain ⟨W, ⟨m, hm⟩, hs⟩ := h.same.2 V ⟨n, w1⟩
      exact ⟨m, W, hm, hs.1.trans w2⟩
  have o1 := one h.valid
  have o2 := one (h.nice.valid false)
  by_cases hn : {n | ∃ W, w.2 n = some W ∧ W.loop = L.val}.Nonempty
  · exact (o1.antisymm (one_le_encard_iff_nonempty.2 hn)).trans (o2.antisymm (one_le_encard_iff_nonempty.2 (ne.1 hn))).symm
  · rw [not_nonempty_iff_eq_empty.1 hn, not_nonempty_iff_eq_empty.1 fun k => hn (ne.2 k)]

omit hC h6 in
/-- State and loops of the Palm measure lie over the base law. -/
theorem palm_base : criticalDecoratedPalm.map (fun d => (d.1, d.2.1)) ≪ baseLaw := by
  have e : criticalDecoratedPalm.map (fun d => (d.1, d.2.1)) = (ST2.Pcrit : Measure ST2.State).prod (P1966.loopsLaw.map Prod.fst) := by
    rw [P1966.palm_eq]
    conv_rhs => rw [← Measure.map_id (μ := (ST2.Pcrit : Measure ST2.State)), Measure.map_prod_map _ _ measurable_id measurable_fst]
    rfl
  rw [e]
  refine Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl (Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_)
  rw [Measure.map_apply measurable_fst hA, P1966.loopsLaw, Measure.compProd_apply (measurable_fst hA)]
  refine (lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun Γ hΓ => ?_)).trans lintegral_zero
  exact measure_mono_null (fun x hx => hΓ hx) measure_empty

/-- The loops are those of the walls of the field. -/
theorem loops_ae (H : P1761.WallInputs) : ∀ᵐ y ∂signedPalm, y.1.2.1 = loopsOf y.2 := by
  have hb := (h6.1 false).1
  have hk := P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel I01.fieldCompanionKernel := hk.1
  have := P1966.seen_markov hC h6
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  let := ST3.collection_polish
  have hF := P644.Fair.up.measurable_F
  have a1 : ∀ᵐ w ∂preliminaryLaw false, unmarked w.2 = loopsOf w.1 ∧ unmarked w.2 = loopsOf (flipSample w).1 := by
    filter_upwards [P1827.coupled_good H hb, ae_of_ae_map hF.aemeasurable (P1827.coupled_good H (P644.Fair.up.image hC hb))] with w g g'
    refine ⟨loops_good g, ?_⟩
    rw [P1761.flip_eq, ← loops_good g']
    exact (P644.Fair.up.unmarked_F w).symm
  have b1 := P705.companion_ae hk h6.1 a1
  have b3 := ae_of_ae_map (by fun_prop : Measurable fun d : DecoratedPalmPoint => (d.1, d.2.1)).aemeasurable (Measure.AbsolutelyContinuous.ae_le palm_base b1)
  have mM : MeasurableSet {y : DecoratedPalmPoint × AuxiliaryField | y.1.2.1 = loopsOf y.2} :=
    measurableSet_eq_fun measurable_fst.snd.fst ((P1966.loopsOf_measurable h6).comp measurable_snd)
  refine (Measure.ae_compProd_iff mM).2 (b3.mono fun d hd => ?_)
  have mp : Measurable (paint d.2.2) := paint_measurable.comp measurable_prodMk_left
  have mJ : MeasurableSet {J : AuxiliaryField | d.2.1 = loopsOf J} := measurable_prodMk_left mM
  rw [Kernel.comap_apply, P1853.seenKernel, Kernel.map_apply _ measurable_fst, P705.targetKernel_apply,
    show paintTarget (tgt d) = paint d.2.2 from funext (paint_eq d)]
  refine (ae_map_iff measurable_fst.aemeasurable mJ).2 ((ae_map_iff mp.aemeasurable (measurable_fst mJ)).2 ?_)
  refine hd.mono fun w hw => ?_
  obtain ⟨c0, c1, c2⟩ := hw
  show d.2.1 = loopsOf (paint d.2.2 w).1
  refine (show d.2.1 = unmarked w.2 from c0).trans ?_
  unfold paint
  split_ifs
  exacts [c1, c2]

/-- **The kernel Q.** Clause `given`, and what the reader sees. -/
theorem exists_half (hs : S43.U6_1a_signs) (hσ : SigmaFinite P1966.sideLaw) : ∃ (Lf : LiftFamily) (Q : Kernel (Loop × Bool) AuxiliaryField) (_ : IsMarkovKernel Q)
    (G : Set ((Loop × Bool) × AuxiliaryField)), (∀ n, Measurable (Lf n)) ∧ MeasurableSet G ∧ (∀ p ∈ G, Seen Lf p.1 p.2) ∧
      signedPalm.map (fun y => ((y.1.1,y.1.2.2),y.2)) = (criticalDecoratedPalm.map fun d => (d.1,d.2.2)) ⊗ₘ Q.comap Prod.snd measurable_snd ∧
      ∀ᵐ l ∂P1966.sideLaw, (l.1.IsSimple ∧ pole ∉ l.1.trace) ∧ (Q l).map (rdr Lf l) = fairBit.prod (Measure.pi fun b => partLaw (l.1,xor l.2 b)) ∧
        ∀ᵐ J ∂Q l, (l,J) ∈ G := by
  have H := P1964.inputs hs hC h6
  have hb := (h6.1 false).1
  have iP : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hF := P644.Fair.up.measurable_F
  have hup := P644.Fair.up.image hC hb
  have hσ' := sigma_loop hC h6 hσ
  obtain ⟨Lm, R, iR, mLm, heL, hR, jR⟩ := side_law hs hC h6 hσ'
  rw [← side_eq hC h6] at hR
  rw [show (camp.prod fairBit) = camp.prod fairSide from rfl, show (camp.map fun x => x.2.loop).prod fairBit = P1966.sideLaw from (side_eq hC h6).symm] at jR
  obtain ⟨Lf, mLf, hLf⟩ := exists_liftFamily h6.1 h6.2.1 (P1628.U6_1f_measurability_of h6.1)
  obtain ⟨N, hN, mN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 ((ae_goodJ P201.U6_1a_new h6.1 h6.2.1).and hLf))
  have g1 : ∀ J, J ∉ N → GoodJ J ∧ LiftGood Lf J := fun J hJ => by by_contra hc; exact hJ (hN hc)
  have hN1 : ∀ᵐ J ∂auxiliaryLaw, J ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have side1 : ∀ {P : Measure WallSample}, PreliminaryCoupling false P → ∀ᵐ w ∂P, P1827.Good w ∧ w.1 ∉ N := fun {P} hP => by
    have a := hN1
    rw [← hP.2.1] at a
    exact (P1827.coupled_good H hP).and (ae_of_ae_map measurable_fst.aemeasurable a)
  have k1 : ∀ᵐ x ∂camp, ∀ c, shown (x,c) ∈ {p : (Loop × Bool) × AuxiliaryField | p.2 ∉ N} ∩ {p | ∃ W, Occurs (walls false p.2) W ∧ W.loop = p.1.1 ∧ Zero4 (W.datum (sideOf W p.1.2))} ∧
      rdr Lf (x.2.loop,c) (shown (x,c)).2 = (coinOf x.2 c,fun b => cen x.2 (Lm x) (xor c b)) := by
    have b1 : ∀ᵐ x ∂camp, ∀ c, shown (x,c) ∈ {p : (Loop × Bool) × AuxiliaryField | p.2 ∉ N} ∩ {p | ∃ W, Occurs (walls false p.2) W ∧ W.loop = p.1.1 ∧ Zero4 (W.datum (sideOf W p.1.2))} ∧
        rdr Lf (x.2.loop,c) (shown (x,c)).2 = (coinOf x.2 c,fun b => cen x.2 (liftAtWall x.1.1 x.2) (xor c b)) := by
      have off := P644.Fair.ae_off_pole hC hb
      have off0 := zero_off hC hb off
      refine P1013.ae_wallCampbell_iff.2 ?_
      filter_upwards [side1 hb, ae_of_ae_map hF.aemeasurable (side1 hup), P1013.ae_wallCampbell_iff.1 hb.2.2.2.2.2.2.1,
        P1013.ae_wallCampbell_iff.1 off, P1013.ae_wallCampbell_iff.1 off0] with w w1 w2 w3 w4 w5 W hW c
      rw [← P1761.flip_eq] at w2
      have f1 : Fine Lf w := ⟨w1.1, (g1 _ w1.2).1, (g1 _ w1.2).2⟩
      have f2 : Fine Lf (flipSample w) := ⟨w2.1, (g1 _ w2.2).1, (g1 _ w2.2).2⟩
      obtain ⟨c1, c2⟩ := painted f1 f2 hW (w3 W hW) (w4 W hW) (w5 W hW) c
      refine ⟨⟨?_, c1.wall⟩, c2⟩
      show (paint (W.loop,c) w).1 ∉ N
      unfold paint
      split_ifs
      exacts [w1.2, w2.2]
    filter_upwards [b1, heL] with x b2 b3 c
    rw [b3]; exact b2 c
  have k2 := (Measure.quasiMeasurePreserving_fst (μ := camp) (ν := fairSide)).ae k1
  -- the kernel
  let N1 : Measure ((Loop × Bool) × AuxiliaryField) := (camp.prod fairSide).map shown
  have ml : Measurable fun x : PalmSample => x.2.loop := P209.measurable_loop.comp measurable_snd
  have e2 : N1.map Prod.fst = P1966.sideLaw := by
    rw [side_eq hC h6]
    show ((camp.prod fairSide).map shown).map Prod.fst = _
    rw [Measure.map_map measurable_fst shown_measurable]
    conv_rhs => rw [← Measure.map_id (μ := fairSide), Measure.map_prod_map _ _ ml measurable_id]
    rfl
  have := P206.auxiliary_standardBorel
  have : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩
  have iσ : SigmaFinite (N1.map Prod.fst) := e2 ▸ hσ
  obtain ⟨Q, iQ, hQ⟩ := P206.exists_record_kernel N1 Prod.fst Prod.snd measurable_fst measurable_snd.aemeasurable
  have hQ' : N1 = P1966.sideLaw ⊗ₘ Q := by rw [← e2, ← hQ]; exact Measure.map_id.symm
  have mG := (measurable_snd (mN.compl) : MeasurableSet {p : (Loop × Bool) × AuxiliaryField | p.2 ∉ N}).inter (blue_set h6.2.1)
  refine ⟨Lf, Q, iQ, _, mLf, mG, fun p hp => ⟨(g1 _ hp.1).1, (g1 _ hp.1).2, hp.2⟩, ?_, ?_⟩
  · have m0 : Measurable fun y : DecoratedPalmPoint × AuxiliaryField => ((y.1.1,y.1.2.2),y.2) := by fun_prop
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf m0, signed_int hC h6 hf, show (criticalDecoratedPalm.map fun d => (d.1,d.2.2)) = _ from P1966.palm_core, Measure.lintegral_compProd hf]
    have mI : Measurable fun c : ST2.State × (Loop × Bool) => ∫⁻ J, f (c,J) ∂(Q.comap Prod.snd measurable_snd) c := hf.lintegral_kernel_prod_right'
    rw [lintegral_prod _ mI.aemeasurable]
    refine lintegral_congr fun s => ?_
    have mf : Measurable fun p : (Loop × Bool) × AuxiliaryField => f ((s,p.1),p.2) := hf.comp (by fun_prop)
    have e3 := lintegral_map (μ := camp.prod fairSide) mf shown_measurable
    refine e3.symm.trans ?_
    rw [show (camp.prod fairSide).map shown = P1966.sideLaw ⊗ₘ Q from hQ', Measure.lintegral_compProd mf]
    rfl
  · have mr := rdr_measurable h6.2.1 mLf
    obtain ⟨κ, iκ, eκ, jκ⟩ := graph (μ := P1966.sideLaw) Q mr
    have std : ∀ U : Window, StandardBorelSpace (Fld U) := fun U => LQGMetric.standardBorelSpace_distOn U
    have e4 : P1966.sideLaw ⊗ₘ κ = P1966.sideLaw ⊗ₘ R := by
      rw [← jκ, ← hQ', ← jR]
      show ((camp.prod fairSide).map shown).map _ = _
      rw [Measure.map_map (measurable_fst.prodMk mr) shown_measurable]
      exact Measure.map_congr (k2.mono fun q hq => Prod.ext rfl ((hq q.2).2.trans (by rw [coin_eq])))
    have k3 : ∀ᵐ p ∂P1966.sideLaw ⊗ₘ Q, p ∈ {p : (Loop × Bool) × AuxiliaryField | p.2 ∉ N} ∩ {p | ∃ W, Occurs (walls false p.2) W ∧ W.loop = p.1.1 ∧ Zero4 (W.datum (sideOf W p.1.2))} := by
      rw [← hQ']
      exact (ae_map_iff shown_measurable.aemeasurable mG).2 (k2.mono fun q hq => (hq q.2).1)
    filter_upwards [hR, P1966.ae_markov e4, Measure.ae_ae_of_ae_compProd k3] with l a1 a2 a3
    refine ⟨a1.1, ?_, a3⟩
    rw [← a1.2, ← a2, eκ]

end CriticalFK.P1963
