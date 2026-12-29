import CriticalFK.P1964Loops
import CriticalFK.P1182
import CriticalFK.P1827Good
import CriticalFK.P1853Seen
import CriticalFK.P1855Pos

/-! P1964: **almost every J' is a good sample** (`sees_ae`), under `auxiliaryLaw`, under `signedPalm`, and under Q for almost every central loop
(`half_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1964
open S10 S08 P1942 ST3 I01

theorem sees_of {w : WallSample} (h : P1827.Good w) (ht : ∀ W, Occurs w.2 W → P1182.TreeAt (w, W) (liftAtWall w.1 W)) : Sees w.1 := by
  have hu : Enumerates (Wl w.1) (unmarked w.2) := by
    intro L
    rw [h.enum L]
    have one {S : WallSystem} (hS : ValidSystem false S) : {n | ∃ W, S n = some W ∧ W.loop = L.val}.encard ≤ 1 :=
      encard_le_one_iff.2 fun x y ⟨W, w1, w2⟩ ⟨W', w1', w2'⟩ => hS.2.1 x y W W' w1 w1' (w2.trans w2'.symm)
    have ne : {n | ∃ W, w.2 n = some W ∧ W.loop = L.val}.Nonempty ↔ {n | ∃ W, Wl w.1 n = some W ∧ W.loop = L.val}.Nonempty := by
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
  have hs0 {W V : S10.Wall} (e : SameWall W V) (s : Side) : W.side s = V.side s := by
    cases s
    · exact e.2.1
    · show W.loop.traceᶜ \ W.left = V.loop.traceᶜ \ V.left; rw [e.1, e.2.1]
  refine ⟨h.nice, Classical.epsilon_spec (p := Enumerates (Wl w.1)) ⟨_, hu⟩, fun V hV s => ?_⟩
  obtain ⟨W, hW, e⟩ := h.same.2 V hV
  obtain ⟨D, ⟨d1, d2, d3, d4⟩, r1, r2, r3⟩ := ht W hW s
  have e1 : sideWindow V s = sideWindow W s := by unfold sideWindow; rw [hs0 e]
  have e2 : V.datum s = W.datum s := by unfold Wall.datum; rw [e.2.2]
  have e3 : liftAtWall w.1 V = liftAtWall w.1 W := (P208.sameWall_liftAtWall e _).symm
  suffices H : (∀ a, a ≠ [] → P38.ActiveNode (sideWindow W s) (W.datum s) (sideField w.1 W s) a → ∃ V u, Occurs (Wl w.1) V ∧
      points (P38.nodeState (sideWindow W s) (W.datum s) (sideField w.1 W s) a).1 = pt ⁻¹' V.side u) ∧
      ∀ V, Occurs (Wl w.1) V → V.loop.trace ⊆ W.side s → ∃ a u, a ≠ [] ∧ P38.ActiveNode (sideWindow W s) (W.datum s) (sideField w.1 W s) a ∧
        points (P38.nodeState (sideWindow W s) (W.datum s) (sideField w.1 W s) a).1 = pt ⁻¹' V.side u by
    unfold sideField at H
    constructor
    · unfold sideField
      rw [e1, e2, e3]; exact H.1
    · unfold sideField
      rw [e1, e2, e3, ← hs0 e]; exact H.2
  have act (a : List ℕ) : D.tree.active a ↔ P38.ActiveNode (sideWindow W s) (W.datum s) (sideField w.1 W s) a :=
    ((r1 a).trans decide_eq_true_iff).trans (P38.s43_activeNode _ _ _ _)
  have pts (a : List ℕ) (ha : D.tree.active a) : points (P38.nodeState (sideWindow W s) (W.datum s) (sideField w.1 W s) a).1 = pt ⁻¹' D.tree.domain a := by
    rw [← P38.s43_nodeState]; exact r2 a ha
  refine ⟨fun a a0 ha => ?_, fun V' hV' ht' => ?_⟩
  · obtain ⟨X, t, x1, x2, -⟩ := d3 a a0 ((act a).2 ha)
    obtain ⟨Y, y1, y2⟩ := h.same.1 X x1
    refine ⟨Y, t, y1, ?_⟩
    rw [← hs0 y2, x2]
    exact pts a ((act a).2 ha)
  · obtain ⟨X, x1, x2⟩ := h.same.2 V' hV'
    obtain ⟨a, t, a1, a2, a3⟩ := d4 X x1 (by rw [x2.1]; exact ht')
    refine ⟨a, t, a1, (act a).1 a2, ?_⟩
    rw [← hs0 x2, a3]
    exact pts a a2

theorem inputs (hs : S43.U6_1a_signs) (hC : S02.CLE4SphereLaw) (h6 : P6_1) : P1761.WallInputs :=
  ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩

/-- **Almost every auxiliary field.** -/
theorem sees_ae (hs : S43.U6_1a_signs) (hC : S02.CLE4SphereLaw) (h6 : P6_1) : ∀ᵐ J ∂auxiliaryLaw, Sees J := by
  have H := inputs hs hC h6
  have hb := (h6.1 false).1
  have hG := P1761.gibbs H false _ hb
  refine P209.ae_marg (p := false) h6.1 ?_
  filter_upwards [P1827.coupled_good H hb, P1013.ae_wallCampbell_iff.1 (P1182.ae_tree hG)] with w h1 h2
  exact sees_of h1 h2

/-- Loops, counted loop, fair flag. -/
def loopsLaw : Measure (LoopCollection × Loop × Bool) := (cle4Law : Measure LoopCollection) ⊗ₘ (P170.countingKernel ×ₖ Kernel.const _ fairSide)
instance : SFinite loopsLaw := by unfold loopsLaw; infer_instance

theorem palm_eq : criticalDecoratedPalm = (ST2.Pcrit : Measure ST2.State).prod loopsLaw := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [criticalDecoratedPalm, P170.decorated_lintegral _ _ hf, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun s => ?_
  have hf' : Measurable fun x : LoopCollection × Loop × Bool => f (s, x) := hf.comp measurable_prodMk_left
  unfold loopsLaw
  rw [Measure.lintegral_compProd hf']
  refine lintegral_congr fun Γ => ?_
  rw [Kernel.prod_apply, Kernel.const_apply, lintegral_prod (fun y : Loop × Bool => f (s, Γ, y)) (hf'.comp measurable_prodMk_left).aemeasurable]
  rfl

instance palm_sfinite : SFinite criticalDecoratedPalm := by rw [palm_eq]; infer_instance

/-- **Transfer to `signedPalm`.** -/
theorem signed_ae (hC : S02.CLE4SphereLaw) (h6 : P6_1) {R : AuxiliaryField → Prop} (hR : ∀ᵐ J ∂auxiliaryLaw, R J) : ∃ N : Set AuxiliaryField,
    {J | ¬R J} ⊆ N ∧ MeasurableSet N ∧ ∀ᵐ y ∂signedPalm, y.2 ∉ N := by
  have hb := (h6.1 false).1
  have hf := P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel I01.fieldCompanionKernel := hf.1
  have : IsMarkovKernel P1853.seenKernel := Kernel.IsMarkovKernel.map _ measurable_fst
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hup := P644.Fair.Sym.image P644.Fair.up hC hb
  have hF := P644.Fair.up.measurable_F
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have h1 : ∀ᵐ J ∂auxiliaryLaw, J ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have a1 : ∀ᵐ w ∂preliminaryLaw false, w.1 ∉ N := by
    rw [← hb.2.1] at h1; exact ae_of_ae_map measurable_fst.aemeasurable h1
  have a2 : ∀ᵐ w ∂preliminaryLaw false, (P644.Fair.up.F w).1 ∉ N := by
    rw [← hup.2.1] at h1
    exact ae_of_ae_map hF.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h1)
  refine ⟨N, hN, hNm, ?_⟩
  have b1 : ∀ᵐ t ∂P705.baseLaw, ∀ᵐ w ∂I01.fieldCompanionKernel t, w.1 ∉ N ∧ (P644.Fair.up.F w).1 ∉ N :=
    (P705.companion_ae hf h6.1 (a1.and a2)).mono fun t ht => ht.mono fun w hw => hw.2
  -- the Palm measure lies over the base law
  have b2 : criticalDecoratedPalm.map (fun d => (d.1, d.2.1)) ≪ P705.baseLaw := by
    have m1 : Measurable fun d : DecoratedPalmPoint => (d.1, d.2.1) := by fun_prop
    have e : criticalDecoratedPalm.map (fun d => (d.1, d.2.1)) = (ST2.Pcrit : Measure ST2.State).prod (loopsLaw.map Prod.fst) := by
      rw [palm_eq]
      conv_rhs => rw [← Measure.map_id (μ := (ST2.Pcrit : Measure ST2.State)), Measure.map_prod_map _ _ measurable_id measurable_fst]
      rfl
    rw [e]
    refine Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl (Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_)
    rw [Measure.map_apply measurable_fst hA, loopsLaw, Measure.compProd_apply (measurable_fst hA)]
    refine (lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun Γ hΓ => ?_)).trans lintegral_zero
    exact measure_mono_null (fun x hx => hΓ hx) measure_empty
  have b3 := ae_of_ae_map (by fun_prop : Measurable fun d : DecoratedPalmPoint => (d.1, d.2.1)).aemeasurable (b2.ae_le b1)
  refine (Measure.ae_compProd_iff (measurable_snd hNm.compl)).2 (b3.mono fun d hd => ?_)
  have hp : Measurable (P705.paintTarget (tgt d)) :=
    P705.paintTarget_measurable.comp (f := fun w : WallSample => (tgt d, w)) measurable_prodMk_left
  rw [Kernel.comap_apply, P1853.seenKernel, Kernel.map_apply _ measurable_fst, P705.targetKernel_apply]
  refine (ae_map_iff measurable_fst.aemeasurable hNm.compl).2 ((ae_map_iff hp.aemeasurable (measurable_fst hNm.compl)).2 ?_)
  refine hd.mono fun w hw => ?_
  obtain ⟨c1, c2⟩ := hw
  rw [← P1761.flip_eq] at c2
  show (P705.paintTarget (tgt d) w).1 ∉ N
  unfold P705.paintTarget
  split_ifs
  exacts [c1, c2]

/-- **Under Q**, for almost every central loop with its flag. -/
theorem half_ae {Q : Kernel (Loop × Bool) AuxiliaryField} (hQ : IsHalves Q) {N : Set AuxiliaryField} (hN : MeasurableSet N)
    (h : ∀ᵐ y ∂signedPalm, y.2 ∉ N) : ∀ᵐ c ∂criticalDecoratedPalm.map (fun d => d.2.2), ∀ᵐ J ∂Q c, J ∉ N := by
  have := hQ.markov
  have m1 : Measurable fun y : DecoratedPalmPoint × AuxiliaryField => ((y.1.1, y.1.2.2), y.2) := by fun_prop
  have h1 : ∀ᵐ z ∂signedPalm.map (fun y => ((y.1.1, y.1.2.2), y.2)), z.2 ∉ N :=
    (ae_map_iff m1.aemeasurable (measurable_snd hN.compl)).2 h
  rw [hQ.given] at h1
  have h2 := Measure.ae_ae_of_ae_compProd h1
  have m2 : Measurable fun d : DecoratedPalmPoint => (d.1, d.2.2) := by fun_prop
  have h3 := ae_of_ae_map m2.aemeasurable h2
  have mS : MeasurableSet {c : Loop × Bool | ∀ᵐ J ∂Q c, J ∉ N} := by
    have e : {c : Loop × Bool | ∀ᵐ J ∂Q c, J ∉ N} = {c | Q c N = 0} := by
      ext c; exact measure_eq_zero_iff_ae_notMem.symm
    rw [e]
    exact Q.measurable_coe hN (measurableSet_singleton 0)
  exact (ae_map_iff (by fun_prop : Measurable fun d : DecoratedPalmPoint => d.2.2).aemeasurable mS).2 h3

end CriticalFK.P1964
