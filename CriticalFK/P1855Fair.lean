import CriticalFK.P1855Toss
import CriticalFK.P1855Assemble
import CriticalFK.P1855Words

/-! P1855: **the directions of J' against J are fair coins given marked sphere, height and J** (`fairBits_of`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855.Fair
open S10 P203 P1243
open K13 (Input Data Sphered IsExploration OnSphere fieldPair fieldPair_measurable frame framed)

variable {S : WallSystem} {κ : Measure WallSample} [IsProbabilityMeasure κ] {A B : Code → Set ST3.Loop}

abbrev field (w : WallSample) : WallSystem := walls false w.1

theorem toss_law (mw : Measurable (walls false)) (hfam : ∀ S, Clear S → ∀ F G : Finset ST3.Loop, (∀ L ∈ F ∪ G, Has S L) → Disjoint F G →
      ∃ i, ∀ L, Has S L → ((L ∈ A i ↔ L ∈ F) ∧ (L ∈ B i ↔ L ∈ G)))
    (hκ : ∀ i k, κ {w | w.2 ∈ E1 (A i) (B i) k} = (1 / 2 : ℝ≥0∞) ^ k * κ {w | w.2 ∈ E0 (A i) (B i) k}) (hS : Clear S)
    (hT : ∀ᵐ w ∂κ, Draw S (field w) w.2) : (κ.prod P1759.coins).map (fun p => toss S (field p.1) p.2) = P1759.coins := by
  have iC : IsProbabilityMeasure P1759.coins := by unfold P1759.coins; infer_instance
  have m : Measurable fun p : WallSample × (ℕ → Bool) => toss S (field p.1) p.2 :=
    toss_measurable.comp ((measurable_const.prodMk (mw.comp measurable_fst.fst)).prodMk measurable_snd)
  have iM : IsProbabilityMeasure ((κ.prod P1759.coins).map fun p => toss S (field p.1) p.2) := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  have key : ∀ (s : Finset ℕ) (ε : ℕ → Bool), (κ.prod P1759.coins).map (fun p => toss S (field p.1) p.2) {c | ∀ i ∈ s, c i = ε i} = P1759.coins {c | ∀ i ∈ s, c i = ε i} := by
    intro s ε
    have mc : MeasurableSet {c : ℕ → Bool | ∀ i ∈ s, c i = ε i} := by
      have e : {c : ℕ → Bool | ∀ i ∈ s, c i = ε i} = ⋂ i ∈ s, {c | c i = ε i} := by ext; simp
      rw [e]
      exact Finset.measurableSet_biInter s fun i _ => measurable_pi_apply (X := fun _ : ℕ => Bool) i (measurableSet_singleton (ε i))
    rw [Measure.map_apply m mc]
    let s1 := s.filter fun n => (S n).isSome = true
    let s2 := s.filter fun n => ¬(S n).isSome = true
    have e : (fun p : WallSample × (ℕ → Bool) => toss S (field p.1) p.2) ⁻¹' {c | ∀ i ∈ s, c i = ε i} =
        {w | ∀ n ∈ s1, decide (Agr S (field w) n) = ε n} ×ˢ {c | ∀ n ∈ s2, c n = ε n} := by
      ext ⟨w, c⟩
      constructor
      · intro h
        refine ⟨fun n hn => ?_, fun n hn => ?_⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
          have h3 : toss S (field w) c n = ε n := h n h1
          unfold toss at h3; rwa [ite_eq_left h2] at h3
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
          have h3 : toss S (field w) c n = ε n := h n h1
          unfold toss at h3; rwa [ite_eq_right h2] at h3
      · rintro ⟨h1, h2⟩ n hn
        change toss S (field w) c n = ε n
        unfold toss
        by_cases h : (S n).isSome = true
        · rw [ite_eq_left h]; exact h1 n (Finset.mem_filter.2 ⟨hn, h⟩)
        · rw [ite_eq_right h]; exact h2 n (Finset.mem_filter.2 ⟨hn, h⟩)
    rw [e, Measure.prod_prod, slots_law (T := field) hfam hκ hS hT s1 (fun n hn => (Finset.mem_filter.1 hn).2) ε, coins_cylinder, coins_cylinder, ← pow_add]
    congr 1
    exact Finset.card_filter_add_card_filter_not _
  refine (Measure.isProjectiveLimit_infinitePi _).unique ?_ |>.symm
  intro s
  refine Eq.trans ?_ (Measure.infinitePi_map_restrict (μ := fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure) (I := s))
  refine Measure.ext_of_singleton fun δ : s → Bool => ?_
  have mr : Measurable (s.restrict : (ℕ → Bool) → s → Bool) := Finset.measurable_restrict s
  refine (Measure.map_apply mr (measurableSet_singleton δ)).trans (Eq.trans ?_ (Measure.map_apply mr (measurableSet_singleton δ)).symm)
  have e : (s.restrict : (ℕ → Bool) → s → Bool) ⁻¹' ({δ} : Set (s → Bool)) = {c : ℕ → Bool | ∀ i ∈ s, c i = (fun n => if h : n ∈ s then δ ⟨n, h⟩ else false) i} := by
    ext c
    constructor
    · rintro h i hi
      have h' : (s.restrict : (ℕ → Bool) → s → Bool) c = δ := h
      simp only [hi, dite_true]
      rw [← h']; rfl
    · intro h
      refine mem_singleton_iff.2 (funext fun i => ?_)
      have h1 := h i.1 i.2
      simp only [i.2, dite_true] at h1
      exact h1
  rw [e]; exact key s _

/-- A good colour: everything about J' is known from the loops of the sphere. -/
theorem draw_of {s : S09.SphereMarked} {w w' : WallSample} (h : P1827.Painted .marks s w) (h' : P1827.Painted .marks s w') : Draw (field w) (field w') w'.2 := by
  refine ⟨⟨h'.good.nice.valid false, h'.good.nice.noPole false⟩, fun L => ⟨?_, ?_⟩, h'.good.valid, h'.good.same⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨i, hi⟩ := P1827.loop_of_wall h' hW
    obtain ⟨V, hV, e⟩ := P1827.wall_of_loop h i
    exact ⟨V, hV, e.trans hi.symm⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨i, hi⟩ := P1827.loop_of_wall h hW
    obtain ⟨V, hV, e⟩ := P1827.wall_of_loop h' i
    exact ⟨V, hV, e.trans hi.symm⟩

/-- **The conditional law, for almost every sphere.** -/
theorem painted_toss (H : P1761.WallInputs) (h9 : CriticalFK.S08.P5_9) (M : P1758.MapInputs) {Ω : Type} [MeasurableSpace Ω] {x : I01.RawSurfaceData Ω}
    (hx : I01.IsSurface .free x) [IsMarkovKernel (P705.paintedKernel .marks)] : ∀ᵐ v ∂I01.inputLaw x,
      ∀ᵐ w ∂P705.paintedKernel .marks v.2.1.1, ((P705.paintedKernel .marks v.2.1.1).prod P1759.coins).map (fun p => toss (field w) (field p.1) p.2) = P1759.coins := by
  have mw : Measurable (walls false) := (H.six.2.1 false).1.1
  obtain ⟨A, B, hAB, hfam⟩ := exists_family
  have hΛ := K13.surface_onSphere hx
  have ms : Measurable fun v : Input => v.2.1.1 := by fun_prop
  have h1 : ∀ᵐ s ∂S09.sphereMarkedLaw, ∀ i k, P705.paintedKernel .marks s {w | w.2 ∈ E1 (A i) (B i) k} =
      (1 / 2 : ℝ≥0∞) ^ k * P705.paintedKernel .marks s {w | w.2 ∈ E0 (A i) (B i) k} :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => painted_pair H M (hAB i).1 (hAB i).2.1 (hAB i).2.2.1 (hAB i).2.2.2.1 (hAB i).2.2.2.2 k
  have h2 := ae_of_ae_map ms.aemeasurable (hΛ.ae_le h1)
  have h3 : ∀ᵐ v ∂I01.inputLaw x, ∀ᵐ w ∂P705.paintedKernel .marks v.2.1.1, P1827.Painted .marks v.2.1.1 w := by
    obtain ⟨N, -, a, b⟩ := P1889.painted_core H h9
    exact (ae_of_ae_map ms.aemeasurable (hΛ.ae_le b)).mono fun v hv => hv.mono fun w hw => ⟨a w hw.1.1, hw.1.2, hw.2⟩
  filter_upwards [h2, h3] with v a b
  filter_upwards [b] with w hw
  exact toss_law mw hfam a ⟨hw.good.nice.valid false, hw.good.nice.noPole false⟩ (b.mono fun w' hw' => draw_of hw hw')

/-! ### The coins of the exploration -/

theorem fieldPair_lintegral (v : Input) {G : Sphered × AuxiliaryField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p ∂fieldPair v = ∫⁻ w, G (v.2.1, w.1) ∂P705.paintedKernel .marks v.2.1.1 := by
  have mp : Measurable fun w => K13.paintSample (frame v.2.1.1.1) v.2.1.1 w :=
    (P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := v.2.1.1))
  have mw : Measurable fun w => ((v.2.1, (K13.paintSample (frame v.2.1.1.1) v.2.1.1 w).1) : Sphered × AuxiliaryField) := measurable_const.prodMk mp.fst
  have mG : Measurable fun w : WallSample => G (v.2.1, w.1) := hG.comp (measurable_const.prodMk measurable_fst)
  unfold fieldPair
  rw [lintegral_map hG mw, P705.paintedKernel_apply]
  exact (lintegral_map (f := fun w : WallSample => G (v.2.1, w.1)) mG mp).symm

/-- The bits, in Borel form. -/
def tossOf (p : (I01.FieldInput × Data) × (ℕ → Bool)) : ℕ → Bool := toss (field p.1.1.2) (walls false p.1.2.1.1.1) p.2

theorem tossOf_measurable (mw : Measurable (walls false)) : Measurable tossOf :=
  toss_measurable.comp (((mw.comp measurable_fst.fst.snd.fst).prodMk (mw.comp measurable_fst.snd.fst.fst.fst)).prodMk measurable_snd)

theorem coins_ennreal_measurable {X : Type*} [MeasurableSpace X] {f : X → WallSystem × WallSystem} (hf : Measurable f) {b : Set (ℕ → Bool)}
    (hb : MeasurableSet b) : Measurable fun x => P1759.coins {c | toss (f x).1 (f x).2 c ∈ b} := by
  have iC : IsProbabilityMeasure P1759.coins := by unfold P1759.coins; infer_instance
  have m : MeasurableSet {p : X × (ℕ → Bool) | toss (f p.1).1 (f p.1).2 p.2 ∈ b} :=
    (toss_measurable.comp ((hf.comp measurable_fst).prodMk measurable_snd)) hb
  exact measurable_measure_prodMk_left m

/-- **The law of field and Borel bits.** -/
theorem toss_joint (H : P1761.WallInputs) (h9 : CriticalFK.S08.P5_9) (M : P1758.MapInputs) {Ω : Type} [MeasurableSpace Ω] {x : I01.RawSurfaceData Ω}
    (hx : I01.IsSurface .free x) [IsMarkovKernel (P705.paintedKernel .marks)] [IsProbabilityMeasure (I01.inputLaw x)] {q : Kernel Input Data}
    (hq : IsExploration q (I01.inputLaw x)) :
    ((trial (I01.inputLaw x) q).prod P1759.coins).map (fun p => (castOf p.1, tossOf p)) = ((trial (I01.inputLaw x) q).map castOf).prod P1759.coins := by
  have mw : Measurable (walls false) := (H.six.2.1 false).1.1
  have hm := hq.markov
  have iC : IsProbabilityMeasure P1759.coins := by unfold P1759.coins; infer_instance
  have iT : IsProbabilityMeasure (trial (I01.inputLaw x) q) := trial_prob hm
  have mt := tossOf_measurable mw
  have mj : Measurable fun p : (I01.FieldInput × Data) × (ℕ → Bool) => (castOf p.1, tossOf p) := (castOf_measurable.comp measurable_fst).prodMk mt
  have iM : IsProbabilityMeasure (((trial (I01.inputLaw x) q).prod P1759.coins).map fun p => (castOf p.1, tossOf p)) :=
    (Measure.isProbabilityMeasure_map_iff mj.aemeasurable).2 inferInstance
  refine Measure.ext_prod fun {a b} ha hb => ?_
  rw [Measure.prod_prod, Measure.map_apply mj (ha.prod hb), Measure.map_apply castOf_measurable ha, Measure.prod_apply (mj (ha.prod hb))]
  let g : WallSample × AuxiliaryField → ℝ≥0∞ := fun y => P1759.coins {c | toss (field y.1) (walls false y.2) c ∈ b}
  have mg : Measurable g := coins_ennreal_measurable (f := fun y : WallSample × AuxiliaryField => (field y.1, walls false y.2))
    ((mw.comp measurable_fst.fst).prodMk (mw.comp measurable_snd)) hb
  let F : Cast × Data → ℝ≥0∞ := fun y => a.indicator (fun _ => g (y.1.2, y.2.1.1.1)) y.1
  have mF : Measurable F := by
    have e : F = ({y : Cast × Data | y.1 ∈ a}).indicator fun y => g (y.1.2, y.2.1.1.1) := by
      funext y; simp only [F, indicator]; rfl
    rw [e]
    exact (mg.comp (measurable_fst.snd.prodMk measurable_snd.fst.fst.fst)).indicator (measurable_fst ha)
  have e1 : ∫⁻ r, P1759.coins (Prod.mk r ⁻¹' ((fun p : (I01.FieldInput × Data) × (ℕ → Bool) => (castOf p.1, tossOf p)) ⁻¹' a ×ˢ b)) ∂trial (I01.inputLaw x) q =
      ∫⁻ r, F (castOf r, r.2) ∂trial (I01.inputLaw x) q := by
    refine lintegral_congr fun r => ?_
    by_cases h : castOf r ∈ a
    · simp only [F, indicator_of_mem h]
      refine congrArg _ (ext fun c => ?_)
      exact ⟨fun h1 => h1.2, fun h1 => ⟨h, h1⟩⟩
    · simp only [F, indicator_of_notMem h]
      refine measure_mono_null (fun c hc => ?_) (measure_empty (μ := P1759.coins))
      exact h hc.1
  have e2 : trial (I01.inputLaw x) q (castOf ⁻¹' a) = ∫⁻ r, a.indicator 1 (castOf r) ∂trial (I01.inputLaw x) q :=
    (lintegral_indicator_one (castOf_measurable ha)).symm
  -- both as integrals over the sphere and two draws
  let G : Sphered × AuxiliaryField → ℝ≥0∞ := fun y => ∫⁻ w, a.indicator (fun _ => g (w, y.2)) (y.1, w) ∂P705.paintedKernel .marks y.1.1
  have mG0 : Measurable fun y : (Sphered × AuxiliaryField) × WallSample => a.indicator (fun _ => g (y.2, y.1.2)) (y.1.1, y.2) := by
    have e : (fun y : (Sphered × AuxiliaryField) × WallSample => a.indicator (fun _ => g (y.2, y.1.2)) (y.1.1, y.2)) =
        ({y : (Sphered × AuxiliaryField) × WallSample | ((y.1.1, y.2) : Cast) ∈ a}).indicator fun y => g (y.2, y.1.2) := by
      funext y; simp only [indicator]; rfl
    rw [e]
    exact (mg.comp (measurable_snd.prodMk measurable_fst.snd)).indicator ((measurable_fst.fst.prodMk measurable_snd) ha)
  have mG : Measurable G := mG0.lintegral_kernel_prod_right' (κ := (P705.paintedKernel .marks).comap (fun y : Sphered × AuxiliaryField => y.1.1) (by fun_prop))
  have mr : Measurable fun r : Input × Data => (r.1.2.1, r.2.1.1.1) := measurable_fst.snd.fst.prodMk measurable_snd.fst.fst.fst
  have e3 : ∫⁻ r, F (castOf r, r.2) ∂trial (I01.inputLaw x) q = ∫⁻ v, ∫⁻ w', G (v.2.1, w'.1) ∂P705.paintedKernel .marks v.2.1.1 ∂I01.inputLaw x := by
    rw [trial_lintegral hm mF]
    refine (lintegral_map mG mr).symm.trans ?_
    have h : (I01.inputLaw x ⊗ₘ q).map (fun r => (r.1.2.1, r.2.1.1.1)) = (I01.inputLaw x).bind fieldPair := hq.field
    rw [h, Measure.lintegral_bind fieldPair_measurable.aemeasurable mG.aemeasurable]
    exact lintegral_congr fun v => fieldPair_lintegral v mG
  let I : Cast × Data → ℝ≥0∞ := fun y => a.indicator 1 y.1
  have mI : Measurable I := (measurable_one.indicator ha).comp measurable_fst
  have e4 : ∫⁻ r, a.indicator 1 (castOf r) ∂trial (I01.inputLaw x) q =
      ∫⁻ v, ∫⁻ w, a.indicator 1 ((v.2.1, w) : Cast) ∂P705.paintedKernel .marks v.2.1.1 ∂I01.inputLaw x := by
    have h := trial_lintegral (Λ := I01.inputLaw x) hm mI
    have mi : Measurable fun v : Input => ∫⁻ w, a.indicator 1 ((v.2.1, w) : Cast) ∂P705.paintedKernel .marks v.2.1.1 := by
      have m0 : Measurable fun y : Input × WallSample => a.indicator (1 : Cast → ℝ≥0∞) ((y.1.2.1, y.2) : Cast) :=
        (measurable_one.indicator ha).comp (measurable_fst.snd.fst.prodMk measurable_snd)
      exact m0.lintegral_kernel_prod_right' (κ := (P705.paintedKernel .marks).comap (fun v : Input => v.2.1.1) (by fun_prop))
    refine h.trans ?_
    refine (lintegral_map (f := fun v : Input => ∫⁻ w, a.indicator 1 ((v.2.1, w) : Cast) ∂P705.paintedKernel .marks v.2.1.1) mi measurable_fst).symm.trans ?_
    rw [← Measure.fst, Measure.fst_compProd]
  rw [e1, e2, e3, e4]
  have e5 : ∀ᵐ v ∂I01.inputLaw x, ∫⁻ w', G (v.2.1, w'.1) ∂P705.paintedKernel .marks v.2.1.1 =
      (∫⁻ w, a.indicator 1 ((v.2.1, w) : Cast) ∂P705.paintedKernel .marks v.2.1.1) * P1759.coins b := by
    filter_upwards [painted_toss H h9 M hx] with v hv
    let κ := P705.paintedKernel .marks v.2.1.1
    have m2 : Measurable fun y : WallSample × WallSample => a.indicator (fun _ => g (y.2, y.1.1)) ((v.2.1, y.2) : Cast) :=
      mG0.comp ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_snd)
    have h1 : ∫⁻ w', G (v.2.1, w'.1) ∂κ = ∫⁻ w, ∫⁻ w', a.indicator (fun _ => g (w, w'.1)) ((v.2.1, w) : Cast) ∂κ ∂κ :=
      lintegral_lintegral_swap (μ := κ) (ν := κ) (f := fun (w' w : WallSample) => a.indicator (fun _ => g (w, w'.1)) ((v.2.1, w) : Cast)) m2.aemeasurable
    have mi : Measurable fun w : WallSample => a.indicator (1 : Cast → ℝ≥0∞) ((v.2.1, w) : Cast) :=
      (measurable_one.indicator ha).comp (measurable_const.prodMk measurable_id)
    rw [h1, ← lintegral_mul_const _ mi]
    refine lintegral_congr_ae (hv.mono fun w hw => ?_)
    dsimp only
    by_cases h : ((v.2.1, w) : Cast) ∈ a
    · simp only [indicator_of_mem h, Pi.one_apply, one_mul]
      have m3 : Measurable fun p : WallSample × (ℕ → Bool) => toss (field w) (field p.1) p.2 :=
        toss_measurable.comp ((measurable_const.prodMk (mw.comp measurable_fst.fst)).prodMk measurable_snd)
      rw [← hw, Measure.map_apply m3 hb, Measure.prod_apply (m3 hb)]
      rfl
    · simp only [indicator_of_notMem h, lintegral_zero, zero_mul]
  rw [lintegral_congr_ae e5, lintegral_mul_const]
  have m0 : Measurable fun y : Input × WallSample => a.indicator (1 : Cast → ℝ≥0∞) ((y.1.2.1, y.2) : Cast) :=
    (measurable_one.indicator ha).comp (measurable_fst.snd.fst.prodMk measurable_snd)
  exact m0.lintegral_kernel_prod_right' (κ := (P705.paintedKernel .marks).comap (fun v : Input => v.2.1.1) (by fun_prop))

/-- The Borel bits are the bits. -/
theorem bits_eq {p : (I01.FieldInput × Data) × (ℕ → Bool)} (h : P209.Nice p.1.1.2.1) (h' : P209.Nice p.1.2.1.1.1) : bitsOf p = tossOf p := by
  have c1 : Clear (field p.1.1.2) := ⟨h.valid false, h.noPole false⟩
  have c2 : Clear (walls false p.1.2.1.1.1) := ⟨h'.valid false, h'.noPole false⟩
  funext n
  change (if (walls false p.1.1.2.1 n).isSome then decide (P1759.agrees (K13.frameOf p.1) n) else p.2 n) = toss (field p.1.1.2) (walls false p.1.2.1.1.1) p.2 n
  unfold toss
  by_cases hn : (walls false p.1.1.2.1 n).isSome = true
  · rw [ite_eq_left hn, ite_eq_left (show (field p.1.1.2 n).isSome = true from hn)]
    exact decide_eq_decide.2 (agr_iff c1 c2 n hn).symm
  · rw [ite_eq_right hn, ite_eq_right (show ¬(field p.1.1.2 n).isSome = true from hn)]

/-- **The directions of J' against J are fair coins.** -/
theorem fairBits_of (H : P1761.WallInputs) (h9 : CriticalFK.S08.P5_9) (M : P1758.MapInputs) {Ω : Type} [MeasurableSpace Ω] {x : I01.RawSurfaceData Ω}
    (hx : I01.IsSurface .free x) [IsMarkovKernel (P705.paintedKernel .marks)] [IsProbabilityMeasure (I01.inputLaw x)] {q : Kernel Input Data}
    (hq : IsExploration q (I01.inputLaw x)) : FairBits (I01.inputLaw x) q := by
  have mw : Measurable (walls false) := (H.six.2.1 false).1.1
  have hm := hq.markov
  have iT : IsProbabilityMeasure (trial (I01.inputLaw x) q) := trial_prob hm
  have h1 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J := P209.ae_nice P201.U6_1a_new H.six.1 H.six.2.1 H.six.2.2.2.1
  have a1 : ∀ᵐ r ∂trial (I01.inputLaw x) q, P209.Nice r.2.1.1.1 := trial_ae (Λ := I01.inputLaw x) hm (P1853.field_ae H.cle H.six h1 (K13.surface_onSphere hx) hq)
  have a2 : ∀ᵐ r ∂trial (I01.inputLaw x) q, P209.Nice r.1.2.1 := by
    have b1 : ∀ᵐ s ∂P1761.painted (I01.inputLaw x), P209.Nice s.2.1 := P1761.painted_aux H.cle H.six.1 hx h1
    have b2 : (trial (I01.inputLaw x) q).map Prod.fst = P1761.painted (I01.inputLaw x) := Measure.fst_compProd _ _
    rw [← b2] at b1
    exact ae_of_ae_map measurable_fst.aemeasurable b1
  have hb : ∀ᵐ p ∂(trial (I01.inputLaw x) q).prod P1759.coins, (castOf p.1, tossOf p) = (castOf p.1, bitsOf p) := by
    have a3 : ∀ᵐ p ∂(trial (I01.inputLaw x) q).prod P1759.coins, _ := Measure.quasiMeasurePreserving_fst.ae (a1.and a2)
    exact a3.mono fun p hp => by rw [bits_eq hp.2 hp.1]
  have mj : Measurable fun p : (I01.FieldInput × Data) × (ℕ → Bool) => (castOf p.1, tossOf p) :=
    (castOf_measurable.comp measurable_fst).prodMk (tossOf_measurable mw)
  exact ⟨mj.aemeasurable.congr hb, (Measure.map_congr hb).symm.trans (toss_joint H h9 M hx hq)⟩

end CriticalFK.P1855.Fair
#print axioms CriticalFK.P1855.Fair.fairBits_of
