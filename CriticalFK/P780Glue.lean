import CriticalFK.P623Plan
import CriticalFK.P780Loops
import CriticalFK.P780Disks
import CriticalFK.P637FanField

/-! P780: the coupling of the pair of disks and the coupling of the normalized sphere are put
together over their common field; then the loops are transported by the sampled mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P780
open S49 ST3

local instance : PolishSpace LoopCollection := collection_polish
local instance : PolishSpace Loop := loop_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

theorem standard_rec : StandardBorelSpace (Rec deletedPlane) := by
  have h1 : StandardBorelSpace LoopCollection := inferInstance
  have h2 : StandardBorelSpace Loop := inferInstance
  have h3 : StandardBorelSpace Rim := inferInstance
  have h4 : StandardBorelSpace Core := inferInstance
  infer_instance

/-- The area window. -/
def win1 : Set CField := {h | (mass 2 h).toReal ∈ Icc 1 (Real.exp 1)}
theorem measurableSet_win1 : MeasurableSet win1 := P602.measurable_massReal measurableSet_Icc

/-- The windowed cut, read through field, loops and counted loop. -/
theorem window_lintegral {J : Measure (Rec deletedPlane)} (H : SphereCut J)
    {g : (CField × LoopCollection) × Loop → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r in {r | areaOf r ∈ Icc 1 (Real.exp 1)}, g r.1 ∂J =
      ∫⁻ h in win1, ∫⁻ p, g ((h, p.1), p.2) ∂countedLaw ∂twoEnded := by
  let S : Set ((CField × LoopCollection) × Loop) := {y | y.1.1 ∈ win1}
  have mS : MeasurableSet S := measurable_fst.fst measurableSet_win1
  have hk := P793.measurable_base (W := deletedPlane) H.count
  have hi : Measurable (S.indicator g) := hg.indicator mS
  have e1 : ∫⁻ r in {r | areaOf r ∈ Icc 1 (Real.exp 1)}, g r.1 ∂J =
      ∫⁻ y, S.indicator g y ∂J.map Prod.fst := by
    have m0 : MeasurableSet {r : Rec deletedPlane | areaOf r ∈ Icc 1 (Real.exp 1)} :=
      mS.preimage (measurable_fst : Measurable (Prod.fst : Rec deletedPlane → _))
    rw [lintegral_map hi measurable_fst, ← lintegral_indicator m0]
    rfl
  rw [e1, H.base, Measure.lintegral_bind hk.aemeasurable hi.aemeasurable, lintegral_prod]
  swap
  · exact ((Measure.measurable_lintegral hi).comp hk).aemeasurable
  rw [← lintegral_indicator measurableSet_win1]
  refine lintegral_congr fun h => ?_
  by_cases hh : h ∈ win1
  · have g1 : Measurable fun p : LoopCollection × Loop => g ((h, p.1), p.2) :=
      hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    rw [indicator_of_mem hh, counted_lintegral g1]
    refine lintegral_congr fun Γ => ?_
    rw [lintegral_map hi measurable_prodMk_left]
    exact lintegral_congr fun L => indicator_of_mem (show ((h, Γ), L) ∈ S from hh) g
  · rw [indicator_of_notMem hh]
    refine (lintegral_congr fun Γ => ?_).trans lintegral_zero
    rw [lintegral_map hi measurable_prodMk_left]
    exact (lintegral_congr fun L => indicator_of_notMem (show ((h, Γ), L) ∉ S from hh) g).trans
      lintegral_zero

/-- Almost sure properties of the field. -/
theorem field_ae {J : Measure (Rec deletedPlane)} (H : SphereCut J) {p : CField → Prop}
    (h : ∀ᵐ k ∂twoEnded.restrict win1, p k) :
    ∀ᵐ r ∂J.restrict {r | areaOf r ∈ Icc 1 (Real.exp 1)}, p r.1.1.1 := by
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have mg : Measurable fun y : (CField × LoopCollection) × Loop => N.indicator (1 : CField → ℝ≥0∞) y.1.1 :=
    (measurable_one.indicator mN).comp measurable_fst.fst
  have e := window_lintegral H mg
  have z : ∫⁻ k in win1, ∫⁻ _, N.indicator (1 : CField → ℝ≥0∞) k ∂countedLaw ∂twoEnded = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with k hk
    simp [hk]
  have mr : Measurable fun r : Rec deletedPlane => N.indicator (1 : CField → ℝ≥0∞) r.1.1.1 :=
    mg.comp measurable_fst
  rw [z, lintegral_eq_zero_iff mr] at e
  filter_upwards [e] with r hr
  by_contra hc
  have : r.1.1.1 ∈ N := hN hc
  simp [this] at hr

/-- Almost sure properties of the loops. -/
theorem loops_ae {J : Measure (Rec deletedPlane)} (H : SphereCut J) {p : LoopCollection → Prop}
    (h : ∀ᵐ Γ ∂S49.whole, p Γ) :
    ∀ᵐ r ∂J.restrict {r | areaOf r ∈ Icc 1 (Real.exp 1)}, p r.1.1.2 := by
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have mi : Measurable (N.indicator (1 : LoopCollection → ℝ≥0∞)) := measurable_one.indicator mN
  have mg : Measurable fun y : (CField × LoopCollection) × Loop =>
      N.indicator (1 : LoopCollection → ℝ≥0∞) y.1.2 := mi.comp measurable_fst.snd
  have e := window_lintegral H mg
  have z : ∫⁻ p, N.indicator (1 : LoopCollection → ℝ≥0∞) p.1 ∂countedLaw = 0 := by
    have m1 : Measurable fun p : LoopCollection × Loop => N.indicator (1 : LoopCollection → ℝ≥0∞) p.1 :=
      mi.comp measurable_fst
    rw [counted_lintegral m1]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with Γ hΓ
    simp [hΓ]
  simp only [z, lintegral_zero] at e
  have mr : Measurable fun r : Rec deletedPlane => N.indicator (1 : LoopCollection → ℝ≥0∞) r.1.1.2 :=
    mg.comp measurable_fst
  rw [lintegral_eq_zero_iff mr] at e
  filter_upwards [e] with r hr
  by_contra hc
  have : r.1.1.2 ∈ N := hN hc
  simp [this] at hr

/-- `basedPalm` as an iterated integral. -/
theorem based_lintegral (hN : S49.LoopNames) {f : S08.DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂P623.basedPalm =
      ∫⁻ x, ∫⁻ p, f (x, p.1, p.2, false) ∂countedLaw ∂(ST2.Pcrit : Measure ST2.State) := by
  have e : (ST3.cle4Law : Measure LoopCollection) = S49.whole := by
    rw [← hN.2.2.2]; rfl
  let κ : Kernel (ST2.State × LoopCollection) S08.DecoratedPalmPoint :=
    ((Kernel.deterministic (id : ST2.State × LoopCollection → _) measurable_id) ×ₖ
      ((P612.countKernel P613.measurable_counting_around).comap Prod.snd measurable_snd)).map
        (fun y => (y.1.1, y.1.2, y.2, false))
  have mr : Measurable fun y : (ST2.State × LoopCollection) × Loop =>
      ((y.1.1, y.1.2, y.2, false) : S08.DecoratedPalmPoint) := by fun_prop
  have hκ : (fun x : ST2.State × LoopCollection =>
      ((S08.loopCounting x.2).restrict {L | S08.surroundsZero L}).map
        fun L => ((x.1, x.2, L, false) : S08.DecoratedPalmPoint)) = κ := by
    funext x
    rw [Kernel.map_apply _ mr, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
      Measure.map_map mr measurable_prodMk_left]
    rfl
  have mk : Measurable fun x : ST2.State × LoopCollection =>
      ((S08.loopCounting x.2).restrict {L | S08.surroundsZero L}).map
        fun L => ((x.1, x.2, L, false) : S08.DecoratedPalmPoint) := hκ ▸ κ.measurable
  unfold P623.basedPalm
  rw [Measure.lintegral_bind mk.aemeasurable hf.aemeasurable, e, lintegral_prod]
  swap
  · exact ((Measure.measurable_lintegral hf).comp mk).aemeasurable
  refine lintegral_congr fun x => ?_
  have m1 : Measurable fun p : LoopCollection × Loop => f (x, p.1, p.2, false) :=
    hf.comp (by fun_prop)
  rw [counted_lintegral m1]
  refine lintegral_congr fun Γ => ?_
  rw [lintegral_map hf (by fun_prop)]
  rfl

/-- The samples: cut, pair with its loops, mark, state. -/
abbrev Smp := (Rec deletedPlane × S08.QuantumPair × (Bool → LoopCollection)) × (ℂ × ST2.State)

/-- The normalized record without charts. -/
def bare (s : Smp) : P623.BareCut :=
  ((s.2.2, mapCollection (dil s.2.1).symm s.1.1.1.1.2, s.1.1.1.2.map (dil s.2.1).symm, false), s.1.2)

theorem measurable_bare : Measurable bare := by
  have ma : Measurable fun s : Smp => s.2.1 := measurable_snd.fst
  exact ((measurable_snd.snd).prodMk ((measurable_loops.comp (ma.prodMk measurable_fst.fst.fst.fst.snd)).prodMk
    ((measurable_loop.comp (ma.prodMk measurable_fst.fst.fst.snd)).prodMk measurable_const))).prodMk
      measurable_fst.snd

theorem seen_back {a : ℂ} (Γ : LoopCollection) (L : Loop) :
    SeenThrough (dil a) Γ (mapCollection (dil a).symm Γ) L (L.map (dil a).symm) := by
  obtain ⟨e, he⟩ := mapCollection_spec (dil a).symm Γ
  have h (K : Loop) : dil a '' (K.map (dil a).symm).trace = K.trace := by
    rw [P38.loop_map_trace, ← image_comp]
    simp
  refine ⟨⟨e.symm, fun i => ?_⟩, (h L).symm⟩
  have := he (e.symm i)
  rw [Equiv.apply_symm_apply] at this
  rw [this, h]

/-- The deterministic step: all hypotheses of `E5_valid` are among the almost sure properties. -/
theorem valid_sample (hV : S49.E5_valid) {s : Smp}
    (h1 : LoopHole deletedPlane pole s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.rim s.1.1.core)
    (h2 : s.1.1.1.1.2.IsSimpleDisjoint ∧ ∀ i : Occurrence s.1.1.1.1.2, (occurrenceLoop i).trace ⊆ pt '' {0}ᶜ)
    (h3 : PairOf s.1.1 s.1.2.1 s.1.2.2) (h4 : StateOf s.1.1.1.1.1 s.2.1 s.2.2)
    (h5 : mass 2 s.1.1.1.1.1 = mass 2 s.1.1.rim.core.1 + mass 2 s.1.1.core.1)
    (h6 : 0 < s.1.2.1.1.2 ∧ s.1.2.1.1.2 < 1)
    (h7 : DiskOk s.1.2.1.1.1 s.1.2.1.2.1.1 ∧ DiskOk s.1.2.1.1.1 s.1.2.1.2.1.2) (h8 : S50.Tame s.2.2) :
    ∃ e, S08.CutRecord.Valid 2 (P623.withCharts (bare s) e) := by
  have hq : s.1.2.1.1.2 = (mass 2 s.1.1.core.1).toReal / areaOf s.1.1 := by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := h3
    rw [h]
  have hA : 0 < areaOf s.1.1 := ENNReal.toReal_pos h4.2.1.ne' h4.2.2.1.ne
  rw [hq] at h6
  have hi : 0 < mass 2 s.1.1.core.1 := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, ENNReal.toReal_zero, zero_div] at h6
    exact lt_irrefl _ h6.1
  have ho : 0 < mass 2 s.1.1.rim.core.1 := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, zero_add] at h5
    have : areaOf s.1.1 = (mass 2 s.1.1.core.1).toReal := congrArg ENNReal.toReal h5
    rw [← this, div_self hA.ne'] at h6
    exact lt_irrefl _ h6.2
  exact hV s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2 _ _ (dil s.2.1) h1 h2.1
    (P38.mapCollection_simple_disjoint _ h2.1) (P38.loop_map_simple _ h1.simple) h3 h4
    (dil_pt h4.1) (seen_back _ _) h5 ho hi h7.1.1 h7.2.1 h2.2 h8 h7.1.2 h7.2.2

/-- **P623.Gap1.** -/
theorem Gap1_of (hW : CriticalFK.S43.WholePlane) : CriticalFK.P623.Gap1 := by
  intro hP hS hV hA hN hM J H hJ
  obtain ⟨Q, q1, q2, q3⟩ := hP J H hJ
  obtain ⟨Z, r1, r2, r3⟩ := hS
  have := P189.state_standard
  have : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty (ℂ × ST2.State) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : (ST2.Pcrit : Measure ST2.State) univ = 1 := measure_univ
    have : IsEmpty ST2.State := ⟨fun x => h.false (0, x)⟩
    rw [univ_eq_empty_iff.2 this, measure_empty] at h0
    exact zero_ne_one h0
  have pZ : IsProbabilityMeasure Z := by
    refine ⟨?_⟩
    have h : Z.map (fun x => x.2.2) univ = 1 := by rw [r2]; exact measure_univ
    rwa [Measure.map_apply measurable_snd.snd MeasurableSet.univ] at h
  have r1' : Z.fst = twoEnded.restrict win1 := r1
  have hne : twoEnded ≠ 0 := by
    intro h
    have h1 : Z.fst univ = 1 := by rw [Measure.fst_univ]; exact measure_univ
    rw [r1', h] at h1
    simp at h1
  -- the pair law
  have en : S49.nest = (ST3.nestedDiskLaw 1 zero_lt_one : Measure LoopCollection) := by
    rw [← hN.2.2.1]; rfl
  let μ := S08.separatedQuantumPairLaw 2 S08.criticalPalmConstant
  have hμ : μ ≪ S08.quantumPairLaw 2 S08.criticalPalmConstant := withDensity_absolutelyContinuous _ _
  have sμ : SigmaFinite μ := by
    have := P624.quantumPair_sigmaFinite S08.criticalPalmConstant
    change SigmaFinite ((S08.quantumPairLaw 2 S08.criticalPalmConstant).withDensity
      fun x => S08.separationWeight x.1.2)
    exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  have q2' : Q.map Prod.snd = μ.prod (Measure.pi fun _ : Bool => S49.nest) := q2
  have sQ : SigmaFinite Q := SigmaFinite.of_map _ measurable_snd.aemeasurable (by rw [q2']; infer_instance)
  -- the glued samples
  let κ : Kernel CField (ℂ × ST2.State) := Z.condKernel
  have hZ : Z.fst ⊗ₘ κ = Z := Z.disintegrate _
  let κ' : Kernel (Rec deletedPlane × S08.QuantumPair × (Bool → LoopCollection)) (ℂ × ST2.State) :=
    κ.comap (fun x => x.1.1.1.1) measurable_fst.fst.fst.fst
  let G : Measure Smp := Q ⊗ₘ κ'
  have hG : G.map Prod.fst = Q := Measure.fst_compProd Q κ'
  -- transfer of almost sure properties
  have up {p : Rec deletedPlane × S08.QuantumPair × (Bool → LoopCollection) → Prop} (h : ∀ᵐ x ∂Q, p x) :
      ∀ᵐ s ∂G, p s.1 := ae_of_ae_map measurable_fst.aemeasurable (by rw [hG]; exact h)
  have upJ {p : Rec deletedPlane → Prop}
      (h : ∀ᵐ r ∂J.restrict {r | areaOf r ∈ Icc 1 (Real.exp 1)}, p r) : ∀ᵐ s ∂G, p s.1.1 :=
    up (p := fun x => p x.1) (ae_of_ae_map measurable_fst.aemeasurable (by rw [q1]; exact h))
  have upq {p : S08.QuantumPair → Prop}
      (h : ∀ᵐ q ∂S08.quantumPairLaw 2 S08.criticalPalmConstant, p q) : ∀ᵐ s ∂G, p s.1.2.1 :=
    up (p := fun x => p x.2.1) (ae_of_ae_map measurable_snd.aemeasurable (by
      rw [q2']; exact Measure.quasiMeasurePreserving_fst.ae (hμ.ae_le h)))
  have upZ {p : CField × ℂ × ST2.State → Prop} (h : ∀ᵐ x ∂Z, p x) :
      ∀ᵐ s ∂G, p (s.1.1.1.1.1, s.2) := by
    obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    have h1 : ∀ᵐ x ∂Z.fst ⊗ₘ κ, x ∉ N := by rw [hZ]; exact measure_eq_zero_iff_ae_notMem.1 h0
    have h2 := Measure.ae_ae_of_ae_compProd h1
    rw [r1'] at h2
    have h3 : ∀ᵐ x ∂Q, ∀ᵐ y ∂κ' x, (x.1.1.1.1, y) ∉ N :=
      ae_of_ae_map (p := fun r : Rec deletedPlane => ∀ᵐ y ∂κ r.1.1.1, (r.1.1.1, y) ∉ N)
        measurable_fst.aemeasurable (by rw [q1]; exact field_ae H h2)
    have mN' : MeasurableSet {s : Smp | (s.1.1.1.1.1, s.2) ∉ N} :=
      (mN.preimage (measurable_fst.fst.fst.fst.fst.prodMk measurable_snd)).compl
    filter_upwards [Measure.ae_compProd_of_ae_ae mN' h3] with s hs
    by_contra hc
    exact hs (hN hc)
  have tame : ∀ᵐ x ∂Z, S50.Tame x.2.2 :=
    ae_of_ae_map (p := S50.Tame) measurable_snd.snd.aemeasurable (by
      rw [r2]; exact P637.ae_critical_tame)
  refine ⟨G.map bare, inferInstance, ?_, ?_, ?_⟩
  · -- the state with its loops
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have mb1 : Measurable fun s : Smp => f (bare s).1 := hf.comp (measurable_fst.comp measurable_bare)
    have mf1 : Measurable fun b : P623.BareCut => f b.1 := hf.comp measurable_fst
    rw [lintegral_map hf measurable_fst, lintegral_map mf1 measurable_bare,
      based_lintegral hN hf]
    let g : (CField × ℂ × ST2.State) → LoopCollection × Loop → ℝ≥0∞ := fun x p =>
      f (x.2.2, mapCollection (dil x.2.1).symm p.1, p.2.map (dil x.2.1).symm, false)
    have mg : Measurable (Function.uncurry g) := by
      have ma : Measurable fun z : (CField × ℂ × ST2.State) × (LoopCollection × Loop) => z.1.2.1 :=
        measurable_fst.snd.fst
      exact hf.comp (measurable_fst.snd.snd.prodMk
        ((measurable_loops.comp (ma.prodMk measurable_snd.fst)).prodMk
          ((measurable_loop.comp (ma.prodMk measurable_snd.snd)).prodMk measurable_const)))
    have mF : Measurable fun y : (CField × LoopCollection) × Loop =>
        ∫⁻ z, g (y.1.1, z) (y.1.2, y.2) ∂κ y.1.1 := by
      have m : Measurable fun w : ((CField × LoopCollection) × Loop) × (ℂ × ST2.State) =>
          g (w.1.1.1, w.2) (w.1.1.2, w.1.2) :=
        mg.comp ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk
          (measurable_fst.fst.snd.prodMk measurable_fst.snd))
      exact m.lintegral_kernel_prod_right' (κ := κ.comap (fun y => y.1.1) measurable_fst.fst)
    have e1 : ∫⁻ s, f (bare s).1 ∂G = ∫⁻ x, ∫⁻ z, g (x.1.1.1.1, z) (x.1.1.1.2, x.1.1.2) ∂κ x.1.1.1.1 ∂Q :=
      Measure.lintegral_compProd mb1
    have e2 : ∫⁻ x, ∫⁻ z, g (x.1.1.1.1, z) (x.1.1.1.2, x.1.1.2) ∂κ x.1.1.1.1 ∂Q =
        ∫⁻ r in {r | areaOf r ∈ Icc 1 (Real.exp 1)}, ∫⁻ z, g (r.1.1.1, z) (r.1.1.2, r.1.2) ∂κ r.1.1.1 ∂J := by
      have mr : Measurable fun r : Rec deletedPlane =>
          ∫⁻ z, g (r.1.1.1, z) (r.1.1.2, r.1.2) ∂κ r.1.1.1 := mF.comp measurable_fst
      rw [← q1, lintegral_map mr measurable_fst]
    refine e1.trans (e2.trans ((window_lintegral H mF).trans ?_))
    have mi : Measurable fun x : CField × ℂ × ST2.State => ∫⁻ p, g x p ∂countedLaw := mg.lintegral_prod_right'
    calc
      ∫⁻ h in win1, ∫⁻ p, ∫⁻ z, g (h, z) (p.1, p.2) ∂κ h ∂countedLaw ∂twoEnded =
          ∫⁻ h, ∫⁻ z, ∫⁻ p, g (h, z) p ∂countedLaw ∂κ h ∂Z.fst := by
        rw [r1']
        refine lintegral_congr fun h => ?_
        refine lintegral_lintegral_swap (f := fun p z => g (h, z) p) ?_
        exact (mg.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
      _ = ∫⁻ x, ∫⁻ p, g x p ∂countedLaw ∂Z := by
        rw [← Measure.lintegral_compProd mi, hZ]
      _ = ∫⁻ x, ∫⁻ p, f (x.2.2, p.1, p.2, false) ∂countedLaw ∂Z := by
        refine lintegral_congr fun x => ?_
        exact counted_invariant (back_pole x.2.1) (back_zero x.2.1) (whole_back hM hN x.2.1)
          (g := fun p => f (x.2.2, p.1, p.2, false)) (hf.comp (by fun_prop))
      _ = _ := by
        rw [← r2, lintegral_map _ measurable_snd.snd]
        exact Measurable.lintegral_prod_right' (f := fun z : ST2.State × (LoopCollection × Loop) =>
          f (z.1, z.2.1, z.2.2, false)) (hf.comp (by fun_prop))
  · -- the pair with its loops
    rw [Measure.map_map measurable_snd measurable_bare]
    have e : (Prod.snd ∘ bare : Smp → _) = Prod.snd ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_snd measurable_fst, hG, q2, en]
    rfl
  · -- validity
    have h1 := upJ (ae_restrict_of_ae H.valid)
    have h2 := upJ (loops_ae H (loops_good hW hM hN H hne))
    have h5 := upJ (ae_restrict_of_ae (hA J H))
    have hv : ∀ᵐ s ∂G, ∃ e, S08.CutRecord.Valid 2 (P623.withCharts (bare s) e) := by
      filter_upwards [h1, h2, up q3, upZ r3, h5, upq (P623.quantumPair_positive _),
        upq (quantumPair_ok _), upZ tame] with s a1 a2 a3 a4 a5 a6 a7 a8
      exact valid_sample hV a1 a2 a3 a4 a5.1 a6 a7 a8
    have s1 : StandardBorelSpace (Rec deletedPlane) := standard_rec
    have s2 : StandardBorelSpace S08.QuantumPair := inferInstance
    have s3 : StandardBorelSpace Smp := inferInstance
    rcases isEmpty_or_nonempty Smp with hB0 | hB0
    · have : G = 0 := Subsingleton.elim _ _
      simp [this]
    · exact S15O3.ae_map_law measurable_bare.aemeasurable hv

#print axioms Gap1_of
end CriticalFK.P780
