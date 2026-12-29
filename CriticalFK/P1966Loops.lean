import CriticalFK.P1942Defs
import CriticalFK.P1966Kernel
import CriticalFK.P1911Const

/-! P1966: `criticalDecoratedPalm` is the product of `Pcrit` with the law `loopsLaw` of loops, counted loop and flag. `loopsLaw` is unchanged by the frame of
three marks (`act`), and the law `sideLaw` of counted loop and flag is sigma-finite. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1966
open ST3 S08 S48 P495 P1699 P1816 P1942 P1758

abbrev Side := Loop × Bool
abbrev State := ST2.State

theorem side_standard : StandardBorelSpace Side := by have : PolishSpace Loop := loop_polish; infer_instance

/-- Loops, counted loop, fair flag. -/
def loopsLaw : Measure (LoopCollection × Side) := (cle4Law : Measure LoopCollection) ⊗ₘ (P170.countingKernel ×ₖ Kernel.const _ fairSide)
instance : SFinite loopsLaw := by unfold loopsLaw; infer_instance
/-- Counted loop and flag. -/
def sideLaw : Measure Side := loopsLaw.map Prod.snd
instance : SFinite sideLaw := by unfold sideLaw; infer_instance

theorem loops_lintegral {f : LoopCollection × Side → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂loopsLaw = ∫⁻ Γ, ∫⁻ L, ∫⁻ b, f (Γ,L,b) ∂fairSide ∂loopCounting Γ ∂(cle4Law : Measure LoopCollection) := by
  unfold loopsLaw
  rw [Measure.lintegral_compProd hf]
  refine lintegral_congr fun Γ => ?_
  rw [Kernel.prod_apply, Kernel.const_apply, lintegral_prod (fun y : Side => f (Γ,y)) (hf.comp measurable_prodMk_left).aemeasurable]
  rfl

theorem palm_eq : criticalDecoratedPalm = (ST2.Pcrit : Measure State).prod loopsLaw := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [criticalDecoratedPalm, P170.decorated_lintegral _ _ hf, lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun s => (loops_lintegral (hf.comp measurable_prodMk_left)).symm

/-- State, counted loop and flag. -/
def core (d : DecoratedPalmPoint) : State × Side := (d.1,d.2.2)
theorem core_measurable : Measurable core := by unfold core; fun_prop

theorem palm_core : criticalDecoratedPalm.map core = (ST2.Pcrit : Measure State).prod sideLaw := by
  rw [palm_eq, sideLaw]
  conv_rhs => rw [← Measure.map_id (μ := (ST2.Pcrit : Measure State)), Measure.map_prod_map _ _ measurable_id measurable_snd]
  rfl

/-! ### The frame of three marks -/

/-- What the frame of the marks m does to a counted loop with its flag. -/
def moveSide (m : P1699.Marks) (l : Side) : Side := (l.1.map (ST2.normalizingMap m).symm,decide (ST2.normalizingMap m OnePoint.infty ∈ sideDomain l.1 l.2))
def act (m : P1699.Marks) (x : LoopCollection × Side) : LoopCollection × Side := (mapCollection (ST2.normalizingMap m).symm x.1,moveSide m x.2)
/-- The way back. -/
def back (m : P1699.Marks) (l : Side) : Side := (l.1.map (ST2.normalizingMap m),decide (ST2.normalizingMap m OnePoint.infty ∈ sideDomain (l.1.map (ST2.normalizingMap m)) l.2))

theorem moved_eq (d : DecoratedPalmPoint) (m : P1699.Marks) : P623.movedPalm d m = (ST2.resampledState d.1 m,act m d.2) := rfl

theorem act_measurable : Measurable fun q : P1699.Marks × (LoopCollection × Side) => act q.1 q.2 := by
  obtain ⟨s⟩ : Nonempty State := inferInstance
  exact (P782.measurable_movedPalm.comp (f := fun q : P1699.Marks × (LoopCollection × Side) => (((s,q.2) : DecoratedPalmPoint),q.1)) (by fun_prop)).snd

theorem moveSide_measurable : Measurable fun q : P1699.Marks × Side => moveSide q.1 q.2 :=
  (act_measurable.comp (f := fun q : P1699.Marks × Side => (q.1,((default : LoopCollection),q.2))) (by fun_prop)).snd

/-- What is used of a counted loop and marks. -/
structure Fine (m : P1699.Marks) (l : Side) : Prop where
  distinct : ST2.DistinctMarks m
  simple : l.1.IsSimple
  planar : (OnePoint.infty : ST3.Sphere) ∉ l.1.trace
  off : m 2 ∉ l.1.trace

theorem back_move {m : P1699.Marks} {l : Side} (h : Fine m l) : back m (moveSide m l) = l := by
  obtain ⟨L, f⟩ := l
  have e : (L.map (ST2.normalizingMap m).symm).map (ST2.normalizingMap m) = L := by
    have := P38.loop_map_trans (ST2.normalizingMap m).symm (ST2.normalizingMap m) L
    rw [← this, Homeomorph.symm_trans_self]; exact P38.loop_map_refl L
  have hi : ST2.normalizingMap m OnePoint.infty ∉ L.trace := by
    have := (ST2.normalizingMap_spec h.distinct).2 2
    exact fun hc => h.off (this ▸ hc)
  have h2 := P495.sideDomains_twoSides h.simple h.planar
  have hu : ST2.normalizingMap m OnePoint.infty ∈ sideDomain L false ∪ sideDomain L true := h2.union ▸ hi
  unfold back moveSide
  dsimp only
  rw [e]
  refine Prod.ext rfl ?_
  dsimp only
  rcases hu with k | k
  · have k' : ST2.normalizingMap m OnePoint.infty ∉ sideDomain L true := fun c => h2.disj.le_bot ⟨k, c⟩
    cases f <;> simp [k, k']
  · have k' : ST2.normalizingMap m OnePoint.infty ∉ sideDomain L false := fun c => h2.disj.le_bot ⟨c, k⟩
    cases f <;> simp [k, k']

theorem loop_map_measurable (g : ST3.Sphere ≃ₜ ST3.Sphere) : Measurable fun L : Loop => L.map g :=
  by
  have h : Continuous fun L : Loop => L.map g := (P12.Curve.map_uniformContinuous (X := ST3.LoopCircle) g).continuous
  exact h.measurable

theorem back_measurable (m : P1699.Marks) : Measurable (back m) := by
  have h1 : Measurable fun l : Side => ((l.1.map (ST2.normalizingMap m)),l.2) := ((loop_map_measurable _).comp measurable_fst).prodMk measurable_snd
  refine h1.fst.prodMk (measurable_to_bool ?_)
  convert (h1.prodMk (measurable_const (a := ST2.normalizingMap m OnePoint.infty))) P170.measurableSet_side using 1
  ext l; simp

/-- **The frame of three marks preserves the law of loops, counted loop and flag.** -/
theorem act_law (hC : S02.CLE4SphereLaw) {m : P1699.Marks} (hm : ST2.DistinctMarks m) (h : ∀ᵐ x ∂loopsLaw, Fine m x.2) : loopsLaw.map (act m) = loopsLaw := by
  have ma : Measurable (act m) := act_measurable.comp measurable_prodMk_left
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf ma]
  let g := (ST2.normalizingMap m).symm
  have hg : ST2.IsMobius g := P46.isMobius_symm _ (ST2.normalizingMap_spec hm).1
  let f' : DecoratedPalmPoint → ℝ≥0∞ := fun d => f d.2
  have hf' : Measurable f' := hf.comp measurable_snd
  obtain ⟨s⟩ : Nonempty State := inferInstance
  let R : LoopCollection × Side → ℝ≥0∞ := fun x => ∫⁻ b, f (mapCollection g x.1,x.2.1.map g,b) ∂fairSide
  have mR : Measurable R := by
    have k : ∀ b : Bool, Measurable fun x : LoopCollection × Side => f (mapCollection g x.1,x.2.1.map g,b) := fun b =>
      hf.comp (((mapCollection_continuous g).measurable.comp measurable_fst).prodMk (((loop_map_measurable g).comp measurable_snd.fst).prodMk measurable_const))
    simp only [R, P170.fairSide_lintegral]
    exact ((k _).const_mul _).add ((k _).const_mul _)
  have e1 : ∫⁻ x, f (act m x) ∂loopsLaw = ∫⁻ x, R x ∂loopsLaw := by
    have hp : (fairSide : Measure Bool) univ = 1 := by simpa [fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)
    rw [loops_lintegral (f := fun x => f (act m x)) (hf.comp ma), loops_lintegral mR]
    have h2 : ∀ᵐ Γ ∂(cle4Law : Measure LoopCollection), ∀ᵐ l ∂(P170.countingKernel ×ₖ Kernel.const _ fairSide) Γ, Fine m l :=
      Measure.ae_ae_of_ae_compProd h
    refine lintegral_congr_ae (h2.mono fun Γ hΓ => ?_)
    rw [Kernel.prod_apply, Kernel.const_apply] at hΓ
    refine lintegral_congr_ae ((Measure.ae_ae_of_ae_prod hΓ).mono fun L hL => ?_)
    obtain ⟨b, hb⟩ := hL.exists
    have k : ST2.normalizingMap m OnePoint.infty = m 2 := (ST2.normalizingMap_spec hm).2 2
    refine (flag_swap hb.simple hb.planar (z := ST2.normalizingMap m OnePoint.infty) (k ▸ hb.off) fun b => f (mapCollection g Γ,L.map g,b)).trans ?_
    simp only [R, lintegral_const, hp, mul_one]
  have e2 : ∫⁻ x, f x ∂loopsLaw = ∫⁻ Γ, countInt f' (s,mapCollection g Γ) ∂(cle4Law : Measure LoopCollection) := by
    have k : Measurable fun Γ : LoopCollection => countInt f' (s,Γ) := (countInt_measurable hf').comp measurable_prodMk_left
    rw [loops_lintegral hf]
    conv_lhs => rw [← hC.2.2.1 g hg]
    exact lintegral_map k (mapCollection_continuous g).measurable
  rw [e1, e2, loops_lintegral mR]
  refine lintegral_congr fun Γ => ?_
  have hp : (fairSide : Measure Bool) univ = 1 := by simpa [fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)
  rw [countInt_map hf']
  refine lintegral_congr fun L => ?_
  simp only [R, lintegral_const, hp, mul_one]
  rfl

theorem side_moved (hC : S02.CLE4SphereLaw) {m : P1699.Marks} (hm : ST2.DistinctMarks m) (h : ∀ᵐ x ∂loopsLaw, Fine m x.2) :
    sideLaw.map (moveSide m) = sideLaw := by
  have m1 : Measurable (moveSide m) := moveSide_measurable.comp measurable_prodMk_left
  have ma : Measurable (act m) := act_measurable.comp measurable_prodMk_left
  conv_rhs => rw [sideLaw, ← act_law hC hm h, Measure.map_map measurable_snd ma]
  rw [sideLaw, Measure.map_map m1 measurable_snd]
  rfl

/-- State and marks are fine for almost every counted loop. -/
theorem ae_fine (h : ∀ᵐ d ∂criticalDecoratedPalm, PalmGood d) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure State), ∀ᵐ m ∂P783.marksK s, ST2.DistinctMarks m ∧ ∀ᵐ x ∂loopsLaw, Fine m x.2 := by
  rw [palm_eq] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h, P783.marks_distinct P513.resampling] with s hs hd
  have mF : MeasurableSet {q : (LoopCollection × Side) × P1699.Marks | q.2 2 ∉ q.1.2.1.trace} :=
    ((by fun_prop : Measurable fun q : (LoopCollection × Side) × P1699.Marks => (q.1.2.1,q.2 2)) P170.measurableSet_trace).compl
  have h1 : ∀ᵐ x ∂loopsLaw, ∀ᵐ m ∂P783.marksK s, m 2 ∉ x.2.1.trace := hs.mono fun x hx => third_off hx
  filter_upwards [hd, (Measure.ae_ae_comm (p := fun (x : LoopCollection × Side) (m : P1699.Marks) => m 2 ∉ x.2.1.trace) mF).1 h1] with m a1 a2
  exact ⟨a1, by filter_upwards [hs, a2] with x b1 b2 using ⟨a1, b1.simple, b1.planar, b2⟩⟩

/-! ### Sigma-finite -/

/-- Length of the counted loop and area of its side fix a sigma-finite law. -/
theorem side_sigma (h9 : S08.P5_9) {J : Measure CutRecord} (hJ : IsRec J) : SigmaFinite sideLaw := by
  obtain ⟨ℓ, hℓ, -⟩ := exists_length (P189.length_core h9.1 P192.intrinsic_version_closed)
  let g : State × Side → ℝ × ℝ := fun c => (ℓ (c.1,c.2.1),sideArea c)
  have mg : Measurable g := (hℓ.borel.comp (by fun_prop)).prodMk P170.measurable_sideArea
  have h1 := length_palm hℓ
  rw [← hJ.palm] at h1
  have e : (J.map Prod.fst).map (fun d => g (core d)) = (quantumPairLaw 2 criticalPalmConstant).map Prod.fst := by
    have e2 : (J.map recordPair).map Prod.fst = quantumPairLaw 2 criticalPalmConstant := by
      rw [hJ.pairs]
      have : IsProbabilityMeasure (Measure.pi fun _ : Bool => (nestedDiskLaw 1 zero_lt_one : Measure LoopCollection)) := inferInstance
      unfold pairsLaw decoratedPairLaw
      have := (P189.pair_facts P192.intrinsic_version_closed).1
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← e2, Measure.map_map measurable_fst measurable_recordPair, Measure.map_map measurable_fst (measurable_fst.comp measurable_recordPair)]
    refine (Measure.map_map (mg.comp core_measurable) measurable_fst).trans (Measure.map_congr ?_)
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, hJ.good] with r a1 a2
    exact Prod.ext (a1.trans a2.2.length) a2.2.valid.1.2.2.2.2.1.symm
  have s1 : SigmaFinite ((quantumPairLaw 2 criticalPalmConstant).map Prod.fst) := by
    by_cases hex : ∃ K, IsDiskAreaKernel 2 K
    · rw [(P189.pair_facts_of P192.intrinsic_version_closed (by rw [show diskAreaKernel 2 = hex.choose from dite_eq_left hex]; exact hex.choose_spec)).1]
      exact P189.palm_sigma _
    · have e0 : quantumPairLaw 2 criticalPalmConstant = 0 := by
        unfold quantumPairLaw matchedPairLaw
        rw [show diskAreaKernel 2 = fun _ _ => 0 from dite_eq_right hex]; simp
      rw [e0, Measure.map_zero]; infer_instance
  refine sigma_right (P := (ST2.Pcrit : Measure State)) ?_
  rw [← palm_core]
  refine SigmaFinite.of_map _ mg.aemeasurable ?_
  rw [Measure.map_map mg core_measurable, ← hJ.palm]
  exact e ▸ s1

end CriticalFK.P1966
