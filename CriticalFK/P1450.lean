import CriticalFK.P568Plan
import CriticalFK.P565Proposals
import CriticalFK.P519Fields

/-! P1450: the private proposal pools of the shells, seen through the success tests, are independent uniform
coins given the two fields. No hypotheses. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1450
open I01 P568

theorem radius_pos (c : S15.GridCode) : 0 < (actualShell c).radius := by
  change 0 < ((2 : ℕ) : ℝ) ^ (-(c.1 : ℤ)); positivity

theorem zoom_measurable (c : S15.GridCode) : Measurable (zoom c) :=
  P519.zoomPair_measurable shellWindow _ (radius_pos c) _

theorem measurable_dec {A : Type*} [MeasurableSpace A] {p : A → Prop} [DecidablePred p]
    (hp : MeasurableSet {a | p a}) :
    Measurable fun a => decide (p a) := by
  refine measurable_to_bool ?_
  have : (fun a => decide (p a)) ⁻¹' {true} = {a | p a} := by ext a; simp
  rwa [this]

/-- Two probabilities on the two-point space agree when they agree at `true`. -/
theorem bool_ext {μ ν : Measure Bool} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ {true} = ν {true}) : μ = ν := by
  refine Measure.ext_of_singleton fun b => ?_
  cases b with
  | true => exact h
  | false =>
    have e : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [e, prob_compl_eq_one_sub (MeasurableSet.singleton _), prob_compl_eq_one_sub (MeasurableSet.singleton _), h]

/-- A uniform coin falls below a level in [0,1] with that probability. -/
theorem coin_lt {p : ℝ≥0∞} (hp : p ≤ 1) : S10.phaseLaw {u | ENNReal.ofReal u < p} = p := by
  have hne : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have hm : MeasurableSet {u : ℝ | ENNReal.ofReal u < p} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have h1 : p.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
  have e : {u : ℝ | ENNReal.ofReal u < p} ∩ Icc 0 1 = Ico 0 p.toReal := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h, h0, _⟩
      exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0 hne).1 h⟩
    · rintro ⟨h0, h⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h0 hne).2 h, h0, h.le.trans h1⟩
  rw [S10.phaseLaw, Measure.restrict_apply hm, e, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal hne]

theorem coinRecord_measurable {Ψ : P568.Profile} (hΨ : ∀ i, Measurable (Ψ i)) : Measurable (coinRecord Ψ) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun c => measurable_dec
    (p := fun v : FieldPair × Coins => safe c ∧ ENNReal.ofReal (v.2 c) < min (Ψ (actualShell c).label (zoom c v.1)) 1) ?_)
  refine (MeasurableSet.const (safe c)).inter ?_
  exact measurableSet_lt (ENNReal.measurable_ofReal.comp ((measurable_pi_apply c).comp measurable_snd))
    ((((hΨ _).comp (zoom_measurable c)).comp measurable_fst).min measurable_const)

variable {Ω : Type} [MeasurableSpace Ω]

theorem actualRecord_measurable {x : OrdinaryData Ω} (hf : Measurable (ordinaryFields x)) {y : ShellSystem Ω}
    (hy : ∀ c, MeasurableSet (y.test c)) : Measurable (actualRecord x y) := by
  refine (hf.comp measurable_fst).prodMk (measurable_pi_iff.2 fun c => measurable_dec
    (p := fun ω => safe c ∧ ω ∈ y.success x c) ?_)
  refine (MeasurableSet.const (safe c)).inter ?_
  have hv : Measurable (shellView x c) := (hf.comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp measurable_snd)
  exact hv (hy c)

/-- Given the fields: the vector of successes read from the pools is the vector read from the coins. -/
theorem pool_eq_coins (x : OrdinaryData Ω) [IsMarkovKernel (ordinaryGivenFields x)] {y : ShellSystem Ω}
    (hy : ∀ c, MeasurableSet (y.test c)) (F : FieldPair) (q : S15.GridCode → ℝ≥0∞)
    (hq : ∀ c, safe c → y.chance x c F = q c) :
    (Measure.infinitePi fun key : OrdinaryProposalKey => ordinaryGivenFields x (shift F.1 key.2.2, F.2)).map
        (fun pool c => decide (safe c ∧ (F, fun k : ℕ × ℚ => pool (c, k.1, k.2)) ∈ y.test c)) =
      coinLaw.map (fun u c => decide (safe c ∧ ENNReal.ofReal (u c) < min (q c) 1)) := by
  let ν : ℕ × ℚ → Measure (OrdinaryFieldSample Ω) := fun k => ordinaryGivenFields x (shift F.1 k.2, F.2)
  let f : S15.GridCode → ShellPool Ω → Bool := fun c pool => decide (safe c ∧ (F, pool) ∈ y.test c)
  let g : S15.GridCode → ℝ → Bool := fun c u => decide (safe c ∧ ENNReal.ofReal u < min (q c) 1)
  have hF : ∀ c, MeasurableSet {pool : ShellPool Ω | (F, pool) ∈ y.test c} := fun c =>
    measurable_prodMk_left (hy c)
  have hG : ∀ c, MeasurableSet {u : ℝ | ENNReal.ofReal u < min (q c) 1} := fun c =>
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have hf : ∀ c, Measurable (f c) := fun c =>
    measurable_dec (p := fun pool => safe c ∧ (F, pool) ∈ y.test c) ((MeasurableSet.const (safe c)).inter (hF c))
  have hg : ∀ c, Measurable (g c) := fun c =>
    measurable_dec (p := fun u => safe c ∧ ENNReal.ofReal u < min (q c) 1) ((MeasurableSet.const (safe c)).inter (hG c))
  have hblock := Measure.infinitePi_map_curry (fun (_ : S15.GridCode) (k : ℕ × ℚ) => ν k)
  have hl : (Measure.infinitePi fun key : OrdinaryProposalKey => ν key.2).map
      (fun pool c => f c (fun k => pool (c, k))) = Measure.infinitePi fun c => (Measure.infinitePi ν).map (f c) := by
    rw [← Measure.infinitePi_map_pi (fun _ : S15.GridCode => Measure.infinitePi ν) hf, ← hblock]
    exact (Measure.map_map (g := fun (z : S15.GridCode → ShellPool Ω) c => f c (z c))
      (measurable_pi_iff.2 fun c => (hf c).comp (measurable_pi_apply c)) 
      (MeasurableEquiv.curry S15.GridCode (ℕ × ℚ) (OrdinaryFieldSample Ω)).measurable).symm
  have hr : coinLaw.map (fun u c => g c (u c)) = Measure.infinitePi fun c => S10.phaseLaw.map (g c) :=
    Measure.infinitePi_map_pi (fun _ : S15.GridCode => S10.phaseLaw) hg
  refine hl.trans (Eq.trans ?_ hr.symm)
  congr 1
  funext c
  have : IsProbabilityMeasure ((Measure.infinitePi ν).map (f c)) :=
    ⟨by rw [Measure.map_apply (hf c) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (S10.phaseLaw.map (g c)) :=
    ⟨by rw [Measure.map_apply (hg c) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply bool_ext
  rw [Measure.map_apply (hf c) (MeasurableSet.singleton _), Measure.map_apply (hg c) (MeasurableSet.singleton _)]
  by_cases hc : safe c
  · have e1 : f c ⁻¹' {true} = {pool | (F, pool) ∈ y.test c} := by ext pool; simp [f, hc]
    have e2 : g c ⁻¹' {true} = {u | ENNReal.ofReal u < min (q c) 1} := by ext u; simp [g, hc]
    have h1 : Measure.infinitePi ν {pool | (F, pool) ∈ y.test c} = q c := hq c hc
    rw [e1, e2, coin_lt (min_le_right _ _), h1, min_eq_left]
    rw [← h1]; exact prob_le_one
  · have e1 : f c ⁻¹' {true} = ∅ := by ext pool; simp [f, hc]
    have e2 : g c ⁻¹' {true} = ∅ := by ext u; simp [g, hc]
    rw [e1, e2, measure_empty, measure_empty]

theorem Gap1_of : CriticalFK.P568.Gap1 := by
  intro hK _ Ω _ _ x y Ψ hy hΨ hc
  have hx := x.property.1
  have : IsProbabilityMeasure x.val.law := hx.2.1
  have hl := hx.2.2.2.1
  have hh := hx.2.2.2.2.1
  have : IsFiniteMeasure (ordinaryFieldLaw x.val) := P513.fieldLaw_finite x.val hl
  have hM : IsMarkovKernel (ordinaryGivenFields x.val) := (hK Ω x.val hx).1
  have hf := P513.measurable_ordinaryFields x.val hl hh
  have ha := actualRecord_measurable hf hy
  have hb := coinRecord_measurable hΨ
  have : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance
  refine ⟨ha, hb, ?_⟩
  ext S hS
  rw [Measure.map_apply ha hS, P565.proposalLaw_eq x.val hl hh hM, Measure.compProd_apply (ha hS),
    modelLaw, Measure.map_apply hb hS, Measure.prod_apply (hb hS), fieldLaw,
    lintegral_map (measurable_measure_prodMk_left (hb hS)) hf]
  apply lintegral_congr_ae
  have hall : ∀ᵐ ω ∂ordinaryFieldLaw x.val, ∀ c, safe c →
      y.chance x.val c (ordinaryFields x.val ω) = Ψ (actualShell c).label (zoom c (ordinaryFields x.val ω)) :=
    ae_all_iff.2 fun c => by
      by_cases h : safe c
      · exact (hc c h).mono fun _ h' _ => h'
      · exact ae_of_all _ fun _ h' => absurd h' h
  filter_upwards [hall] with ω hω
  have key := pool_eq_coins x.val hy (ordinaryFields x.val ω) _ hω
  have hT : MeasurableSet (Prod.mk (ordinaryFields x.val ω) ⁻¹' S) := measurable_prodMk_left hS
  have m1 : Measurable fun pool => (actualRecord x.val y (ω, pool)).2 := (ha.comp measurable_prodMk_left).snd
  have m2 : Measurable fun u => (coinRecord Ψ (ordinaryFields x.val ω, u)).2 := (hb.comp measurable_prodMk_left).snd
  have h1 := congrArg (fun m => m (Prod.mk (ordinaryFields x.val ω) ⁻¹' S)) key
  exact (Measure.map_apply m1 hT).symm.trans (h1.trans (Measure.map_apply m2 hT))

end CriticalFK.P1450

#print axioms CriticalFK.P1450.Gap1_of
