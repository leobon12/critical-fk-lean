import CriticalFK.P1311Fan
import CriticalFK.P1311Main
import CriticalFK.P661
import CriticalFK.P505
import CriticalFK.P652
import CriticalFK.P660

/-! P1311: the law of the limit tree is the same for all extractions along the same sizes; so what holds for the
pair of fans holds for every extraction. -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1311
open S48 S08 I01 P1153

theorem borel_input : BorelSpace S12.PrimaryInput ∧ PseudoMetrizableSpace S12.PrimaryInput := by
  obtain ⟨a1, a2⟩ := P661.borel_node
  have a3 : BorelSpace (Unit ⊕ S12.PrimaryNode) := P661.sum_borel
  have a4 : SecondCountableTopology (Unit ⊕ S12.PrimaryNode) := instSecondCountableTopologySum
  have a5 : PseudoMetrizableSpace (Unit ⊕ S12.PrimaryNode) := by
    let _ := metrizableSpaceMetric S12.PrimaryNode
    let _ : MetricSpace (Unit ⊕ S12.PrimaryNode) := Metric.metricSpaceSum
    infer_instance
  exact ⟨Pi.borelSpace, inferInstance⟩

/-- Almost sure limits of random variables with the same laws have the same law. -/
theorem same_limit {Ω Y E X : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace E]
    [TopologicalSpace E] [BorelSpace E] [PseudoMetrizableSpace E] {μ : Measure Ω} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : ℕ → Ω → X} {g : ℕ → Y → X} (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (hl : ∀ j, μ.map (f j) = ν.map (g j)) {F : ℕ → X → E} (hF : ∀ j, Measurable (F j)) {u : Ω → E} {v : Y → E}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v ν) (h1 : ∀ᵐ ω ∂μ, Tendsto (fun j => F j (f j ω)) atTop (𝓝 (u ω)))
    (h2 : ∀ᵐ y ∂ν, Tendsto (fun j => F j (g j y)) atTop (𝓝 (v y))) : μ.map u = ν.map v := by
  let _ := pseudoMetrizableSpacePseudoMetric E
  have := (Measure.isProbabilityMeasure_map_iff hu).2 ‹IsProbabilityMeasure μ›
  have := (Measure.isProbabilityMeasure_map_iff hv).2 ‹IsProbabilityMeasure ν›
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  have mφ : Measurable φ := φ.continuous.measurable
  rw [integral_map hu mφ.aestronglyMeasurable, integral_map hv mφ.aestronglyMeasurable]
  have key : ∀ {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ] {h : ℕ → W → X} {w : W → E},
      (∀ j, Measurable (h j)) → (∀ᵐ x ∂ρ, Tendsto (fun j => F j (h j x)) atTop (𝓝 (w x))) →
      Tendsto (fun j => ∫ x, φ (F j x) ∂ρ.map (h j)) atTop (𝓝 (∫ x, φ (w x) ∂ρ)) := by
    intro W _ ρ _ h w hh hw
    have e : ∀ j, ∫ x, φ (F j x) ∂ρ.map (h j) = ∫ x, φ (F j (h j x)) ∂ρ := fun j =>
      integral_map (hh j).aemeasurable (mφ.comp (hF j)).aestronglyMeasurable
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun j => ((mφ.comp (hF j)).comp (hh j)).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun x => φ.norm_coe_le_norm _) ?_
    filter_upwards [hw] with x hx using (φ.continuous.tendsto _).comp hx
  have k1 := key hf h1
  simp_rw [hl] at k1
  exact tendsto_nhds_unique k1 (key hg h2)

/-- The sum of the sides as a path of the raw type. -/
def rawTot (w : S12.SidePath) : S07.RawPath :=
  ⟨fun t => (tot w t, 0), by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => (u 0 + u 1, (0 : ℝ))) := by fun_prop
    refine ⟨fun t => h0.continuousAt.comp_continuousWithinAt (w.cadlag.1 t), fun t => ?_⟩
    obtain ⟨l, hl⟩ := w.cadlag.2 t
    exact ⟨_, (h0.tendsto l).comp hl⟩⟩

theorem tot_measurable (t : ℝ≥0) : Measurable fun w : S12.SidePath => tot w t :=
  (P661.eval_measurable t 0).add (P661.eval_measurable t 1)

theorem G_measurable : Measurable fun q : S12.SidePath × ℝ≥0 => G q.1 q.2 := by
  have h1 : Measurable rawTot :=
    (Measurable.of_eval fun t => (tot_measurable t).prodMk measurable_const).subtype_mk
  have h2 : Measurable fun q : S12.SidePath × ℝ≥0 => S07.sideJump ((0, rawTot q.1) : S07.CornerPath) .left q.2 :=
    (P145.measurable_sideJump_joint .left).comp
      ((measurable_const.prodMk (h1.comp measurable_fst)).prodMk measurable_snd)
  exact h2

theorem start_measurable : Measurable start :=
  measurable_const.sumElim ((tot_measurable 0).comp P661.path_measurable)

/-- The good trees are measurable up to null sets. -/
theorem free_null (μ : Measure S12.PrimaryInput) [SFinite μ] : NullMeasurableSet {t | TreeFree t} μ := by
  have e : {t | TreeFree t} = ⋂ a : S12.Address, ⋂ κ : {κ : ℚ // 0 < κ},
      {t : S12.PrimaryInput | ∃ τ : ℝ≥0, (t, τ) ∈ {q : S12.PrimaryInput × ℝ≥0 |
        Sum.elim (fun _ => False) (fun v => |G (path v) q.2| = κ.1 ∨ |G (path v) q.2| = κ.1 * start (q.1 [])) (q.1 a)}}ᶜ := by
    ext t
    simp only [TreeFree, mem_ofPred_eq, mem_iInter, mem_compl_iff, not_exists, Subtype.forall]
    constructor
    · intro h a κ hκ τ
      cases hv : t a with
      | inl u => simp
      | inr v => simpa [not_or] using h a v hv κ hκ τ
    · intro h a v hv κ hκ τ
      have := h a κ hκ τ
      rw [hv] at this
      simpa [not_or] using this
  rw [e]
  refine .iInter fun a => .iInter fun κ => (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ?_).compl
  -- one jump of one node
  let gg : (Unit ⊕ S12.PrimaryNode) × ℝ≥0 → ℝ := fun q => Sum.elim (fun _ => 0) (fun v => |G (path v) q.2|) q.1
  have hs : MeasurableSet {q : S12.PrimaryInput × ℝ≥0 | (q.1 a).isRight = true} := by
    have h1 : Measurable fun u : Unit ⊕ S12.PrimaryNode => u.isRight := by
      have h2 : Measurable (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ S12.PrimaryNode → Bool) :=
        measurable_const.sumElim measurable_const
      convert h2 using 1
      funext u; cases u <;> rfl
    exact (h1.comp ((measurable_pi_apply a).comp measurable_fst)) (measurableSet_singleton true)
  have hgg : Measurable gg := by
    have h1 : Measurable fun q : S12.PrimaryNode × ℝ≥0 => |G (path q.1) q.2| :=
      (G_measurable.comp ((P661.path_measurable.comp measurable_fst).prodMk measurable_snd)).abs
    have h2 : Measurable (fun q : (Unit × ℝ≥0) ⊕ (S12.PrimaryNode × ℝ≥0) => Sum.elim (fun _ => (0 : ℝ)) (fun q => |G (path q.1) q.2|) q) :=
      measurable_const.sumElim h1
    have h3 := h2.comp (MeasurableEquiv.sumProdDistrib Unit S12.PrimaryNode ℝ≥0).measurable
    convert h3 using 1
    funext ⟨u, τ⟩
    cases u <;> rfl
  have hg' : Measurable fun q : S12.PrimaryInput × ℝ≥0 => gg (q.1 a, q.2) :=
    hgg.comp (((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd)
  have hst : Measurable fun q : S12.PrimaryInput × ℝ≥0 => (κ.1 : ℝ) * start (q.1 []) :=
    measurable_const.mul (start_measurable.comp ((measurable_pi_apply []).comp measurable_fst))
  have := hs.inter ((measurableSet_eq_fun hg' (measurable_const (a := (κ.1 : ℝ)))).union (measurableSet_eq_fun hg' hst))
  convert this using 1
  ext ⟨t, τ⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, gg]
  cases t a <;> simp

/-- **The limit of every extraction has no jump of a rational size**, from the existence of the tree and of one placement. -/
theorem limitCutoffs_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : LimitCutoffs := by
  replace h3 := P660.Placement_of h3
  intro Ω' _ p hpm
  have hp := hpm.1
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ :=
    h3 Ω Z T Φ h h0 p.scale (fun j => (hp.2.1 j).1) hp.1
  let R : P661.Raw Z Y := ⟨law, p.scale ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hm : IsProbabilityMeasure mixedLength := by
    have h1 : IsProbabilityMeasure (law.map R.q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 a1
    have a5' : law.map R.q = _ := a5
    rw [a5'] at h1
    have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
    have s2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
    have hb : fairBit univ = 1 := by
      simp only [fairBit, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.add_halves 1
    have h2 := h1.measure_univ
    rw [← univ_prod_univ, Measure.prod_prod, pairFanLaw, ← univ_prod_univ, Measure.prod_prod, hb, one_mul,
      measure_univ (μ := Measure.pi fun _ : Bool => Φ.law), mul_one] at h2
    exact ⟨h2⟩
  have hd := P661.mixedLength_diffuse
  have hl' : law.map R.q = fairBit.prod (mixedLength.prod (Measure.pi fun _ : Bool => Φ.law)) := a5
  have side : ∀ {P : Z → Prop}, (∀ᵐ z ∂Φ.law, P z) → ∀ᵐ y ∂law, ∀ s, P ((R.q y).2.2 s) := fun {P} hP => ae_all_iff.2 fun s => by
    have h1 : ∀ᵐ q ∂(law.map R.q), P (q.2.2 s) := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae hP))
    exact ae_of_ae_map hq.aemeasurable h1
  have good := side (P661.side_good P661.fanNodes h)
  have hsl : Tendsto R.scale atTop atTop := hp.1.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, good] with y ⟨b1, _, b2, b3⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2 s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  have hver := P661.tree_version hN
  -- the tree of the pair is good
  have g1 : ∀ᵐ y ∂law, ∀ s (κ : ℚ), 0 < κ → ∀ a n, (R.q y).2.1 * (Φ.size ((R.q y).2.2 s) a * S07.jumpSize (Φ.path ((R.q y).2.2 s) a) n) ≠ κ := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun κ => ?_
    by_cases hκ : 0 < κ
    · have h2 := length_avoids (m := mixedLength) h s (show (0 : ℝ) < κ by exact_mod_cast hκ)
      rw [← hl'] at h2
      exact (ae_of_ae_map hq.aemeasurable h2).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h => absurd h hκ
  have g2 := side (P := fun z => ∀ κ : ℚ, 0 < κ → ∀ a n, Φ.size z a * S07.jumpSize (Φ.path z a) n ≠ κ) (by
    refine ae_all_iff.2 fun κ => ?_
    by_cases hκ : 0 < κ
    · exact (size_avoids h (show (0 : ℝ) < κ by exact_mod_cast hκ)).mono fun z hz _ => hz
    · exact Eventually.of_forall fun y h => absurd h hκ)
  have hfree : ∀ᵐ y ∂law, TreeFree (R.tree Φ y) := by
    filter_upwards [a6, good, hver, g1, g2] with y ⟨b1, _⟩ h2 h3 h4 h5
    exact pair_free b1 (fun s => (h2 s).1.regular) (fun s => (h2 s).1.one []) h4 h5 h3
  -- the two limit laws agree
  obtain ⟨b1, b2⟩ := borel_input
  have pP : IsProbabilityMeasure p.law := hp.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.2.2.1.2.1
  have mR : Measurable (R.tree Φ) := P661.tree_measurable hN
  have hlaw : p.law.map (fun ω => (p.limit ω).tree) = law.map (R.tree Φ) := by
    refine same_limit (f := fun j => p.finite (s j)) (g := x) (F := fun j x => finitePrimary x (p.scale (s j)) (pairAreaUnit (p.scale (s j))))
      (fun j => (hp.2.1 _).2.1) (fun j => (a2 j).1) (fun j => (hp.2.1 _).2.2.trans (a2 j).2.symm) (fun j => hfin _)
      mp.aemeasurable mR.aemeasurable ?_ ?_
    · filter_upwards [P872.labels_of_marked hpm] with ω hω
      exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2.comp hs.tendsto_atTop
    · filter_upwards [hc, hver] with y h1 h2
      exact tendsto_pi_nhds.2 fun a => by rw [h2 a]; exact h1 a
  have hfin' := P662.ae_map_of_null mR (free_null _) hfree
  rw [← hlaw] at hfin'
  filter_upwards [ae_of_ae_map mp.aemeasurable hfin', hp.2.2.1.2.2.1] with ω h1 h2 a v hv κ hκ τ
  obtain ⟨⟨root, hr⟩, -⟩ := h2
  have hr' : (p.limit ω).tree [] = .inr root := hr
  have e : start ((p.limit ω).tree []) = (p.limit ω).perimeter [] := by
    unfold PrimaryLimit.perimeter PrimaryLimit.node; rw [hr']; rfl
  exact e ▸ h1 a v hv κ hκ τ

/-- **`P552.Gap1` for extractions with balanced ring slices.** -/
theorem Gap1_repaired_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : Gap1_repaired :=
  repaired_of_cutoffs (limitCutoffs_of h1 h3)

end CriticalFK.P1311
#print axioms CriticalFK.P1311.Gap1_repaired_of
