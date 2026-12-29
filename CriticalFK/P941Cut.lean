import CriticalFK.P941Law

/-! P941, part 3: **the integral over a cut law** (`cut_integral`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance : PolishSpace Loop := ST3.loop_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

variable {W : Window} {ρ : Sph}

/-- The points `t` of the unit interval. -/
abbrev unitLaw : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
instance : IsProbabilityMeasure unitLaw := ⟨by simp⟩

/-- `v` is the mean of `Φ` over the cuts at the loop of `b`. -/
def Val (ρ : Sph) (Φ : Rim × Core → ℝ≥0∞) (b : Base W) (v : ℝ≥0∞) : Prop :=
  ∃ (r : Rec W) (g : ℂ → ℝ≥0∞) (B : Set ℂ), r.1 = b ∧ Valid ρ r ∧ Measurable g ∧ (∀ z, g z ≤ 1) ∧ MeasurableSet B ∧
    (∀ z ∈ B, ∃ O I, LoopHole W ρ b.1.1 b.1.2 b.2 z O I ∧ g z = Φ (O, I)) ∧ (∀ᵐ t ∂unitLaw, rootAt r t ∈ B) ∧ v = ∫⁻ t, g (rootAt r t) ∂unitLaw

theorem mean_congr (hW : Kind W ρ) {r r' : Rec W} (h : Valid ρ r) (h' : Valid ρ r') (e : r.1 = r'.1) {G : Base W × ℂ → ℝ≥0∞} (hG : Measurable G) :
    mean G r = mean G r' := P612.root_integral_eq hW.win h h' e hG

section
variable {M : Measure (Fld W)} {ν : Measure LoopCollection} [SigmaFinite M] [IsProbabilityMeasure ν] {J : Measure (Rec W)}

/-- `P615.graph_measurable` without topologies. -/
theorem graph_std {X E Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace Y] [Nonempty Y]
    {G : Set (X × E)} (hG : MeasurableSet G) (hu : ∀ x e e', (x, e) ∈ G → (x, e') ∈ G → e = e') (F : X × E → Y) (hF : Measurable F) :
    MeasurableSet (Prod.fst '' G) ∧ ∃ f : X → Y, Measurable f ∧ ∀ x e, (x, e) ∈ G → f x = F (x, e) := by
  let _ := upgradeStandardBorel X
  let _ := upgradeStandardBorel E
  exact P615.graph_measurable hG hu F hF

/-- The mean over the roots is a measurable function of the surface and the loop. -/
theorem mean_base (hW : Kind W ρ) (H : CutLaw W ρ M ν around J) {G : Base W × ℂ → ℝ≥0∞} (hG : Measurable G) (h1 : ∀ x, G x ≤ 1) :
    ∃ V : Base W → ℝ≥0∞, Measurable V ∧ ∀ᵐ r ∂J, mean G r = V r.1 := by
  have := cut_sigma H
  have hs := base_sigma (M := M) (ν := ν) H.count
  rw [← H.base] at hs
  obtain ⟨φ, φ0, mφ, hφ⟩ := exists_pos_lintegral_lt_of_sigmaFinite (J.map Prod.fst) one_ne_zero
  have md : Measurable fun r : Rec W => (φ r.1 : ℝ≥0∞) := (mφ.comp measurable_fst).coe_nnreal_ennreal
  let K := J.withDensity fun r => (φ r.1 : ℝ≥0∞)
  have : IsFiniteMeasure K := isFiniteMeasure_withDensity (by
    rw [lintegral_map mφ.coe_nnreal_ennreal measurable_fst] at hφ
    exact (hφ.trans ENNReal.one_lt_top).ne)
  have hJK : J ≪ K := withDensity_absolutelyContinuous' md.aemeasurable (ae_of_all _ fun r => ENNReal.coe_ne_zero.2 (φ0 _).ne')
  have hKJ : K ≪ J := withDensity_absolutelyContinuous _ _
  have mu : Measurable fun r : Rec W => (r.1, r.2.1) := measurable_fst.prodMk measurable_snd.fst
  -- the root is uniform also for the finite measure
  have hu : ∀ G' : Base W × ℂ → ℝ≥0∞, Measurable G' → ∫⁻ r, G' (r.1, r.2.1) ∂K = ∫⁻ r, mean G' r ∂K := fun G' hG' => by
    have hl : ∀ᵐ r ∂J, (φ r.1 : ℝ≥0∞) < ⊤ := ae_of_all _ fun _ => ENNReal.coe_lt_top
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ md hl, lintegral_withDensity_eq_lintegral_mul_non_measurable _ md hl]
    refine (H.uniform (fun x => φ x.1 * G' x) ((mφ.comp measurable_fst).coe_nnreal_ennreal.mul hG')).trans (lintegral_congr fun r => ?_)
    show ∫⁻ t, (φ r.1 : ℝ≥0∞) * G' (r.1, rootAt r t) ∂unitLaw = (φ r.1 : ℝ≥0∞) * ∫⁻ t, G' (r.1, rootAt r t) ∂unitLaw
    exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  have hv : ∀ᵐ r ∂K, Valid ρ r := hKJ.ae_le H.valid
  have mG' : Measurable fun x => 1 - G x := measurable_const.sub hG
  have q1 : ∀ᵐ r ∂K, mean G r + mean (fun x => 1 - G x) r = 1 := by
    filter_upwards [hv] with r hr
    have mt : Measurable fun t => G (r.1, rootAt r t) := hG.comp (measurable_const.prodMk (rootAt_cont hr).measurable)
    show ∫⁻ t, _ ∂unitLaw + ∫⁻ t, _ ∂unitLaw = 1
    rw [← lintegral_add_left mt]
    simp only [add_tsub_cancel_of_le (h1 _), lintegral_one, measure_univ]
  have q2 : K univ ≤ ∫⁻ r, mean G r ∂K + ∫⁻ r, mean (fun x => 1 - G x) r ∂K := by
    have mGr : Measurable fun r : Rec W => G (r.1, r.2.1) := hG.comp mu
    rw [← hu G hG, ← hu _ mG', ← lintegral_add_left mGr]
    simp only [add_tsub_cancel_of_le (h1 _), lintegral_one]; exact le_rfl
  obtain ⟨V, mV, hV⟩ := fibre_mean (J := K) (u := Prod.fst) measurable_fst hv (F := mean G) (F' := mean fun x => 1 - G x)
    (fun r r' h h' e => mean_congr hW h h' e hG) (fun r r' h h' e => mean_congr hW h h' e mG') q1 q2
  exact ⟨V, mV, hJK.ae_le hV⟩

/-- What holds at the root holds at almost every root. -/
theorem root_ae (hW : Kind W ρ) (H : CutLaw W ρ M ν around J) {U : Set (Base W × ℂ)} (hU : MeasurableSet U) (h : ∀ᵐ r ∂J, (r.1, r.2.1) ∈ U) :
    ∀ᵐ r ∂J, ∀ᵐ t ∂unitLaw, (r.1, rootAt r t) ∈ U := by
  have := cut_sigma H
  have m1 : Measurable (Uᶜ.indicator (1 : Base W × ℂ → ℝ≥0∞)) := measurable_one.indicator hU.compl
  obtain ⟨V, mV, hV⟩ := mean_base hW H m1 fun x => indicator_le_self' (fun _ _ => zero_le) x
  have h0 : ∫⁻ r, V r.1 ∂J = 0 := by
    rw [← lintegral_congr_ae hV]
    refine (H.uniform _ m1).symm.trans ((lintegral_congr_ae (h.mono fun r hr => ?_)).trans lintegral_zero)
    exact indicator_of_notMem (s := Uᶜ) (fun hn => hn hr) _
  have mVr : Measurable fun r : Rec W => V r.1 := mV.comp measurable_fst
  rw [lintegral_eq_zero_iff mVr] at h0
  filter_upwards [h0, hV, H.valid] with r a b hr
  have mt : Measurable fun t => Uᶜ.indicator (1 : Base W × ℂ → ℝ≥0∞) (r.1, rootAt r t) :=
    m1.comp (measurable_const.prodMk (rootAt_cont hr).measurable)
  have h2 : ∫⁻ t, Uᶜ.indicator (1 : Base W × ℂ → ℝ≥0∞) (r.1, rootAt r t) ∂unitLaw = 0 := b.trans a
  rw [lintegral_eq_zero_iff mt] at h2
  filter_upwards [h2] with t ht
  by_contra hn
  rw [Pi.zero_apply, indicator_of_mem hn] at ht
  exact one_ne_zero ht

theorem graph_tools (hW : Kind W ρ) (H : CutLaw W ρ M ν around J) {Φ : Rim × Core → ℝ≥0∞} (hΦ : Measurable Φ) (h1 : ∀ c, Φ c ≤ 1) :
    ∃ (U : Set (Base W × ℂ)) (g : Base W × ℂ → ℝ≥0∞), MeasurableSet U ∧ Measurable g ∧ (∀ x, g x ≤ 1) ∧
      (∀ x ∈ U, ∃ O I, LoopHole W ρ x.1.1.1 x.1.1.2 x.1.2 x.2 O I ∧ g x = Φ (O, I)) ∧
      ∀ᵐ r ∂J, (r.1, r.2.1) ∈ U ∧ g (r.1, r.2.1) = Φ (r.rim, r.core) := by
  obtain ⟨Z, hZ, mZ, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 H.valid)
  let e : (Base W × ℂ) × (Rim × Core) → Rec W := fun q => (q.1.1, q.1.2, q.2)
  have me : Measurable e := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hv : ∀ q, e q ∉ Z → LoopHole W ρ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2 := fun q hq => by_contra fun hn => hq (hZ hn)
  obtain ⟨mU, f, mf, hf⟩ := graph_std (G := e ⁻¹' Zᶜ) (me mZ.compl)
    (fun x c c' h h' => P612.window_cut_unique_at_root hW (hv _ h) (hv _ h')) (fun q => Φ q.2) (hΦ.comp measurable_snd)
  refine ⟨_, fun x => min (f x) 1, mU, mf.min measurable_const, fun x => min_le_right _ _, ?_, ?_⟩
  · rintro x ⟨⟨x', c⟩, hq, rfl⟩
    refine ⟨c.1, c.2, hv _ hq, ?_⟩
    show min (f x') 1 = Φ c
    rw [hf x' c hq]
    exact min_eq_left (h1 _)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with r hr
    have hq : ((r.1, r.2.1), (r.rim, r.core)) ∈ e ⁻¹' Zᶜ := hr
    refine ⟨⟨_, hq, rfl⟩, ?_⟩
    show min (f (r.1, r.2.1)) 1 = _
    rw [hf _ _ hq]
    exact min_eq_left (h1 _)

/-- The sum over the loops around 0. -/
def around0 (Γ : LoopCollection) (v : Loop → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i : Occurrence Γ, if S08.surroundsZero (occurrenceLoop i) then v (occurrenceLoop i) else 0

theorem lintegral_counting (Γ : LoopCollection) {v : Loop → ℝ≥0∞} (hv : Measurable v) : ∫⁻ L, v L ∂counting around Γ = around0 Γ v := by
  have mA : MeasurableSet {L : Loop | (Γ, L) ∈ S49.around} := measurable_prodMk_left P613.measurableSet_around
  rw [counting, ← lintegral_indicator mA, S08.loopCounting, lintegral_sum_measure, around0]
  refine tsum_congr fun i => ?_
  rw [lintegral_dirac' _ (hv.indicator mA)]
  rfl

/-- **The integral over a cut law.** -/
theorem cut_integral (hW : Kind W ρ) (H : CutLaw W ρ M ν around J) {Φ : Rim × Core → ℝ≥0∞} (hΦ : Measurable Φ) (h1 : ∀ c, Φ c ≤ 1) :
    ∃ T : Fld W × LoopCollection → ℝ≥0∞, Measurable T ∧ ∫⁻ r, Φ (r.rim, r.core) ∂J = ∫⁻ x, T x ∂M.prod ν ∧
      ∀ᵐ x ∂M.prod ν, ∃ v : Loop → ℝ≥0∞, (∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) → Val ρ Φ (x, occurrenceLoop i) (v (occurrenceLoop i))) ∧
        T x = around0 x.2 v := by
  obtain ⟨U, g, mU, mg, g1, hU, hr⟩ := graph_tools hW H hΦ h1
  obtain ⟨V, mV, hV⟩ := mean_base hW H mg g1
  have hR := root_ae hW H mU (hr.mono fun _ h => h.1)
  let κ : Kernel (Fld W × LoopCollection) Loop := (P612.countKernel H.count).comap Prod.snd measurable_snd
  have : IsSFiniteKernel κ := by unfold κ; infer_instance
  refine ⟨fun x => ∫⁻ L, V (x, L) ∂counting around x.2, Measurable.lintegral_kernel_prod_right' (κ := κ) mV, ?_, ?_⟩
  · calc _ = ∫⁻ r, g (r.1, r.2.1) ∂J := lintegral_congr_ae (hr.mono fun r h => h.2.symm)
      _ = ∫⁻ r, mean g r ∂J := H.uniform g mg
      _ = ∫⁻ r, V r.1 ∂J := lintegral_congr_ae hV
      _ = ∫⁻ b, V b ∂J.map Prod.fst := (lintegral_map mV measurable_fst).symm
      _ = _ := by
        rw [H.base, Measure.lintegral_bind (P793.measurable_base H.count).aemeasurable mV.aemeasurable]
        exact lintegral_congr fun x => lintegral_map mV measurable_prodMk_left
  · filter_upwards [all_loops H (hV.and (hR.and H.valid))] with x hx
    refine ⟨fun L => V (x, L), fun i hi => ?_, lintegral_counting x.2 (mV.comp measurable_prodMk_left)⟩
    obtain ⟨r, e, h2, h3, h4⟩ := hx i hi
    refine ⟨r, fun z => g ((x, occurrenceLoop i), z), {z | ((x, occurrenceLoop i), z) ∈ U}, e, h4, mg.comp measurable_prodMk_left, fun z => g1 _,
      measurable_prodMk_left mU, fun z hz => hU _ hz, ?_, ?_⟩
    · filter_upwards [h3] with t ht
      rw [e] at ht; exact ht
    · show V (x, occurrenceLoop i) = _
      rw [← e, ← h2]; rfl

end
end CriticalFK.P941
