import CriticalFK.P1677Local
import CriticalFK.P1645Plan

/-! P1677: `P1645.Gap4`, from the raw path to one path of `uniformSplitLaw`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1677
open S08 S07 P1153 P1645

/-- The clock factor of `limPath`. -/
def fac (l : ℝ) : ℝ≥0 := Real.toNNReal l⁻¹

theorem fac_pos {l : ℝ} (hl : 0 < l) : 0 < fac l := Real.toNNReal_pos.2 (inv_pos.2 hl)

theorem tot_limPath (v : CornerPath) (l : ℝ) (t : ℝ≥0) : tot (P661.limPath v l) t = l * (v.2.val (fac l * t)).1 + l * (v.2.val (fac l * t)).2 := rfl

/-- Good cuts lie before the lifetime. -/
theorem good_before {v : CornerPath} (hv : CornerRegular v) {l : ℝ} {σ : Spec} (h : GoodSpec (P661.limPath v l) σ) :
    ((fac l * (cutOf (P661.limPath v l) σ).1 : ℝ≥0) : ℝ≥0∞) < v.1 := by
  by_contra hn
  rcases σ with t | ⟨κ, f, r, b⟩
  · have h1 : 0 < tot (P661.limPath v l) t := h
    have h2 : v.2.val (fac l * t) = 0 := hv.2.2.2.2.2.1 _ (not_lt.1 hn)
    rw [tot_limPath, h2] at h1
    simp at h1
  · have hr := rankTime_spec h.2
    set τ := rankTime (P661.limPath v l) κ f r with hτ
    have hn' : ¬ ((fac l * τ : ℝ≥0) : ℝ≥0∞) < v.1 := hn
    have h1 : ContinuousAt (fun t => P661.limPath v l t) τ := P661.limPath_cont hv fun a ha => hn' ha.2.1
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
    have h2 : ContinuousAt (tot (P661.limPath v l)) τ := h0.continuousAt.comp h1
    have h3 : G (P661.limPath v l) τ = 0 := by
      rcases eq_or_ne τ 0 with e | e
      · rw [e]; exact G_zero _
      · have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 e⟩
        unfold G
        rw [tendsto_nhds_unique (tot_left _ τ) (h2.tendsto.mono_left nhdsWithin_le_nhds), sub_self]
    have h4 := hr.2.1
    have h5 : (0 : ℝ) < κ := by exact_mod_cast hr.1
    rw [h3, abs_zero] at h4
    linarith

/-- Paths which agree before `H` have limit paths which agree before `H / fac l`. -/
theorem agree_of {l : ℝ} (hl : 0 < l) {H : ℝ≥0} {v v' : CornerPath} (h : ∀ r < H, v'.2.val r = v.2.val r) :
    Agree (H / fac l) (P661.limPath v l) (P661.limPath v' l) := by
  intro r hr
  have h1 : fac l * r < H := by rwa [mul_comm, ← lt_div_iff₀ (fac_pos hl)]
  rw [P661.limPath_apply, P661.limPath_apply]
  have h2 := h _ h1
  unfold fac at h2
  rw [h2]

variable {N : ℕ}

/-- The values of a list of windows on a path. -/
def vals (W : Fin N → F14.Side × Spec × Spec) (w : S12.SidePath) (k : Fin N) : ℝ :=
  lowLim w (W k).1 (cutOf w (W k).2.1) (cutOf w (W k).2.2)

def starts (w : S12.SidePath) (s : F14.Side) : ℝ := sideVal w s 0

abbrev sides (W : Fin N → F14.Side × Spec × Spec) (k : Fin N) : F14.Side := (W k).1

/-- An accidental relation, on a path seen only before `K`. -/
def Bad (W : Fin N → F14.Side × Spec × Spec) (e : Fin N → ℤ) (c : ℝ) (K : ℝ≥0) (w : S12.SidePath) : Prop :=
  (∀ k, (RawSpec w (W k).2.1 ∧ (cutOf w (W k).2.1).1 < K) ∧ RawSpec w (W k).2.2 ∧ (cutOf w (W k).2.2).1 < K) ∧
    ∑ k, (e k : ℝ) * vals W w k = c ∧ ¬ Cancels (sides W) e (vals W w) (starts w)

theorem Bad.agree {W : Fin N → F14.Side × Spec × Spec} {e : Fin N → ℤ} {c : ℝ} {K : ℝ≥0} {w w' : S12.SidePath} (h : Agree K w w')
    (hb : Bad W e c K w) : Bad W e c K w' := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hc := fun k => h.cut (h1 k).1.1 (h1 k).1.2
  have hc' := fun k => h.cut (h1 k).2.1 (h1 k).2.2
  have hy : vals W w' = vals W w := funext fun k => by
    unfold vals
    rw [(hc k).2, (hc' k).2, h.low _ (h1 k).2.2]
  refine ⟨fun k => ⟨⟨(hc k).1, by rw [(hc k).2]; exact (h1 k).1.2⟩, (hc' k).1, by rw [(hc' k).2]; exact (h1 k).2.2⟩, by rw [hy]; exact h2, ?_⟩
  have hK : 0 < K := by
    by_contra hK
    exact h3 fun k => absurd ((h1 k).1.2) (not_lt.2 ((not_lt.1 hK).trans zero_le))
  have ha : starts w' = starts w := funext fun s => h.val s hK
  rwa [hy, ha]

/-! Measurability. -/

theorem measurable_coef (S : Fin N → F14.Side) (e : Fin N → ℤ) (s : F14.Side) {X : Type*} [MeasurableSpace X] {y : X → Fin N → ℝ} {x : X → ℝ}
    (hy : Measurable y) (hx : Measurable x) : Measurable fun q => coef S e (y q) s (x q) := by
  unfold coef
  simp only [Finset.sum_filter]
  refine Finset.measurable_sum _ fun k _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const (S k = s)).inter (measurableSet_eq_fun ((measurable_pi_apply k).comp hy) hx)

theorem meas_cancels (S : Fin N → F14.Side) (e : Fin N → ℤ) : MeasurableSet {q : (Fin N → ℝ) × (F14.Side → ℝ) | Cancels S e q.1 q.2} := by
  unfold Cancels
  simp only [ofPred_forall]
  refine .iInter fun k => ?_
  have hk : Measurable fun q : (Fin N → ℝ) × (F14.Side → ℝ) => q.1 k := (measurable_pi_apply k).comp measurable_fst
  have ha : Measurable fun q : (Fin N → ℝ) × (F14.Side → ℝ) => q.2 (S k) := (measurable_pi_apply _).comp measurable_snd
  have h1 := (measurableSet_eq_fun hk measurable_const (g := fun _ => (0 : ℝ)))
  have h2 := measurableSet_eq_fun hk ha
  have h3 : MeasurableSet {q : (Fin N → ℝ) × (F14.Side → ℝ) | coef S e q.1 (S k) (q.1 k) = 0} :=
    measurable_coef S e (S k) measurable_fst hk (measurableSet_singleton 0)
  convert h1.union (h2.union h3) using 1
  ext q
  simp only [mem_ofPred_eq, mem_union]
  tauto

theorem meas_sum (e : Fin N → ℤ) (c : ℝ) : MeasurableSet {q : (Fin N → ℝ) × (F14.Side → ℝ) | ∑ k, (e k : ℝ) * q.1 k = c} :=
  measurableSet_eq_fun (Finset.measurable_sum _ fun k _ => measurable_const.mul ((measurable_pi_apply k).comp measurable_fst)) measurable_const

theorem meas_fit (S : Fin N → F14.Side) (e : Fin N → ℤ) (c l : ℝ) :
    MeasurableSet {q : (Fin N → ℝ) × (F14.Side → ℝ) | Fit S e c l q.1 q.2} := by
  have ha : ∀ s, Measurable fun q : (Fin N → ℝ) × (F14.Side → ℝ) => q.2 s := fun s => (measurable_pi_apply s).comp measurable_snd
  have h1 : MeasurableSet {q : (Fin N → ℝ) × (F14.Side → ℝ) | q.2 .left + q.2 .right = l} :=
    measurableSet_eq_fun ((ha _).add (ha _)) measurable_const
  have h2 : MeasurableSet {q : (Fin N → ℝ) × (F14.Side → ℝ) | coef S e q.1 .left (q.2 .left) = coef S e q.1 .right (q.2 .right)} :=
    measurableSet_eq_fun (measurable_coef S e _ measurable_fst (ha _)) (measurable_coef S e _ measurable_fst (ha _))
  convert h1.inter ((meas_sum e c).compl.union ((meas_cancels S e).inter h2)) using 1
  ext q
  simp only [Fit, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
  tauto

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {w : X → S12.SidePath}

theorem aemeas_read (hM : LowMeasurable) (hw : Measurable w) (W : Fin N → F14.Side × Spec × Spec) :
    AEMeasurable (fun x => (vals W (w x), starts (w x))) μ := by
  refine AEMeasurable.prodMk (aemeasurable_pi_iff.2 fun k => ?_) (Measurable.aemeasurable (Measurable.of_eval fun s => ?_))
  · exact ((hM X μ w (fun _ => (W k).2.1) (fun _ => (W k).2.2) hw measurable_const measurable_const).1 _).aemeasurable
  · exact (P661.eval_measurable 0 (ix s)).comp hw

theorem null_good (hM : LowMeasurable) (hw : Measurable w) (σ : Spec) : NullMeasurableSet {x | GoodSpec (w x) σ} μ :=
  (hM X μ w (fun _ => σ) (fun _ => σ) hw measurable_const measurable_const).2.1

theorem null_raw (hM : LowMeasurable) (hw : Measurable w) (σ : Spec) : NullMeasurableSet {x | RawSpec (w x) σ} μ := by
  rcases σ with t | ⟨κ, f, r, b⟩
  · exact (MeasurableSet.const True).nullMeasurableSet
  · exact null_good hM hw (.inr (κ, f, r, b))

theorem null_bad (hM : LowMeasurable) (hw : Measurable w) (W : Fin N → F14.Side × Spec × Spec) (e : Fin N → ℤ) (c : ℝ) (K : ℝ≥0) :
    NullMeasurableSet {x | Bad W e c K (w x)} μ := by
  have ht : ∀ σ, NullMeasurableSet {x | (cutOf (w x) σ).1 < K} μ := fun σ =>
    (hM X μ w (fun _ => σ) (fun _ => σ) hw measurable_const measurable_const).2.2 measurableSet_Iio
  have h1 : NullMeasurableSet {x | ∀ k, (RawSpec (w x) (W k).2.1 ∧ (cutOf (w x) (W k).2.1).1 < K) ∧
      RawSpec (w x) (W k).2.2 ∧ (cutOf (w x) (W k).2.2).1 < K} μ := by
    simp only [ofPred_forall]
    exact .iInter fun k => ((null_raw hM hw _).inter (ht _)).inter ((null_raw hM hw _).inter (ht _))
  exact h1.inter ((aemeas_read hM hw W).nullMeasurableSet_preimage ((meas_sum e c).inter (meas_cancels (sides W) e).compl))

end

/-! One corner path. -/

theorem measurable_lim (l : ℝ) : Measurable fun v : CornerPath => P661.limPath v l :=
  limPath_measurable.comp (measurable_id.prodMk measurable_const)

theorem corner_cancels (hR : RawGeneric) (hM : LowMeasurable) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {l : ℝ} (hl : 0 < l) (c : ℝ)
    (W : Fin N → F14.Side × Spec × Spec) (e : Fin N → ℤ) : ∀ᵐ v ∂cornerLaw z,
      (∀ k, GoodSpec (P661.limPath v l) (W k).2.1 ∧ GoodSpec (P661.limPath v l) (W k).2.2) →
        ∑ k, (e k : ℝ) * vals W (P661.limPath v l) k = c → Cancels (sides W) e (vals W (P661.limPath v l)) (starts (P661.limPath v l)) := by
  obtain ⟨hP, hL⟩ := P149.L5_1_of
  obtain ⟨hQ, hreg, -⟩ := hL z hz
  have hstop : ∀ (H : ℝ≥0) (w : RawPath), ∀ r < H, (P145.stopPath H w).val r = w.val r := fun H w r hr => by
    change w.val (min r H) = _; rw [min_eq_left hr.le]
  have h1 : ∀ᵐ v ∂cornerLaw z, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 → P145.stopPath (TopologicalSpace.denseSeq ℝ≥0 i) v.2 ∉
      {w : RawPath | Bad W e c (TopologicalSpace.denseSeq ℝ≥0 i / fac l) (P661.limPath (⊤, w) l)} := by
    refine ae_all_iff.2 fun i => P149.corner_prefix_avoids hQ _ (fun μ _ => ?_) ?_
    · exact null_bad hM ((measurable_lim l).comp (measurable_const.prodMk measurable_id)) W e c _
    · filter_upwards [hR _ hP z hz.1 hz.2 l hl c N W e] with w hw hb
      have hb' : Bad W e c (TopologicalSpace.denseSeq ℝ≥0 i / fac l) (rawSides z l w) :=
        Bad.agree (agree_of hl (v := (⊤, P145.stopPath _ (P145.shiftPath z w))) (v' := (⊤, P145.shiftPath z w))
          fun r hr => (hstop _ _ r hr).symm) hb
      exact hb'.2.2 fun k h0 h2 => hw (fun k => ⟨(hb'.1 k).1.1, (hb'.1 k).2.1⟩) hb'.2.1 _ _ h0 h2
  filter_upwards [h1, hreg] with v hv hr hg hc
  by_contra hn
  have hbound : ∃ T : ℝ≥0, (T : ℝ≥0∞) < v.1 ∧ ∀ k, fac l * (cutOf (P661.limPath v l) (W k).2.1).1 ≤ T ∧
      fac l * (cutOf (P661.limPath v l) (W k).2.2).1 ≤ T := by
    let g : Fin N → ℝ≥0 := fun k => max (fac l * (cutOf (P661.limPath v l) (W k).2.1).1) (fac l * (cutOf (P661.limPath v l) (W k).2.2).1)
    refine ⟨Finset.univ.sup g, ?_, fun k => ?_⟩
    · have h2 : ∀ s : Finset (Fin N), ((s.sup g : ℝ≥0) : ℝ≥0∞) < v.1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using hr.1
        | insert a s _ ih =>
          rw [Finset.sup_insert, ENNReal.coe_max, ENNReal.coe_max]
          exact max_lt (max_lt (good_before hr (hg a).1) (good_before hr (hg a).2)) ih
      exact h2 _
    · have h2 : g k ≤ Finset.univ.sup g := Finset.le_sup (Finset.mem_univ k)
      exact ⟨(le_max_left _ _).trans h2, (le_max_right _ _).trans h2⟩
  obtain ⟨T, hT, hk⟩ := hbound
  obtain ⟨i, h2, h3⟩ := P143.exists_dn hT
  have hlt : ∀ t : ℝ≥0, fac l * t ≤ T → t < TopologicalSpace.denseSeq ℝ≥0 i / fac l := fun t ht => by
    rw [lt_div_iff₀ (fac_pos hl), mul_comm]; exact ht.trans_lt h2
  refine hv i h3 (Bad.agree (w := P661.limPath v l) (agree_of hl fun r hr => hstop _ _ r hr) ⟨fun k => ?_, hc, hn⟩)
  exact ⟨⟨raw_of_good (hg k).1, hlt _ (hk k).1⟩, raw_of_good (hg k).2, hlt _ (hk k).2⟩

/-- **`P1645.Gap4`**. -/
theorem Gap4_of : CriticalFK.P1645.Gap4 := by
  intro hR hM l hl c N W e
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf : IsFiniteMeasure (uniformSplitLaw 1) := by
    refine ⟨?_⟩
    rw [uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
    calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
      _ < ⊤ := by simp
  let p : CornerPath → Prop := fun v => (∀ k, GoodSpec (P661.limPath v l) (W k).2.1 ∧ GoodSpec (P661.limPath v l) (W k).2.2) →
    Fit (sides W) e c l (vals W (P661.limPath v l)) (starts (P661.limPath v l))
  have hn : NullMeasurableSet {v | p v} (uniformSplitLaw 1) := by
    have h1 : NullMeasurableSet {v : CornerPath | ∀ k, GoodSpec (P661.limPath v l) (W k).2.1 ∧ GoodSpec (P661.limPath v l) (W k).2.2}
        (uniformSplitLaw 1) := by
      simp only [ofPred_forall]
      exact .iInter fun k => (null_good hM (measurable_lim l) _).inter (null_good hM (measurable_lim l) _)
    have h2 := (aemeas_read (μ := uniformSplitLaw 1) hM (measurable_lim l) W).nullMeasurableSet_preimage (meas_fit (sides W) e c l)
    convert h1.compl.union h2 using 1
    ext v
    simp only [p, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
    tauto
  have hsp : ∀ᵐ u ∂(volume.restrict (Ioo (0:ℝ) 1)), u ∉ Special c l :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((countable_range _).measure_zero _))
  have key : ∀ᵐ v ∂uniformSplitLaw 1, p v := by
    refine P1644.ae_mix hk.aemeasurable hn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsp] with u hu hs
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
    filter_upwards [corner_cancels hR hM hz hl c W e, (P149.L5_1_of.2 _ hz).1.2.2.1] with v h1 h2 hg
    have h0 : fac l * 0 = 0 := mul_zero _
    refine fit_of hl ?_ ?_ hs (h1 hg)
    · change l * (v.2.val (fac l * 0)).1 = l * u
      rw [h0, h2.1, one_mul]
    · change l * (v.2.val (fac l * 0)).2 = l * (1 - u)
      rw [h0, h2.1]
      change l * (1 * (1 - u)) = _
      rw [one_mul]
  filter_upwards [key] with v hv
  intro w y hg hc
  exact (hv hg).result hc

end CriticalFK.P1677
#print axioms CriticalFK.P1677.Gap4_of
