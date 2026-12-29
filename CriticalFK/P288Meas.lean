import CriticalFK.P288Close
import IGBlueprint.Lib.FwdMeas

/-! P288, 15: measurability of the good times. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

namespace CriticalFK.P288.Geo

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdHull fwdMap IsForwardSol)

/-- The samples are observed up to time `t`. -/
structure Upto {Ω : Type} (m : MeasurableSpace Ω) (t : ℝ≥0) (X : Ω → Stage) : Prop where
  cW : ∀ ω, Continuous (X ω).W
  mW : ∀ r ≤ t, Measurable[m] fun ω => (X ω).W r
  mV : ∀ s, ∀ r ≤ t, Measurable[m] fun ω => (X ω).V s 0 r

variable {Ω : Type} {m : MeasurableSpace Ω} {t s : ℝ≥0} {X : Ω → Stage}

theorem Upto.mono (h : Upto m t X) (hs : s ≤ t) : Upto m s X := ⟨h.cW, fun r hr => h.mW r (hr.trans hs), fun σ r hr => h.mV σ r (hr.trans hs)⟩

theorem Upto.fwd (h : Upto m t X) {z : ℂ} (hz : 0 < z.im) : Measurable[m] fun ω => fwdMap (drv (X ω)) t z := by
  have e : (fun ω => fwdMap (drv (X ω)) t z) = (fun g => fwdMap (QuantumZipper.extIccPath t.2 g) t z) ∘
      fun ω => FwdMeas.cut (t : ℝ) ⟨(X ω).W, h.cW ω⟩ := by
    funext ω
    exact FwdMeas.fwdMap_wof_eq (t : ℝ) t.2 ⟨(X ω).W, h.cW ω⟩ z
  rw [e]
  refine (FwdMeas.measurable_fz hz t.2).comp (ContinuousMap.measurable_iff_eval.2 fun x => ?_)
  exact h.mW _ (Real.toNNReal_le_iff_le_coe.2 x.2.2)

theorem Upto.gap (h : Upto m t X) (σ : Side) : Measurable[m] fun ω => gap (X ω) σ t :=
  ((h.mV σ t le_rfl).sub (h.mW t le_rfl)).const_mul _

theorem Upto.pos (h : Upto m t X) (σ : Side) {z : ℂ} (hz : 0 < z.im) : Measurable[m] fun ω => pos (X ω) σ t z :=
  ((h.fwd hz).const_mul _).sub (Complex.measurable_ofReal.comp (h.gap σ))

theorem al_iff {a : Stage} (hc : Continuous a.W) {t : ℝ≥0} {z : ℂ} (hz : 0 < z.im) : Al a t z ↔ 0 < (fwdMap (drv a) t z).im := by
  constructor
  · rintro ⟨u, hu⟩
    rw [QuantumZipper.ASep.fwdMap_eq_any hu (t := (t : ℝ)) ⟨t.2, le_rfl⟩]
    exact (QuantumZipper.im_isForwardSol_le (W := drv a) (hc.comp continuous_real_toNNReal) hz hu).2 t ⟨t.2, le_rfl⟩
  · intro h
    by_contra hn
    have : fwdMap (drv a) t z = 0 := dif_neg hn
    rw [this] at h
    exact lt_irrefl _ h

/-- `q` is alive and relatively near to the force point on the side `σ`. -/
def Near (a : Stage) (σ : Side) (θ : ℝ) (q : ℂ) (t : ℝ≥0) : Prop := 0 < (fwdMap (drv a) t q).im ∧ ‖pos a σ t q‖ < θ * gap a σ t

/-- The first such time in the finite set `T`. -/
def Fst (T : Finset ℝ≥0) (a : Stage) (σ : Side) (θ : ℝ) (q : ℂ) (t : ℝ≥0) : Prop :=
  Near a σ θ q t ∧ ∀ t' ∈ T, t' < t → ∀ σ', ¬ Near a σ' θ q t'

theorem Upto.near (h : Upto m t X) (σ : Side) (θ : ℝ) {q : ℂ} (hq : 0 < q.im) : MeasurableSet[m] {ω | Near (X ω) σ θ q t} :=
  (measurableSet_lt measurable_const (Complex.measurable_im.comp (h.fwd hq))).inter
    (measurableSet_lt (h.pos σ hq).norm ((h.gap σ).const_mul θ))

theorem Upto.fst (h : Upto m t X) (T : Finset ℝ≥0) (σ : Side) (θ : ℝ) {q : ℂ} (hq : 0 < q.im) : MeasurableSet[m] {ω | Fst T (X ω) σ θ q t} := by
  have e : {ω | Fst T (X ω) σ θ q t} = {ω | Near (X ω) σ θ q t} ∩ ⋂ t' ∈ T, ⋂ (_ : t' < t), ⋂ σ' : Side, {ω | Near (X ω) σ' θ q t'}ᶜ := by
    ext ω; simp only [Fst, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
  rw [e]
  have : Countable Side := by
    refine Function.Injective.countable (f := fun s : Side => match s with | .left => 0 | .right => 1) (β := ℕ) ?_
    intro a b hab; cases a <;> cases b <;> simp_all
  refine (h.near σ θ hq).inter (Finset.measurableSet_biInter _ fun t' _ => MeasurableSet.iInter fun ht => MeasurableSet.iInter fun σ' => ?_)
  exact ((h.mono ht.le).near σ' θ hq).compl

theorem exists_fst {T : Finset ℝ≥0} {a : Stage} {θ : ℝ} {q : ℂ} (h : ∃ t ∈ T, ∃ σ, Near a σ θ q t) : ∃ t ∈ T, ∃ σ, Fst T a σ θ q t := by
  classical
  have hne : (T.filter fun t => ∃ σ, Near a σ θ q t).Nonempty := by
    obtain ⟨t, ht, h⟩ := h
    exact ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩
  obtain ⟨h1, σ, h2⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  refine ⟨_, h1, σ, h2, fun t' ht' hlt σ' hn => ?_⟩
  exact absurd (Finset.min'_le _ t' (Finset.mem_filter.2 ⟨ht', σ', hn⟩)) (not_le.2 hlt)

/-- Integrals along the path are measurable. -/
theorem meas_int {g : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (g · ω)) (hm : ∀ t, Measurable[m] (g t)) {φ : ℝ → ℝ} (hφ : Measurable φ) (x y : ℝ) (hxy : x ≤ y) :
    Measurable[m] fun ω => ∫ u in x..y, φ (g u.toNNReal ω) := by
  have hj : Measurable fun p : ℝ × Ω => g p.1.toNNReal p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (s : ℝ) ω => g s.toNNReal ω) (fun ω => (hc ω).comp continuous_real_toNNReal) fun s => hm _
  simp only [intervalIntegral.integral_of_le hxy]
  exact ((hφ.comp hj).stronglyMeasurable.integral_prod_left').measurable

/-- The failure of the bound is seen at a time of a countable set. -/
theorem not_slow_iff {a : Stage} {σ : Side} (hc : Continuous (gap a σ)) {K : ℝ} {t : ℝ≥0} : ¬ Slow a σ K t ↔ ∃ i : ℕ, t < denseSeq ℝ≥0 i ∧
    (∃ n : ℕ, ∀ j : ℕ, t ≤ denseSeq ℝ≥0 j → denseSeq ℝ≥0 j ≤ denseSeq ℝ≥0 i → 1 / ((n : ℝ) + 1) ≤ gap a σ (denseSeq ℝ≥0 j)) ∧
    K * gap a σ (denseSeq ℝ≥0 i) * Real.exp (3 / 2 * ∫ x in (t : ℝ)..(denseSeq ℝ≥0 i), 1 / gap a σ x.toNNReal ^ 2) < gap a σ t := by
  constructor
  · intro h
    unfold Slow at h
    push Not at h
    obtain ⟨r, htr, hp, hlt⟩ := h
    obtain ⟨b, hb, hb'⟩ : ∃ b, r < b ∧ ∀ u ∈ Ico r b, 0 < gap a σ u := by
      have h1 : ∀ᶠ u in 𝓝[≥] r, 0 < gap a σ u := nhdsWithin_le_nhds ((hc.tendsto r).eventually (lt_mem_nhds (hp r htr le_rfl)))
      obtain ⟨b, hb, hb'⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h1
      exact ⟨b, hb, fun u hu => hb' hu⟩
    obtain ⟨c, hrc, hcb⟩ := exists_between hb
    have hpc : ∀ u, t ≤ u → u ≤ c → 0 < gap a σ u := fun u h1 h2 => by
      rcases le_total u r with h3 | h3
      · exact hp u h1 h3
      · exact hb' u ⟨h3, h2.trans_lt hcb⟩
    let cl : ℝ → ℝ≥0 := fun x => max t (min x.toNNReal c)
    have hcl : Continuous cl := continuous_const.max (continuous_real_toNNReal.min continuous_const)
    have htc : t ≤ c := htr.trans hrc.le
    have hf : Continuous fun x => 1 / gap a σ (cl x) ^ 2 := continuous_const.div ((hc.comp hcl).pow 2) fun x =>
      (pow_pos (hpc _ (le_max_left _ _) (max_le htc (min_le_right _ _))) 2).ne'
    let J : ℝ≥0 → ℝ := fun y => K * gap a σ y * Real.exp (3 / 2 * ∫ x in (t : ℝ)..y, 1 / gap a σ (cl x) ^ 2)
    have hJ : Continuous J := by
      have h1 : Continuous fun y : ℝ => ∫ x in (t : ℝ)..y, 1 / gap a σ (cl x) ^ 2 := intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) _
      have h2 : Continuous fun y : ℝ≥0 => ∫ x in (t : ℝ)..(y : ℝ), 1 / gap a σ (cl x) ^ 2 := h1.comp NNReal.continuous_coe
      exact (continuous_const.mul hc).mul (Real.continuous_exp.comp (continuous_const.mul h2))
    have hJe : ∀ y : ℝ≥0, t ≤ y → y ≤ c → J y = K * gap a σ y * Real.exp (3 / 2 * ∫ x in (t : ℝ)..y, 1 / gap a σ x.toNNReal ^ 2) := fun y h1 h2 => by
      have : (∫ x in (t : ℝ)..y, 1 / gap a σ (cl x) ^ 2) = ∫ x in (t : ℝ)..y, 1 / gap a σ x.toNNReal ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hx
        simp only [cl, min_eq_left ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans h2), max_eq_right (NNReal.le_toNNReal_of_coe_le hx.1)]
      simp only [J, this]
    have h1 : ∀ᶠ y in 𝓝[>] r, J y < gap a σ t := nhdsWithin_le_nhds ((hJ.tendsto r).eventually (gt_mem_nhds (by rw [hJe r htr hrc.le]; exact hlt)))
    obtain ⟨d, hd, hd'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
    obtain ⟨i, hy⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := r) (b := min c d)) (nonempty_Ioo.2 (lt_min hrc hd))
    have hyc : denseSeq ℝ≥0 i ≤ c := (hy.2.trans_le (min_le_left _ _)).le
    have hty : t < denseSeq ℝ≥0 i := htr.trans_lt hy.1
    refine ⟨i, hty, ?_, ?_⟩
    · obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := t) (b := c)).exists_isMinOn (nonempty_Icc.2 htc) hc.continuousOn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpc u₀ hu₀.1 hu₀.2)
      exact ⟨n, fun j h1 h2 => hn.le.trans (hmin ⟨h1, h2.trans hyc⟩)⟩
    · rw [← hJe _ hty.le hyc]
      exact hd' ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩
  · rintro ⟨i, hti, ⟨n, hn⟩, hlt⟩ h
    refine absurd (h _ hti.le fun u h1 h2 => ?_) (not_le.2 hlt)
    have h3 : u ∈ closure (Ioo t (denseSeq ℝ≥0 i)) := by rw [closure_Ioo hti.ne]; exact ⟨h1, h2⟩
    have h4 : u ∈ closure (Ioo t (denseSeq ℝ≥0 i) ∩ range (denseSeq ℝ≥0)) :=
      closure_minimal ((denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Ioo) isClosed_closure h3
    have h5 : closure (Ioo t (denseSeq ℝ≥0 i) ∩ range (denseSeq ℝ≥0)) ⊆ {u | 1 / ((n : ℝ) + 1) ≤ gap a σ u} := by
      refine closure_minimal ?_ (isClosed_le continuous_const hc)
      rintro _ ⟨h6, j, rfl⟩
      exact hn j h6.1.le h6.2.le
    exact lt_of_lt_of_le (by positivity) (h5 h4)

theorem meas_slow (h : ∀ t, Upto m t X) (hc : ∀ ω σ, Continuous (gap (X ω) σ)) (σ : Side) (K : ℝ) (t : ℝ≥0) : MeasurableSet[m] {ω | Slow (X ω) σ K t} := by
  have hg : ∀ u, Measurable[m] fun ω => gap (X ω) σ u := fun u => (h u).gap σ
  have h1 : MeasurableSet[m] {ω | ¬ Slow (X ω) σ K t} := by
    simp only [not_slow_iff (hc _ σ), setOf_exists, setOf_and]
    refine MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter ((MeasurableSet.iUnion fun n => ?_).inter ?_)
    · simp only [setOf_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hg _)
    · by_cases hti : t < denseSeq ℝ≥0 i
      · have h2 := meas_int (m := m) (g := fun u ω => gap (X ω) σ u) (fun ω => hc ω σ) hg (φ := fun x => 1 / x ^ 2) (by fun_prop) t (denseSeq ℝ≥0 i) (NNReal.coe_le_coe.2 hti.le)
        exact measurableSet_lt (((hg _).const_mul K).mul (Real.measurable_exp.comp (h2.const_mul _))) (hg t)
      · have h2 := (meas_int (m := m) (g := fun u ω => gap (X ω) σ u) (fun ω => hc ω σ) hg (φ := fun x => 1 / x ^ 2) (by fun_prop) (denseSeq ℝ≥0 i) t (NNReal.coe_le_coe.2 (not_lt.1 hti))).neg
        simp only [Pi.neg_def, ← intervalIntegral.integral_symm] at h2
        exact measurableSet_lt (((hg _).const_mul K).mul (Real.measurable_exp.comp (h2.const_mul _))) (hg t)
  have h2 := h1.compl
  simpa only [compl_setOf, not_not] using h2

end CriticalFK.P288.Geo
