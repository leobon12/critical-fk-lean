import CriticalFK.P1307Slice
import CriticalFK.P1307Chars
import CriticalFK.P1307Tests
import CriticalFK.P1205Code
import IGBlueprint.Lib.N21_2FinOut

/-! P1307: the constant mean at almost every fixed outer wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal Distributions
namespace CriticalFK.P1307
open S10 P801 P202 P1171
open IGBlueprint.Root80_5 (block exists_block Disc)

theorem side_adm {V : S10.Wall} (h1 : V.Valid) (h2 : pole ∉ V.loop.trace) {t : Side} {W : Window}
    (h : W ≤ sideWindow V t) : ZBAdmissible W :=
  IGBlueprint.Lib.N26_1Fin.adm_mono (admissible_of_dirichlet (side_dirichlet h1 h2 t)) h

theorem mass_tendsto {l : List Disc} (c : ℝ) {u : ℕ → BT l} {p : BT l}
    (h : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun n => c * ∫ z, pl (u n) z) atTop (𝓝 (c * ∫ z, pl p z)) := by
  have hr : ∀ φ : PlaneTest, regular ⊤ (fun _ => c) φ = c * ∫ z, φ z := fun φ => by
    rw [MoT.S03F4.regular_eval (locInt_const c _), integral_const_mul]
  simp only [← hr]
  exact ((map_continuous (regular ⊤ fun _ => c)).tendsto _).comp ((continuous_pl.tendsto p).comp h)

/-- The event that a block lies in the cell. -/
def holds (l : List Disc) : Set Window := {W | (block l : Set ℂ) ⊆ points W}

theorem measurableSet_holds (l : List Disc) : MeasurableSet (holds l) :=
  MoT.S05M2.meas_sub (block l).isCompact

theorem measurable_green {E : Marked → Window} (hE : Measurable E) (f : ℂ → ℝ) :
    Measurable fun y => greenCov (points (E y)) f f :=
  IGBlueprint.Lib.N21_2Fin.measurable_greenCov_open (U := fun y => points (E y))
    (fun y => (E y).isOpen) (fun _ hK => hE (MoT.S05M2.meas_sub hK)) f f

/-- The mean at almost every fixed outer wall. -/
theorem mean_all {Λ : Measure Marked} [SigmaFinite (Λ.map Prod.snd)] (M : Kernel S10.Wall Marked)
    [IsMarkovKernel M] (hM : Λ.map (fun y => (y.2, y)) = (Λ.map Prod.snd).compProd M)
    {t : Side} {N : Marked → PlaneField} (hN : Measurable N) {E : Marked → Window}
    (hE : Measurable E)
    (hle : ∀ᵐ y ∂Λ, y.2.Valid ∧ pole ∉ y.2.loop.trace ∧ E y ≤ sideWindow y.2 t)
    {e : S10.Wall → ℝ} (he : Measurable e) (h : CellMean Λ N E e) :
    ∀ᵐ V ∂Λ.map Prod.snd,
      MeanAt (M V) (sideWindow V t) (fun y => restrictField (sideWindow V t) (N y)) E (e V) := by
  have := P1205.window_cg
  have hadm : ∀ᵐ y ∂Λ, ZBAdmissible (E y) := hle.mono fun y hy => side_adm hy.1 hy.2.1 hy.2.2
  let F0 : ∀ l : List Disc, BT l → Marked → ℂ := fun l p y =>
    cis (N y (pl p)) - chr (e y.2 * ∫ z, pl p z) (greenCov (points (E y)) (pl p) (pl p))
  let F : ∀ l : List Disc, BT l → Marked → ℂ := fun l p => (E ⁻¹' holds l).indicator (F0 l p)
  have hem : ∀ c : ℝ, Measurable fun y : Marked => e y.2 * c := fun c =>
    (he.comp measurable_snd).mul_const c
  have hF0 : ∀ l p, Measurable (F0 l p) := fun l p =>
    (continuous_cis.measurable.comp ((measurable_distOn_apply (pl p)).comp hN)).sub
      (measurable_chr (hem _) (measurable_green hE _))
  have hF : ∀ l p, Measurable (F l p) := fun l p => (hF0 l p).indicator (hE (measurableSet_holds l))
  have hFb : ∀ l p y, ‖F l p y‖ ≤ 2 := fun l p y =>
    (norm_indicator_le_norm_self _ _).trans (norm_diff _ _ _)
  have key : ∀ᵐ V ∂Λ.map Prod.snd, ∀ l, ∀ p ∈ allT l, V ∈ (univ : Set S10.Wall) →
      ∀ C, MeasurableSet C → ∫ y in E ⁻¹' C, F l p y ∂M V = 0 := by
    refine ae_all_iff.2 fun l => (ae_ball_iff (allT_countable l)).2 fun p _ => ?_
    refine slice measurable_snd M hM MeasurableSet.univ hE (hF l p) (hFb l p) ?_
    intro B' _ hBm hfin C hC
    rw [setIntegral_indicator (hE (measurableSet_holds l))]
    let A : Set Marked := Prod.snd ⁻¹' B' ∩ E ⁻¹' C ∩ E ⁻¹' holds l
    have hAm : MeasurableSet A :=
      ((measurable_snd hBm).inter (hE hC)).inter (hE (measurableSet_holds l))
    have hlt : Λ A < ∞ :=
      (measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt hfin
    have : IsFiniteMeasure (Λ.restrict A) := ⟨by simpa using hlt⟩
    refine (split_int ((measurable_distOn_apply (pl p)).comp hN) (hem _)
      (measurable_green hE _) ?_).2 ?_
    · filter_upwards [ae_restrict_of_ae hadm, ae_restrict_mem hAm] with y h1 h2
      exact green_nonneg_pl h1 h2.2 p
    · have h1 := h A ⟨B' ×ˢ (C ∩ holds l), hBm.prod (hC.inter (measurableSet_holds l)), by
        ext y; simp only [A, mem_preimage, mem_prod, mem_inter_iff, and_assoc]⟩ hlt (pl p)
        fun y hy => (pl_supp p).trans hy.2
      simp only [integral_const_mul] at h1
      exact h1
  filter_upwards [key, ae_marked M hM hadm] with V hV hVa
  rintro _ ⟨C, hC, rfl⟩ φ hφ
  let φ₀ : PlaneTest := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have hr : ∀ y, restrictField (sideWindow V t) (N y) φ = N y φ₀ := fun y =>
    restrict_eq _ (N y) φ φ₀ fun _ => rfl
  let H : Marked → ℂ := fun y =>
    cis (N y φ₀) - chr (e V * ∫ z, φ z) (greenCov (points (E y)) φ φ)
  have hH : Measurable H :=
    (continuous_cis.measurable.comp ((measurable_distOn_apply φ₀).comp hN)).sub
      (measurable_chr measurable_const (measurable_green hE _))
  have hpos : ∀ᵐ y ∂(M V).restrict (E ⁻¹' C), 0 ≤ greenCov (points (E y)) φ φ := by
    filter_upwards [ae_restrict_of_ae hVa, ae_restrict_mem (hE hC)] with y h1 h2
    exact green_nonneg h1.2 ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ y h2⟩
  suffices hz : ∫ y in E ⁻¹' C, H y ∂M V = 0 by
    have h1 := (split_int ((measurable_distOn_apply φ₀).comp hN) measurable_const
      (measurable_green hE _) hpos).1 hz
    simp only [hr, integral_const_mul]
    exact h1
  let s : ℕ → Set Window := fun k => match (Encodable.decode k : Option (List Disc)) with
    | some l => if tsupport φ ⊆ (block l : Set ℂ) then holds l else ∅
    | none => ∅
  have hsc : ∀ k, s k = ∅ ∨ ∃ l, tsupport φ ⊆ (block l : Set ℂ) ∧ s k = holds l := fun k => by
    simp only [s]
    split
    · next l _ =>
      by_cases hl : tsupport φ ⊆ (block l : Set ℂ)
      · exact Or.inr ⟨l, hl, ite_eq_left hl⟩
      · exact Or.inl (ite_eq_right hl)
    · exact Or.inl rfl
  have hsm : ∀ k, MeasurableSet (s k) := fun k => by
    rcases hsc k with h | ⟨l, _, h⟩
    · rw [h]; exact MeasurableSet.empty
    · rw [h]; exact measurableSet_holds l
  refine union_zero (Integrable.of_bound hH.aestronglyMeasurable 2
    (ae_of_all _ fun y => norm_diff _ _ _)) hE hsm hC (fun y hy => ?_) fun k => ?_
  · obtain ⟨l, hl, hlE⟩ := exists_block (E y).isOpen φ.hasCompactSupport.isCompact (hφ y hy)
    refine mem_iUnion.2 ⟨Encodable.encode l, ?_⟩
    simp only [s, Encodable.encodek, ite_eq_left hl]
    exact hlE
  · have hCm : MeasurableSet (C ∩ disjointed s k) := hC.inter (MeasurableSet.disjointed hsm k)
    rcases hsc k with h0 | ⟨l, hl, h0⟩
    · have h1 : C ∩ disjointed s k = ∅ :=
        subset_empty_iff.1 (inter_subset_right.trans ((disjointed_subset s k).trans h0.subset))
      rw [h1, preimage_empty, setIntegral_empty]
    · have hsub : C ∩ disjointed s k ⊆ holds l :=
        inter_subset_right.trans ((disjointed_subset s k).trans h0.subset)
      let p₀ : BT l := mkT (sideWindow V t) φ hl
      obtain ⟨u, hu, ht⟩ := allT_dense p₀
      have h1 : ∫ y in E ⁻¹' (C ∩ disjointed s k), F l p₀ y ∂M V = 0 := by
        refine limit_zero (k := fun n => F l (u n)) (c := 2)
          (fun n => (hF _ _).aestronglyMeasurable) (fun n => ae_of_all _ (hFb l (u n)))
          ?_ fun n => hV l (u n) (hu n) trivial _ hCm
        filter_upwards [hVa] with y hy
        by_cases hyl : y ∈ E ⁻¹' holds l
        · simp only [F, indicator_of_mem hyl]
          exact tendsto_diff
            (((map_continuous (N y)).tendsto _).comp ((continuous_pl.tendsto p₀).comp ht))
            (mass_tendsto (e y.2) ht) (((continuous_green hy.2 hyl).tendsto p₀).comp ht)
            fun n => green_nonneg_pl hy.2 hyl (u n)
        · simp only [F, indicator_of_notMem hyl]
          exact tendsto_const_nhds
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hVa, ae_restrict_mem (hE hCm)] with y h2 h3
      have hyl : y ∈ E ⁻¹' holds l := hsub h3
      simp only [F, indicator_of_mem hyl, F0, h2.1]
      rfl

end CriticalFK.P1307
