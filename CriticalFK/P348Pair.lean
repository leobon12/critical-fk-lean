import CriticalFK.P348Class
import CriticalFK.P348Seeds

/-! P348: composition rules of charts, and the shift of a pair of fields (the second modulo the period) by harmonic functions. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open MoT.S03S2 LQGMetric S10 S15

theorem conf_comp {U V W : Window} {f g : ℂ → ℂ} (hf : MoT.Conf f V U) (hg : MoT.Conf g W V) : MoT.Conf (f ∘ g) W U :=
  ⟨hf.diff.comp hg.diff hg.maps, hf.inj.comp hg.inj hg.maps, hf.maps.comp hg.maps⟩

theorem comp_comp {U V W : Window} {f g : ℂ → ℂ} (hf : MoT.Conf f V U) (hg : MoT.Conf g W V) (h : Fld U) :
    MoT.S03F1.comp W g (MoT.S03F1.comp V f h) = MoT.S03F1.comp W (f ∘ g) h := by
  unfold MoT.S03F1.comp
  rw [Lib.N4_6FieldCompose.pullAdd_comp hf.diff hf.inj hf.maps continuousOn_const hg.diff hg.inj hg.maps continuousOn_const]
  simp only [add_zero]

theorem rest_comp {U V W : Window} {f : ℂ → ℂ} (hf : MoT.Conf f V U) (hWV : W ≤ V) (h : Fld U) :
    restrictField W (MoT.S03F1.comp V f h) = MoT.S03F1.comp W f h :=
  Lib.N21_2.restrictField_pullAdd hWV hf.diff hf.inj hf.maps continuousOn_const h

theorem reg_add' {W : Window} {f g : ℂ → ℝ} (hf : ContinuousOn f (points W)) (hg : ContinuousOn g (points W)) :
    regular W f + regular W g = regular W fun z => f z + g z := by
  refine fext fun φ => ?_
  rw [add_app, reg_apply (loc_cont hf), reg_apply (loc_cont hg), reg_apply (g := fun z => f z + g z) (loc_cont (hf.add hg)),
    ← integral_add (int_test (loc_cont hf) φ) (int_test (loc_cont hg) φ)]
  simp only [add_mul]

theorem reduce_per {V : Window} (k : Fld V) (n : ℤ) :
    reduceField commonPeriod (shift k (n * commonPeriod)) = reduceField commonPeriod k := (Quot.sound ⟨n, rfl⟩).symm

/-- **The shift of a pair.** -/
theorem pair_shift {r : ℝ} (hr : 0 < r) {V : Window} (hV : IsCompact (closure (points V)))
    (hVr : closure (points V) ⊆ points (Dk r)) : ∃ κ : ℝ, 0 < κ ∧ κ < r ∧ ∀ C : ℝ, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g g' : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd g (points (Dk r)) → InnerProductSpace.HarmonicOnNhd g' (points (Dk r)) →
      (∀ z : ℂ, ‖z‖ ≤ κ → |g z| ≤ C) → (∀ z : ℂ, ‖z‖ ≤ κ → |g' z - g' 0| ≤ C) → ∀ A : Set (LocalPair V), MeasurableSet A →
      ((S01.diskLaw 0 r).prod (S01.diskLaw 0 r) {p | (restrictField V p.1 + regular V g,
        reduceField commonPeriod (restrictField V p.2 + regular V g')) ∈ A}) ^ 2 ≤
        B * (S01.diskLaw 0 r).prod (S01.diskLaw 0 r) {p | readPair V p ∈ A} := by
  obtain ⟨κ, hκ0, hκr, H0⟩ := shift_bound hr hV hVr
  refine ⟨κ, hκ0, hκr, fun C => ?_⟩
  obtain ⟨B, hB, H⟩ := H0 (C + commonPeriod)
  refine ⟨B * B, ENNReal.mul_ne_top hB hB, fun g g' hg hg' hgC hgC' A hA => ?_⟩
  have hP := P53.disk_probability 0 hr
  have h0 := commonPeriod_pos
  have hVs : V ≤ Dk r := subset_closure.trans hVr
  have mR : Measurable (restrictField (U := Dk r) V) := Lib.N2_3R.measurable_restrictField hVs
  have mr : Measurable (reduceField (U := V) commonPeriod) := Lib.N21_2Fin.measurable_reduce _
  -- the second shift is made bounded by whole periods
  set n : ℤ := ⌊g' 0 / commonPeriod⌋
  set g₁ : ℂ → ℝ := fun z => g' z + -(n * commonPeriod) with hg₁
  have hg₁h : InnerProductSpace.HarmonicOnNhd g₁ (points (Dk r)) := fun z hz =>
    (hg' z hz).add (InnerProductSpace.harmonicAt_const _)
  have hg₁C : ∀ z : ℂ, ‖z‖ ≤ κ → |g₁ z| ≤ C + commonPeriod := fun z hz => by
    have h1 := hgC' z hz
    have h2 := Int.floor_le (g' 0 / commonPeriod)
    have h3 := Int.lt_floor_add_one (g' 0 / commonPeriod)
    rw [le_div_iff₀ h0] at h2
    rw [div_lt_iff₀ h0] at h3
    rw [abs_le] at h1 ⊢
    simp only [hg₁]
    constructor <;> nlinarith
  have e1 : ∀ k : Fld V, reduceField commonPeriod (k + regular V g') = reduceField commonPeriod (k + regular V g₁) := fun k => by
    rw [← reduce_per (k + regular V g₁) n]
    congr 1
    have c1 : ContinuousOn g₁ (points V) := (harm_cont hg₁h).mono hVs
    unfold shift
    rw [add_assoc, reg_add' c1 continuousOn_const]
    congr 2
    funext z; simp only [hg₁]; ring
  simp only [e1]
  -- the first field, for a fixed second one
  let N : (Fld V × Fld V → Prop) → Fld V → ℝ≥0∞ := fun p k => S01.diskLaw 0 r {a | p (restrictField V a, k)}
  let f : Fld V → ℝ≥0∞ := fun k => S01.diskLaw 0 r {a | (restrictField V a + regular V g, reduceField commonPeriod k) ∈ A}
  let f₀ : Fld V → ℝ≥0∞ := fun k => S01.diskLaw 0 r {a | (restrictField V a, reduceField commonPeriod k) ∈ A}
  have mA : MeasurableSet {q : Fld V × Fld (Dk r) | (restrictField V q.2 + regular V g, reduceField commonPeriod q.1) ∈ A} :=
    (((Lib.N25_2.measurable_add_fld (regular V g)).comp (mR.comp measurable_snd)).prodMk (mr.comp measurable_fst)) hA
  have mA₀ : MeasurableSet {q : Fld V × Fld (Dk r) | (restrictField V q.2, reduceField commonPeriod q.1) ∈ A} :=
    ((mR.comp measurable_snd).prodMk (mr.comp measurable_fst)) hA
  have mf : Measurable f := measurable_measure_prodMk_left mA
  have hff : ∀ k, f k ^ 2 ≤ B * f₀ k := fun k => by
    have mk : Measurable fun a : Fld V => (a, reduceField commonPeriod k) := measurable_id.prodMk measurable_const
    have mAk : MeasurableSet {a : Fld V | (a, reduceField commonPeriod k) ∈ A} := mk hA
    have h := H g hg (fun z hz => (hgC z hz).trans (by linarith)) ({a : Fld V | (a, reduceField commonPeriod k) ∈ A}.indicator 1)
      (measurable_one.indicator mAk)
    have m1 : MeasurableSet {a : Fld (Dk r) | (restrictField V a + regular V g, reduceField commonPeriod k) ∈ A} :=
      ((Lib.N25_2.measurable_add_fld (regular V g)).comp mR) mAk
    have m2 : MeasurableSet {a : Fld (Dk r) | (restrictField V a, reduceField commonPeriod k) ∈ A} := mR mAk
    have e2 : ∫⁻ a, {a : Fld V | (a, reduceField commonPeriod k) ∈ A}.indicator (1 : Fld V → ℝ≥0∞) (restrictField V a + regular V g)
        ∂S01.diskLaw 0 r = f k := by
      rw [show f k = _ from (lintegral_indicator_one m1).symm]; rfl
    have e3 : ∫⁻ a, {a : Fld V | (a, reduceField commonPeriod k) ∈ A}.indicator (1 : Fld V → ℝ≥0∞) (restrictField V a) ^ 2
        ∂S01.diskLaw 0 r = f₀ k := by
      rw [show f₀ k = _ from (lintegral_indicator_one m2).symm]
      refine lintegral_congr fun a => ?_
      by_cases ha : (restrictField V a, reduceField commonPeriod k) ∈ A
      · rw [indicator_of_mem (show restrictField V a ∈ {a : Fld V | (a, reduceField commonPeriod k) ∈ A} from ha),
          indicator_of_mem (show a ∈ {a : Fld (Dk r) | (restrictField V a, reduceField commonPeriod k) ∈ A} from ha)]; simp
      · rw [indicator_of_notMem (show restrictField V a ∉ {a : Fld V | (a, reduceField commonPeriod k) ∈ A} from ha),
          indicator_of_notMem (show a ∉ {a : Fld (Dk r) | (restrictField V a, reduceField commonPeriod k) ∈ A} from ha)]; simp
    rwa [e2, e3] at h
  have m3 : MeasurableSet {p : Fld (Dk r) × Fld (Dk r) | (restrictField V p.1 + regular V g,
      reduceField commonPeriod (restrictField V p.2 + regular V g₁)) ∈ A} :=
    (((Lib.N25_2.measurable_add_fld (regular V g)).comp (mR.comp measurable_fst)).prodMk
      (mr.comp ((Lib.N25_2.measurable_add_fld (regular V g₁)).comp (mR.comp measurable_snd)))) hA
  have m4 : MeasurableSet {p : Fld (Dk r) × Fld (Dk r) | readPair V p ∈ A} :=
    ((mR.comp measurable_fst).prodMk (mr.comp (mR.comp measurable_snd))) hA
  rw [Measure.prod_apply_symm m3, Measure.prod_apply_symm m4]
  change (∫⁻ b, f (restrictField V b + regular V g₁) ∂S01.diskLaw 0 r) ^ 2 ≤ B * B * ∫⁻ b, f₀ (restrictField V b) ∂S01.diskLaw 0 r
  refine (H g₁ hg₁h hg₁C f mf).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ B
  have mf₀ : Measurable fun b => f₀ (restrictField V b) := (measurable_measure_prodMk_left mA₀).comp mR
  rw [← lintegral_const_mul _ mf₀]
  exact lintegral_mono fun b => hff _

/-- The local pair read at the place v from two fields. -/
def pairAt (U : Window) (v : ℂ) {D : Window} (p : Fld D × Fld D) : LocalPair U :=
  (MoT.S03F1.comp U (aff v 1) p.1, reduceField commonPeriod (MoT.S03F1.comp U (aff v 1) p.2))

theorem measurable_pairAt {U D : Window} {v : ℂ} (h : MoT.Conf (aff v 1) U D) : Measurable (pairAt U v (D := D)) :=
  ((MoT.S03F1.measurable_comp h).comp measurable_fst).prodMk
    ((Lib.N21_2Fin.measurable_reduce _).comp ((MoT.S03F1.measurable_comp h).comp measurable_snd))

/-- Absolute continuity with ε and δ. -/
theorem ac_eps {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [SigmaFinite ν] (h : μ ≪ ν) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ s, MeasurableSet s → ν s < δ → μ s < ε := by
  have h1 : ∫⁻ x, μ.rnDeriv ν x ∂ν ≠ ⊤ := (Measure.lintegral_rnDeriv_lt_top μ ν).ne
  obtain ⟨δ, hδ, H⟩ := exists_pos_setLIntegral_lt_of_measure_lt h1 hε
  refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
  have := H s hsδ
  rwa [Measure.setLIntegral_rnDeriv h] at this

end CriticalFK.P348
