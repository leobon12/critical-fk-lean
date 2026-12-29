import CriticalFK.P1699Record
import CriticalFK.P494View
import CriticalFK.P494LimitHalf
import CriticalFK.P494Seen
import CriticalFK.P651Limit
import CriticalFK.P1699Fits
import CriticalFK.P660Law

/-! P1699: the two rooted disks of the cut records have, up to null sets, the law of two independent unit disks; so the records can be
reweighted to exactly this law, which is also the law of the two root disks of a pair of fans. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1699
open ST3 S08 S48 P495

abbrev twoDisks : Measure (LoopDisk × LoopDisk) := unitLaw.prod unitLaw

/-- The two rooted disks of a record. -/
def diskPair (x : CutRecord × ℝ) : LoopDisk × LoopDisk := (ringDisk x.1 x.2 false, ringDisk x.1 x.2 true)

theorem diskPair_view (x : CutRecord × ℝ) : diskPair x = (P494.view (recordPair x.1, x.2)).2 := by
  simp [diskPair, ringDisk, P494.view, recordPair]

theorem diskPair_measurable : Measurable diskPair := by
  have h : Measurable fun x : CutRecord × ℝ => (P494.view (recordPair x.1, x.2)).2 :=
    (P494.measurable_view.comp ((measurable_recordPair.comp measurable_fst).prodMk measurable_snd)).snd
  rwa [show diskPair = _ from funext diskPair_view]

theorem positive_area : ∀ᵐ y ∂twoDisks, 0 < y.1.totalArea + y.2.totalArea := by
  have h : ∀ᵐ y ∂unitLaw, 0 < y.totalArea := P494.unit_pos
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h] with y h1 h2
  exact add_pos h1 h2

/-- The windows of the common length. -/
def win (n : ℕ) : Set ℝ := Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)

theorem win_cover {t : ℝ} (ht : 0 < t) : ∃ n, t ∈ win n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨n, ?_, ((le_max_left _ _).trans hn.le).trans (by linarith)⟩
  have h1 : 1 / t < (n : ℝ) + 1 := ((le_max_right _ _).trans_lt hn).trans (by linarith)
  rw [div_lt_iff₀ ht] at h1
  rw [div_le_iff₀ h0]; linarith [mul_comm t ((n : ℝ) + 1)]

theorem window_null {J : Measure CutRecord} [SFinite J] (j₂ : J.map recordPair = pairsLaw) {A : Set (LoopDisk × LoopDisk)}
    (hA : MeasurableSet A) (n : ℕ) : ((J.prod P494.unif) (diskPair ⁻¹' A ∩ {x | x.1.2.1.1.1 ∈ win n}) = 0) ↔
      ∀ᵐ y ∂twoDisks, y ∈ A → P494.weight (win n) (y.1.totalArea + y.2.totalArea) = 0 := by
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hW : MeasurableSet {r : CutRecord | r.2.1.1.1 ∈ win n} := (by fun_prop : Measurable fun r : CutRecord => r.2.1.1.1) measurableSet_Icc
  have m1 : Measurable fun x : CutRecord × ℝ => (recordPair x.1, x.2) := (measurable_recordPair.comp measurable_fst).prodMk measurable_snd
  have e1 : (J.prod P494.unif) (diskPair ⁻¹' A ∩ {x | x.1.2.1.1.1 ∈ win n}) = P494.limitLaw (win n) (Prod.snd ⁻¹' A) := by
    have sw : SFinite (recordWindow J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by unfold recordWindow; infer_instance
    have a1 : ((recordWindow J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).prod P494.unif).map (fun x : CutRecord × ℝ => (recordPair x.1, x.2)) =
        (S48.pairWindow (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).prod P494.unif := by
      rw [← recordWindow_pair j₂]
      have := (Measure.map_prod_map (recordWindow J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) P494.unif measurable_recordPair measurable_id).symm
      rw [Measure.map_id] at this
      exact this
    have a2 := P494.view_law (b := (n : ℝ) + 1) hn
    rw [← a1, Measure.map_map P494.measurable_view m1] at a2
    change _ = P494.limitLaw (Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) (Prod.snd ⁻¹' A)
    rw [← a2, Measure.map_apply (P494.measurable_view.comp m1) (measurable_snd hA)]
    have a3 : (recordWindow J (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).prod P494.unif = (J.prod P494.unif).restrict ({r | r.2.1.1.1 ∈ win n} ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]; rfl
    rw [a3, Measure.restrict_apply ((P494.measurable_view.comp m1) (measurable_snd hA))]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, diskPair_view, mem_ofPred_eq, mem_prod, mem_univ, and_true, Function.comp]
  have mw : Measurable fun y : LoopDisk × LoopDisk => P494.weight (win n) (y.1.totalArea + y.2.totalArea) :=
    P494.measurable_weightOf measurableSet_Icc
  rw [e1, P494.limitLaw, Measure.map_apply P494.measurable_place (measurable_snd hA)]
  change (twoDisks.withDensity _) A = 0 ↔ _
  rw [withDensity_apply _ hA, lintegral_eq_zero_iff mw, EventuallyEq, ae_restrict_iff' hA]
  rfl

/-- **Same null sets.** -/
theorem disks_null {J : Measure CutRecord} [SFinite J] (j₂ : J.map recordPair = pairsLaw) (hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1)
    {A : Set (LoopDisk × LoopDisk)} (hA : MeasurableSet A) : (J.prod P494.unif) (diskPair ⁻¹' A) = 0 ↔ twoDisks A = 0 := by
  have hv' : ∀ᵐ x ∂J.prod P494.unif, 0 < x.1.2.1.1.1 := Measure.quasiMeasurePreserving_fst.ae hv
  have h1 : (J.prod P494.unif) (diskPair ⁻¹' A) = 0 ↔ ∀ n, (J.prod P494.unif) (diskPair ⁻¹' A ∩ {x | x.1.2.1.1.1 ∈ win n}) = 0 := by
    refine ⟨fun h n => measure_mono_null inter_subset_left h, fun h => ?_⟩
    have h2 := measure_iUnion_null h
    rw [measure_eq_zero_iff_ae_notMem] at h2 ⊢
    filter_upwards [h2, hv'] with x hx hp hm
    obtain ⟨n, hn⟩ := win_cover hp
    exact hx (mem_iUnion.2 ⟨n, hm, hn⟩)
  rw [h1]
  simp_rw [window_null j₂ hA]
  rw [← ae_all_iff, measure_eq_zero_iff_ae_notMem]
  refine ⟨fun h => ?_, fun h => h.mono fun y hy n hm => (hy hm).elim⟩
  filter_upwards [h, positive_area] with y hy hS hm
  obtain ⟨n, hn⟩ := win_cover (t := 1 / Real.sqrt (y.1.totalArea + y.2.totalArea)) (by positivity)
  have h3 := hy n hm
  rw [P494.weight, indicator_of_mem hn, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at h3
  have := P494.cp_pos
  exact absurd h3 (not_le.2 (by positivity))

/-- **The reweighted records**: equivalent to the free ones, and the two rooted disks are two independent unit disks. -/
theorem reweighted {J : Measure CutRecord} [SFinite J] (j₂ : J.map recordPair = pairsLaw) (hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1) :
    ∃ ρ : Measure (CutRecord × ℝ), IsProbabilityMeasure ρ ∧ ρ.map diskPair = twoDisks ∧ ρ ≪ J.prod P494.unif ∧ J.prod P494.unif ≪ ρ := by
  let μ := J.prod P494.unif
  have m := diskPair_measurable
  let μ₀ := μ.toFinite
  have q1 : μ₀ ≪ μ := toFinite_absolutelyContinuous μ
  have q2 : μ ≪ μ₀ := absolutelyContinuous_toFinite μ
  have a1 : twoDisks ≪ μ₀.map diskPair := Measure.AbsolutelyContinuous.mk fun A hA h => by
    rw [Measure.map_apply m hA] at h
    exact (disks_null j₂ hv hA).1 (q2 h)
  have a2 : μ₀.map diskPair ≪ twoDisks := Measure.AbsolutelyContinuous.mk fun A hA h => by
    rw [Measure.map_apply m hA]
    exact q1 ((disks_null j₂ hv hA).2 h)
  let g := twoDisks.rnDeriv (μ₀.map diskPair)
  have mg : Measurable g := Measure.measurable_rnDeriv _ _
  have e : (μ₀.withDensity (g ∘ diskPair)).map diskPair = twoDisks := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ a1]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf m, lintegral_withDensity_eq_lintegral_mul _ mg hf, lintegral_map (mg.mul hf) m]
    exact lintegral_withDensity_eq_lintegral_mul _ (mg.comp m) (hf.comp m)
  refine ⟨μ₀.withDensity (g ∘ diskPair), ?_, e, (withDensity_absolutelyContinuous _ _).trans q1, q2.trans ?_⟩
  · refine (Measure.isProbabilityMeasure_map_iff m.aemeasurable).1 ?_
    rw [e]; infer_instance
  · refine withDensity_absolutelyContinuous' (mg.comp m).aemeasurable ?_
    exact ae_of_ae_map m.aemeasurable ((Measure.rnDeriv_pos' a2).mono fun y hy => hy.ne')

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- The rooted root disk of a fan is a unit disk. -/
theorem rooted_law (h : IsFan Φ) (h0 : Φ.start = none) :
    Measurable (fun z => Φ.rooted z []) ∧ Φ.law.map (fun z => Φ.rooted z []) = unitLaw := by
  have hd : Measurable fun z => T.disk (Φ.node z []) := h.1.2.1.comp (h.2.2.2.2.1 [])
  have hm : Measurable Φ.marks := h.2.2.2.2.2.1
  have e0 : (fun z => Φ.rooted z []) = (fun p : LoopDisk × (List ℕ → ℕ → ℝ) => turn (-(p.2 [] 0)) p.1) ∘ fun z => (T.disk (Φ.node z []), Φ.marks z) := by
    funext z; rw [P660.rooted_eq h0]; rfl
  have m3 : Measurable fun p : LoopDisk × (List ℕ → ℕ → ℝ) => (-(p.2 [] 0), p.1) := by fun_prop
  have m2 : Measurable fun p : LoopDisk × (List ℕ → ℕ → ℝ) => turn (-(p.2 [] 0)) p.1 :=
    Measurable.comp (g := fun p : ℝ × LoopDisk => turn p.1 p.2) (f := fun p : LoopDisk × (List ℕ → ℕ → ℝ) => (-(p.2 [] 0), p.1))
      P660.measurable_turn2 m3
  refine ⟨e0 ▸ m2.comp (hd.prodMk hm), ?_⟩
  rw [e0, ← Measure.map_map m2 (hd.prodMk hm), h.2.2.2.2.2.2.1]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf m2]
  refine (lintegral_prod_symm (μ := unitLaw) (f ∘ fun p : LoopDisk × (List ℕ → ℕ → ℝ) => turn (-(p.2 [] 0)) p.1)
    (hf.comp m2).aemeasurable).trans ?_
  have key : ∀ m : List ℕ → ℕ → ℝ, ∫⁻ y, f (turn (-(m [] 0)) y) ∂unitLaw = ∫⁻ y, f y ∂unitLaw := fun m => by
    conv_rhs => rw [← P651.turn_law (-(m [] 0)), lintegral_map hf (P651.measurable_turn _)]
  simp only [Function.comp, key, lintegral_const, measure_univ, mul_one]

end CriticalFK.P1699
#print axioms CriticalFK.P1699.reweighted
#print axioms CriticalFK.P1699.rooted_law
