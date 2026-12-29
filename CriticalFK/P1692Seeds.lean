import CriticalFK.P560Reach
import CriticalFK.P945
import CriticalFK.P946
import CriticalFK.P659
import IGBlueprint.Lib.N6_4Product

/-! P1692: the source seed of a new disk at a fixed address is uniform: the address and the key of the disk do not
read the seed of the key (`P946.finite_rel`). So `P560.SeedGap` fails with probability at most δ, in both finite laws. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1692
open I01 P505

/-- A new disk with key K stands at the address a. -/
def birthTest {n : ℕ+} {M : ST1.Decorated n} (K : List ℕ) (o : Option (FanCaller M)) : Prop :=
  ∃ d, o = some d ∧ d.fresh = true ∧ d.disk.key = K

def Birth (a : S12.Address) (K : List ℕ) (x : PalmSample) : Prop := birthTest K (finiteCaller x a)

theorem not_gap (x : PalmSample) (a : S12.Address) (δ : ℝ) :
    ¬ P560.SeedGap x a δ ↔ ∃ K, Birth a K x ∧ sourceSeed x.2.1.2 K < δ := by
  unfold P560.SeedGap Birth birthTest
  push Not
  constructor
  · rintro ⟨d, h1, h2, h3⟩; exact ⟨_, ⟨d, h1, h2, rfl⟩, h3⟩
  · rintro ⟨K, ⟨d, h1, h2, rfl⟩, h3⟩; exact ⟨d, h1, h2, h3⟩

theorem birth_measurable (a : S12.Address) (K : List ℕ) : MeasurableSet {x : PalmSample | Birth a K x} := by
  rw [measurableSet_setOfPred]
  apply P191.measurable_sigma_out
  intro j
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size j) × Seeds → Prop := fun p => Birth a K ⟨j,(⟨p.1,ST1.cornerMarks _⟩,p.2),t⟩
  have hm : Measurable f := measurable_from_prod_countable_right fun M =>
    (measurable_of_countable (birthTest K)).comp (finiteCaller_measurable ⟨M,ST1.cornerMarks _⟩ t a)
  convert hm.comp (((sample_class_measurable _).comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  obtain ⟨⟨M,m⟩,u⟩ := x
  exact congrArg (birthTest K) (finiteCaller_marks m (ST1.cornerMarks _) u t a)

theorem seed_measurable (K : List ℕ) : Measurable fun x : PalmSample => sourceSeed x.2.1.2 K := by
  apply P191.measurable_sigma_out
  intro j
  exact (measurable_pi_apply _).comp measurable_fst.snd

theorem bad_measurable (a : S12.Address) (δ : ℝ) : MeasurableSet {x : PalmSample | ¬ P560.SeedGap x a δ} := by
  have e : {x : PalmSample | ¬ P560.SeedGap x a δ} = ⋃ K, {x | Birth a K x} ∩ {x | sourceSeed x.2.1.2 K < δ} := by
    ext x; simp only [mem_ofPred_eq, not_gap, mem_iUnion, mem_inter_iff]
  rw [e]
  exact .iUnion fun K => (birth_measurable a K).inter (measurableSet_lt (seed_measurable K) measurable_const)

instance seeds_prob : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance

/-- The seed of a key is independent of an event which does not read it. -/
theorem fresh_seed (q : SeedKey) {B : Set Seeds} (mB : MeasurableSet B) (hB : ∀ u s, Function.update u q s ∈ B ↔ u ∈ B) (δ : ℝ) :
    seedsLaw (B ∩ {u | u q < δ}) ≤ ENNReal.ofReal δ * seedsLaw B := by
  have h : seedsLaw = (seedLaw.prod seedsLaw).map (fun p : ℝ × Seeds => Function.update p.2 q p.1) := by
    unfold seedsLaw
    convert IGBlueprint.Lib.N6_4.infinitePi_eq_map_update (fun _ : SeedKey => seedLaw) (fun _ => seedLaw) q (fun _ _ => rfl) using 4
  have mE : MeasurableSet {u : Seeds | u q < δ} := measurableSet_lt (measurable_pi_apply q) measurable_const
  have mF : Measurable fun p : ℝ × Seeds => Function.update p.2 q p.1 := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = q
    · subst hi; simpa using measurable_fst
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_snd
  have h1 : seedsLaw (B ∩ {u | u q < δ}) = (seedLaw.prod seedsLaw) (Iio δ ×ˢ B) := by
    conv_lhs => rw [h, Measure.map_apply mF (mB.inter mE)]
    congr 1
    ext ⟨s, u⟩
    simp only [mem_preimage, mem_inter_iff, hB, mem_ofPred_eq, Function.update_self, mem_prod, mem_Iio]
    exact and_comm
  rw [h1, Measure.prod_prod]
  gcongr
  rw [seedLaw, Measure.restrict_apply measurableSet_Iio]
  calc volume (Iio δ ∩ Ico 0 1) ≤ volume (Ico 0 δ) := measure_mono fun x hx => ⟨hx.2.1, hx.1⟩
    _ = ENNReal.ofReal δ := by rw [Real.volume_Ico, sub_zero]

variable {k : ℕ}

theorem birth_update (y : ST1.Sample (ST4.size k)) (t : ST1.Flag (ST4.size k)) (a : S12.Address) (K : List ℕ) (u : Seeds) (s : ℝ) :
    Birth a K ⟨k,(y,Function.update u (1,K,0) s),t⟩ ↔ Birth a K ⟨k,(y,u),t⟩ := by
  have hA : P946.Agree K (Function.update u (1,K,0) s) u := by
    refine ⟨fun q => by rw [Function.update_of_ne]; simp, fun l hl j => ⟨?_, ?_⟩⟩ <;>
      rw [Function.update_of_ne] <;> simp [hl]
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    obtain ⟨e, h4, h5, h6⟩ := P946.finite_rel hA t a h1 h2 h3
    exact ⟨e, h4, h5, h6 ▸ h3⟩
  · rintro ⟨d, h1, h2, h3⟩
    obtain ⟨e, h4, h5, h6⟩ := P946.finite_rel hA.symm t a h1 h2 h3
    exact ⟨e, h4, h5, h6 ▸ h3⟩

theorem tape_measurable (y : ST1.Sample (ST4.size k)) (t : ST1.Flag (ST4.size k)) :
    Measurable fun u : Seeds => (⟨k,(y,u),t⟩ : PalmSample) :=
  (P191.measurable_sigma_in k).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

/-- One map: the seed of the disk at a is small with probability at most δ. -/
theorem bad_tape (y : ST1.Sample (ST4.size k)) (t : ST1.Flag (ST4.size k)) (a : S12.Address) (δ : ℝ) :
    seedsLaw {u | ¬ P560.SeedGap ⟨k,(y,u),t⟩ a δ} ≤ ENNReal.ofReal δ := by
  have mB : ∀ K, MeasurableSet {u : Seeds | Birth a K ⟨k,(y,u),t⟩} := fun K => tape_measurable y t (birth_measurable a K)
  have hd : Pairwise (Function.onFun Disjoint fun K => {u : Seeds | Birth a K ⟨k,(y,u),t⟩}) := by
    intro K K' hne
    refine disjoint_left.2 ?_
    rintro u ⟨d, h1, -, h2⟩ ⟨d', h1', -, h2'⟩
    cases h1.symm.trans h1'
    exact hne (h2.symm.trans h2')
  calc seedsLaw {u | ¬ P560.SeedGap ⟨k,(y,u),t⟩ a δ}
      ≤ seedsLaw (⋃ K, {u : Seeds | Birth a K ⟨k,(y,u),t⟩} ∩ {u | u (1,K,0) < δ}) := by
        refine measure_mono fun u hu => ?_
        obtain ⟨K, h1, h2⟩ := (not_gap _ _ _).1 hu
        exact mem_iUnion.2 ⟨K, h1, h2⟩
    _ ≤ ∑' K, seedsLaw ({u : Seeds | Birth a K ⟨k,(y,u),t⟩} ∩ {u | u (1,K,0) < δ}) := measure_iUnion_le _
    _ ≤ ∑' K, ENNReal.ofReal δ * seedsLaw {u : Seeds | Birth a K ⟨k,(y,u),t⟩} :=
        ENNReal.tsum_le_tsum fun K => fresh_seed _ (mB K) (fun u s => birth_update y t a K u s) δ
    _ = ENNReal.ofReal δ * seedsLaw (⋃ K, {u : Seeds | Birth a K ⟨k,(y,u),t⟩}) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hd mB]
    _ ≤ ENNReal.ofReal δ := mul_le_of_le_one_right' prob_le_one

/-- The part of the source with k+1 edges. -/
def part (k : ℕ) : Measure PalmSample := ((finiteLaw k).prod Measure.count).map (Sigma.mk k)

theorem bad_part (P : ℝ) (k : ℕ) (a : S12.Address) (δ : ℝ) :
    ∫⁻ x in {x | ¬ P560.SeedGap x a δ}, palmWeight P x ∂part k ≤ ENNReal.ofReal δ * ∫⁻ x, palmWeight P x ∂part k := by
  have mW := P659.palmWeight_measurable P
  have mS := P191.measurable_sigma_in (E := fun k => FiniteSample k × ST1.Flag (ST4.size k)) k
  have mf := mW.indicator (bad_measurable a δ)
  set g := {x | ¬ P560.SeedGap x a δ}.indicator (palmWeight P) with hg
  have m1 : ∀ t, Measurable fun z : FiniteSample k => (⟨k, z, t⟩ : PalmSample) := fun t => mS.comp (measurable_id.prodMk measurable_const)
  have expand : ∀ f : PalmSample → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂part k =
      ∫⁻ t, ∫⁻ y, ∫⁻ u, f ⟨k,(y,u),t⟩ ∂seedsLaw ∂ST1.sampleMeasure (ST4.size k) ∂Measure.count := fun f hf => by
    rw [part, lintegral_map hf mS]
    have : SFinite (finiteLaw k) := by unfold finiteLaw; infer_instance
    refine (lintegral_prod_symm (fun z : FiniteSample k × ST1.Flag (ST4.size k) => f ⟨k, z⟩) (hf.comp mS).aemeasurable).trans ?_
    refine lintegral_congr fun t => ?_
    exact lintegral_prod (fun z : FiniteSample k => f ⟨k, z, t⟩) (hf.comp (m1 t)).aemeasurable
  rw [← lintegral_indicator (bad_measurable a δ), ← hg, expand g mf, expand _ mW, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hw : ∀ u : Seeds, palmWeight P ⟨k,(y,u),t⟩ = palmWeight P ⟨k,(y,0),t⟩ := fun u => rfl
  have e : ∀ u : Seeds, g (⟨k,(y,u),t⟩ : PalmSample) =
      {u : Seeds | ¬ P560.SeedGap ⟨k,(y,u),t⟩ a δ}.indicator (fun _ => palmWeight P ⟨k,(y,0),t⟩) u := fun u => by
    simp only [hg, indicator, mem_ofPred_eq, hw u]
  simp only [e, hw]
  have mU : MeasurableSet {u : Seeds | ¬ P560.SeedGap ⟨k,(y,u),t⟩ a δ} := tape_measurable y t (bad_measurable a δ)
  rw [lintegral_indicator_const mU, lintegral_const, measure_univ, mul_one, mul_comm]
  gcongr
  exact bad_tape y t a δ

theorem bad_law {μ : Measure PalmSample} {P δ : ℝ} {a : S12.Address}
    (h : ∫⁻ x in {x | ¬ P560.SeedGap x a δ}, palmWeight P x ∂μ ≤ ENNReal.ofReal δ * ∫⁻ x, palmWeight P x ∂μ) :
    S15.weightedPrototype μ (palmWeight P) {x | ¬ P560.SeedGap x a δ} ≤ ENNReal.ofReal δ := by
  rw [S15.weightedPrototype, Measure.smul_apply, withDensity_apply _ (bad_measurable a δ), smul_eq_mul]
  calc _ ≤ (∫⁻ x, palmWeight P x ∂μ)⁻¹ * (ENNReal.ofReal δ * ∫⁻ x, palmWeight P x ∂μ) := by gcongr
    _ = ENNReal.ofReal δ * ((∫⁻ x, palmWeight P x ∂μ)⁻¹ * ∫⁻ x, palmWeight P x ∂μ) := by ring
    _ ≤ ENNReal.ofReal δ := mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)

theorem bad_pair (P δ : ℝ) (a : S12.Address) : pairLaw P {x | ¬ P560.SeedGap x a δ} ≤ ENNReal.ofReal δ := by
  refine bad_law ?_
  change ∫⁻ x in _, _ ∂(Measure.sum part) ≤ _ * ∫⁻ x, _ ∂(Measure.sum part)
  rw [Measure.restrict_sum _ (bad_measurable a δ), lintegral_sum_measure, lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun k => bad_part P k a δ

theorem bad_exact (n : ℕ) (P δ : ℝ) (a : S12.Address) : exactPalmLaw n P {x | ¬ P560.SeedGap x a δ} ≤ ENNReal.ofReal δ :=
  bad_law (bad_part P n a δ)

/-- **Sources of new disks stay away from zero.** -/
theorem seeds_ok {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (h : P560.Kind p) (a : S12.Address) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, p.law {ω | ¬ P560.SeedGap (p.finite j ω) a δ} ≤ ε := by
  obtain ⟨δ, -, h0, h1⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  refine ⟨δ, ENNReal.ofReal_pos.1 h0, .of_forall fun j => le_trans ?_ h1.le⟩
  rcases h with ⟨h, -⟩ | ⟨n, h⟩
  · have := bad_pair (p.scale j) δ a
    rwa [← (h.2.1 j).2.2, Measure.map_apply (h.2.1 j).2.1 (bad_measurable a δ)] at this
  · have := bad_exact (n j) (p.scale j) δ a
    rwa [← (h.2.2.1 j).2, Measure.map_apply (h.2.2.1 j).1 (bad_measurable a δ)] at this

end CriticalFK.P1692
#print axioms CriticalFK.P1692.seeds_ok
