import CriticalFK.P1910Keep
import CriticalFK.P1692Seeds
import CriticalFK.P1468Law
import CriticalFK.P1641Tree

/-! P1910: **the exact independence in the maps of size n.** On the event that a new disk with a boundary stands at the address `a`, its source seed
is uniform and independent of the nodes at the proper prefixes of `a`, of the perimeter at `a` and of the sign at `a`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1910
open I01 P1692

/-- Nodes at the proper prefixes, perimeter, sign. -/
abbrev Past := (ℕ → Unit ⊕ S12.PrimaryNode) × ℝ × Bool

def perOf (P : ℝ) (a : S12.Address) (z : PalmSample) : ℝ := ((finiteCaller z a).map fun c => (c.disk.filling.1 : ℝ) / P).getD 0
def signOf (a : S12.Address) (z : PalmSample) : Bool := ((finiteCaller z a).map fun c => c.positive).getD false

def finPast (P : ℝ) (a : S12.Address) (z : PalmSample) : Past :=
  (fun j => if j < a.length then finitePrimary z P (pairAreaUnit P) (a.take j) else .inl (), perOf P a z, signOf a z)

/-- A new disk with a boundary and the key K stands at a. -/
def Born (a : S12.Address) (K : List ℕ) (z : PalmSample) : Prop := ∃ d, finiteCaller z a = some d ∧ d.fresh = true ∧ 0 < d.disk.filling.1 ∧ d.disk.key = K

theorem finPast_measurable (P : ℝ) (a : S12.Address) : Measurable (finPast P a) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) (Measurable.prodMk ?_ ?_)
  · by_cases hj : j < a.length
    · simp only [hj, ite_true]
      exact (measurable_pi_apply _).comp (P1468.finite_measurable P)
    · simp only [hj, ite_false]; exact measurable_const
  · exact P1157.two_callers a [] fun _ M (o : Option (FanCaller (ST1.representative M))) _ => (o.map fun c => (c.disk.filling.1 : ℝ) / P).getD 0
  · exact P1157.two_callers a [] fun _ M (o : Option (FanCaller (ST1.representative M))) _ => (o.map fun c => c.positive).getD false

theorem born_measurable (a : S12.Address) (K : List ℕ) : MeasurableSet {z | Born a K z} :=
  measurableSet_setOfPred.2 (P1157.two_callers a [] fun _ M (o : Option (FanCaller (ST1.representative M))) _ =>
    ∃ d, o = some d ∧ d.fresh = true ∧ 0 < d.disk.filling.1 ∧ d.disk.key = K)

variable {k : ℕ}

theorem agree_update (K : List ℕ) (u : Seeds) (s : ℝ) : P946.Agree K u (Function.update u (1,K,0) s) := by
  refine ⟨fun q => by rw [Function.update_of_ne]; simp, fun l hl j => ⟨?_, ?_⟩⟩ <;>
    rw [Function.update_of_ne] <;> simp [hl]

theorem born_keep {y : ST1.Sample (ST4.size k)} {t : ST1.Flag (ST4.size k)} {a : S12.Address} {K : List ℕ} {u v : Seeds} (P : ℝ)
    (h : P946.Agree K u v) (hb : Born a K ⟨k,(y,u),t⟩) : Born a K ⟨k,(y,v),t⟩ ∧ finPast P a ⟨k,(y,v),t⟩ = finPast P a ⟨k,(y,u),t⟩ := by
  obtain ⟨d, h1, h2, h3, h4⟩ := hb
  obtain ⟨⟨e, h5, h6, h7, h8⟩, h9⟩ := finite_rel h t a h1 h2 h3 h4
  refine ⟨⟨e, h5, h6, h7 ▸ h3, h7 ▸ h4⟩, Prod.ext (funext fun j => ?_) (Prod.ext ?_ ?_)⟩
  · change (if j < a.length then _ else _) = (if j < a.length then _ else _)
    split_ifs with hj
    · obtain ⟨f, q1, q2, q3, q4⟩ := h9 j hj
      unfold finitePrimary
      rw [q1, q2]
      exact congrArg Sum.inr (node_same h q3 q4 _ _ _).symm
    · rfl
  · change perOf P a _ = perOf P a _
    unfold perOf
    rw [h1, h5]
    simp only [Option.map_some, Option.getD_some, h7]
  · change signOf a _ = signOf a _
    unfold signOf
    rw [h1, h5]
    simp only [Option.map_some, Option.getD_some, h8]

/-- The seed of a key is independent of an event which does not read it. -/
theorem seed_free (q : SeedKey) {B : Set Seeds} (mB : MeasurableSet B) (hB : ∀ u s, Function.update u q s ∈ B ↔ u ∈ B) {V : Set ℝ} (hV : MeasurableSet V) :
    seedsLaw (B ∩ {u | u q ∈ V}) = seedsLaw B * seedLaw V := by
  have h : seedsLaw = (seedLaw.prod seedsLaw).map (fun p : ℝ × Seeds => Function.update p.2 q p.1) := by
    unfold seedsLaw
    convert IGBlueprint.Lib.N6_4.infinitePi_eq_map_update (fun _ : SeedKey => seedLaw) (fun _ => seedLaw) q (fun _ _ => rfl) using 4
  have mE : MeasurableSet {u : Seeds | u q ∈ V} := measurable_pi_apply q hV
  have mF : Measurable fun p : ℝ × Seeds => Function.update p.2 q p.1 := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = q
    · subst hi; simpa using measurable_fst
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_snd
  have h1 : seedsLaw (B ∩ {u | u q ∈ V}) = (seedLaw.prod seedsLaw) (V ×ˢ B) := by
    conv_lhs => rw [h, Measure.map_apply mF (mB.inter mE)]
    congr 1
    ext ⟨s, u⟩
    simp only [mem_preimage, mem_inter_iff, hB, mem_ofPred_eq, Function.update_self, mem_prod]
    exact and_comm
  rw [h1, Measure.prod_prod, mul_comm]

/-- The event: past in C, a new disk at a whose source seed is in V. -/
def Ev (P : ℝ) (a : S12.Address) (C : Set Past) (V : Set ℝ) : Set PalmSample :=
  {z | finPast P a z ∈ C ∧ ∃ K, Born a K z ∧ sourceSeed z.2.1.2 K ∈ V}

theorem ev_union (P : ℝ) (a : S12.Address) (C : Set Past) (V : Set ℝ) :
    Ev P a C V = ⋃ K, (finPast P a ⁻¹' C ∩ {z | Born a K z}) ∩ {z | sourceSeed z.2.1.2 K ∈ V} := by
  ext z
  simp only [Ev, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨h1, K, h2, h3⟩; exact ⟨K, ⟨h1, h2⟩, h3⟩
  · rintro ⟨K, ⟨h1, h2⟩, h3⟩; exact ⟨h1, K, h2, h3⟩

theorem ev_measurable (P : ℝ) (a : S12.Address) {C : Set Past} (hC : MeasurableSet C) {V : Set ℝ} (hV : MeasurableSet V) :
    MeasurableSet (Ev P a C V) := by
  rw [ev_union]
  exact .iUnion fun K => ((finPast_measurable P a hC).inter (born_measurable a K)).inter (P1692.seed_measurable K hV)

/-- One map with its marks. -/
theorem ev_tape (P : ℝ) (y : ST1.Sample (ST4.size k)) (t : ST1.Flag (ST4.size k)) (a : S12.Address) {C : Set Past} (hC : MeasurableSet C)
    {V : Set ℝ} (hV : MeasurableSet V) :
    seedsLaw {u | (⟨k,(y,u),t⟩ : PalmSample) ∈ Ev P a C V} = seedsLaw {u | (⟨k,(y,u),t⟩ : PalmSample) ∈ Ev P a C univ} * seedLaw V := by
  let B : List ℕ → Set Seeds := fun K => {u | (⟨k,(y,u),t⟩ : PalmSample) ∈ finPast P a ⁻¹' C ∩ {z | Born a K z}}
  have mB : ∀ K, MeasurableSet (B K) := fun K => tape_measurable y t ((finPast_measurable P a hC).inter (born_measurable a K))
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro K K' hne
    refine disjoint_left.2 ?_
    rintro u ⟨-, d, h1, -, -, h2⟩ ⟨-, d', h1', -, -, h2'⟩
    cases h1.symm.trans h1'
    exact hne (h2.symm.trans h2')
  have hB : ∀ K u s, Function.update u (1,K,0) s ∈ B K ↔ u ∈ B K := by
    intro K u s
    have hA := agree_update K u s
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := born_keep P hA.symm h2
      exact ⟨by rw [mem_preimage] at h1 ⊢; rw [h4]; exact h1, h3⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := born_keep P hA h2
      exact ⟨by rw [mem_preimage] at h1 ⊢; rw [h4]; exact h1, h3⟩
  have e : ∀ W : Set ℝ, MeasurableSet W → seedsLaw {u | (⟨k,(y,u),t⟩ : PalmSample) ∈ Ev P a C W} = (∑' K, seedsLaw (B K)) * seedLaw W := by
    intro W hW
    have e1 : {u | (⟨k,(y,u),t⟩ : PalmSample) ∈ Ev P a C W} = ⋃ K, B K ∩ {u : Seeds | u (1,K,0) ∈ W} := by
      rw [ev_union]; ext u; simp only [mem_ofPred_eq, mem_iUnion]; rfl
    have mW : ∀ K : List ℕ, MeasurableSet {u : Seeds | u (1,K,0) ∈ W} := fun K => measurable_pi_apply (1,K,0) hW
    rw [e1, measure_iUnion (fun K K' h => (hd h).mono inter_subset_left inter_subset_left)
      fun K => (mB K).inter (mW K), ← ENNReal.tsum_mul_right]
    exact tsum_congr fun K => seed_free _ (mB K) (hB K) hW
  rw [e V hV, e univ .univ, measure_univ, mul_one]

theorem ev_part (P Q : ℝ) (k : ℕ) (a : S12.Address) {C : Set Past} (hC : MeasurableSet C) {V : Set ℝ} (hV : MeasurableSet V) :
    ∫⁻ x in Ev P a C V, palmWeight Q x ∂part k = (∫⁻ x in Ev P a C univ, palmWeight Q x ∂part k) * seedLaw V := by
  have mW := P659.palmWeight_measurable Q
  have mS := P191.measurable_sigma_in (E := fun k => FiniteSample k × ST1.Flag (ST4.size k)) k
  have m1 : ∀ t, Measurable fun z : FiniteSample k => (⟨k, z, t⟩ : PalmSample) := fun t => mS.comp (measurable_id.prodMk measurable_const)
  have expand : ∀ f : PalmSample → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂part k =
      ∫⁻ t, ∫⁻ y, ∫⁻ u, f ⟨k,(y,u),t⟩ ∂seedsLaw ∂ST1.sampleMeasure (ST4.size k) ∂Measure.count := fun f hf => by
    rw [part, lintegral_map hf mS]
    have : SFinite (finiteLaw k) := by unfold finiteLaw; infer_instance
    refine (lintegral_prod_symm (fun z : FiniteSample k × ST1.Flag (ST4.size k) => f ⟨k, z⟩) (hf.comp mS).aemeasurable).trans ?_
    refine lintegral_congr fun t => ?_
    exact lintegral_prod (fun z : FiniteSample k => f ⟨k, z, t⟩) (hf.comp (m1 t)).aemeasurable
  have hne : seedLaw V ≠ ⊤ := measure_ne_top _ _
  have inner : ∀ W : Set ℝ, MeasurableSet W → ∀ t y, ∫⁻ u, (Ev P a C W).indicator (palmWeight Q) (⟨k,(y,u),t⟩ : PalmSample) ∂seedsLaw =
      palmWeight Q ⟨k,(y,0),t⟩ * seedsLaw {u | (⟨k,(y,u),t⟩ : PalmSample) ∈ Ev P a C W} := by
    intro W hW t y
    have e : ∀ u : Seeds, (Ev P a C W).indicator (palmWeight Q) (⟨k,(y,u),t⟩ : PalmSample) =
        {u : Seeds | (⟨k,(y,u),t⟩ : PalmSample) ∈ Ev P a C W}.indicator (fun _ => palmWeight Q ⟨k,(y,0),t⟩) u := fun u => by
      simp only [indicator, mem_ofPred_eq]; rfl
    simp only [e]
    exact lintegral_indicator_const (tape_measurable y t (ev_measurable P a hC hW)) _
  rw [← lintegral_indicator (ev_measurable P a hC hV), ← lintegral_indicator (ev_measurable P a hC .univ),
    expand _ (mW.indicator (ev_measurable P a hC hV)), expand _ (mW.indicator (ev_measurable P a hC .univ)), ← lintegral_mul_const' _ _ hne]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_mul_const' _ _ hne]
  refine lintegral_congr fun y => ?_
  rw [inner V hV, inner univ .univ, ev_tape P y t a hC hV, mul_assoc]

/-- **The exact independence.** -/
theorem ev_exact (n : ℕ) (P Q : ℝ) (a : S12.Address) {C : Set Past} (hC : MeasurableSet C) {V : Set ℝ} (hV : MeasurableSet V) :
    exactPalmLaw n Q (Ev P a C V) = exactPalmLaw n Q (Ev P a C univ) * seedLaw V := by
  change S15.weightedPrototype (part n) (palmWeight Q) _ = S15.weightedPrototype (part n) (palmWeight Q) _ * _
  rw [S15.weightedPrototype, Measure.smul_apply, Measure.smul_apply, withDensity_apply _ (ev_measurable P a hC hV),
    withDensity_apply _ (ev_measurable P a hC .univ), smul_eq_mul, smul_eq_mul, ev_part P Q n a hC hV, mul_assoc]

end CriticalFK.P1910
#print axioms CriticalFK.P1910.ev_exact
