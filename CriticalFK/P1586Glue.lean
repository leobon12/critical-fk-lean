import CriticalFK.P1586Defs
import CriticalFK.K14Colour

/-! P1586: if the content of an isolated disk can be drawn from the fields on U alone, up to null sets, then inputs over
two copies of the fields which agree on U can share a disk: `P1432.Gap1`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1586
open I01 P701 P1432

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Reaching the inputs over given fields and content -/

/-- Kernels which reach, over almost every value of the readings r a on G a, an input with this value. -/
theorem exists_reach {V R : Type*} [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V] [MeasurableSpace R]
    [StandardBorelSpace R] (μ : Measure V) [IsFiniteMeasure μ] (G : S12.Address → Set V)
    (hG : ∀ a, MeasurableSet (G a)) (r : S12.Address → V → R) (hr : ∀ a, Measurable (r a)) :
    ∃ q : Kernel R V, IsMarkovKernel q ∧
      ∀ ν : Measure R, SFinite ν → ν ≪ Measure.sum (fun a => (μ.restrict (G a)).map (r a)) →
        (ν ⊗ₘ q).map Prod.snd ≪ μ ∧ ∀ᵐ p ∂ν ⊗ₘ q, ∃ a, p.2 ∈ G a ∧ r a p.2 = p.1 := by
  let c : S12.Address → ℝ≥0∞ := fun a => (2⁻¹ : ℝ≥0∞) ^ (Encodable.encode a + 1)
  have c0 : ∀ a, c a ≠ 0 := fun a => pow_ne_zero _ (by simp)
  let N : Measure (R × V) := Measure.sum fun a => c a • (μ.restrict (G a)).map fun v => (r a v,v)
  have mr : ∀ a, Measurable fun v => (r a v,v) := fun a => (hr a).prodMk measurable_id
  have hsum : ∑' a, c a ≤ 1 := by
    calc ∑' a, c a ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
          ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 1))
      _ = 1 := by
          simp_rw [pow_succ]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
          exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have hfin : IsFiniteMeasure N := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    calc ∑' a, (c a • (μ.restrict (G a)).map fun v => (r a v,v)) univ ≤ ∑' a, c a * μ univ := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (mr a) MeasurableSet.univ, preimage_univ]
          exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
      _ = (∑' a, c a) * μ univ := ENNReal.tsum_mul_right
      _ ≤ 1 * μ univ := mul_le_mul_left hsum _
      _ < ⊤ := by rw [one_mul]; exact measure_lt_top _ _⟩
  have hfst : Measure.sum (fun a => (μ.restrict (G a)).map (r a)) ≪ N.fst := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.fst_apply hA, Measure.sum_apply _ (measurable_fst hA), ENNReal.tsum_eq_zero] at h0
    rw [Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
    intro a
    have := h0 a
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (c0 a), Measure.map_apply (mr a) (measurable_fst hA)] at this
    rwa [Measure.map_apply (hr a) hA]
  have hsnd : N.map Prod.snd ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply measurable_snd hA, Measure.sum_apply _ (measurable_snd hA), ENNReal.tsum_eq_zero]
    intro a
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (mr a) (measurable_snd hA)]
    exact mul_eq_zero_of_right _ (le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) zero_le)
  have hprop : ∀ᵐ p ∂N, ∃ a, p.2 ∈ G a ∧ r a p.2 = p.1 := by
    refine Measure.ae_sum_iff.2 fun a => Measure.ae_smul_measure ?_ _
    refine (ae_map_iff (mr a).aemeasurable ?_).2 ((ae_restrict_mem (hG a)).mono fun v hv => ⟨a,hv,rfl⟩)
    simp only [ofPred_exists]
    exact .iUnion fun b => (measurable_snd (hG b)).inter (measurableSet_eq_fun ((hr b).comp measurable_snd) measurable_fst)
  refine ⟨N.condKernel,inferInstance,fun ν _ hν => ?_⟩
  have h : ν ⊗ₘ N.condKernel ≪ N := by
    conv_rhs => rw [← N.disintegrate N.condKernel]
    exact (hν.trans hfst).compProd_left _
  exact ⟨(h.map measurable_snd).trans hsnd,h.ae_le hprop⟩

/-! ### The coupling -/

/-- A finite kernel, normalized where it is not zero. -/
theorem exists_normal {L C : Type*} [MeasurableSpace L] [MeasurableSpace C] [Nonempty C] (κ : Kernel L C)
    [IsFiniteKernel κ] : ∃ k : Kernel L C, IsMarkovKernel k ∧ ∀ l, κ l ≠ 0 → k l ≪ κ l := by
  let c : C := Classical.arbitrary C
  have hs : MeasurableSet {l | κ l univ = 0} := (κ.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)
  let k : Kernel L C := ⟨fun l => if κ l univ = 0 then Measure.dirac c else (κ l univ)⁻¹ • κ l,
    Measurable.ite hs measurable_const (Measure.measurable_of_measurable_coe _ fun A hA => by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact (κ.measurable_coe MeasurableSet.univ).inv.mul (κ.measurable_coe hA))⟩
  refine ⟨k,⟨fun l => ?_⟩,fun l hl => ?_⟩
  · change IsProbabilityMeasure (if κ l univ = 0 then _ else _)
    split_ifs with h
    · infer_instance
    · exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)⟩
  · change (if κ l univ = 0 then _ else _) ≪ κ l
    rw [ite_eq_right (fun h => hl (Measure.measure_univ_eq_zero.1 h))]
    exact Measure.smul_absolutelyContinuous

/-- Drawing twice, independently, and looking at one draw only. -/
theorem one_draw {N R V W : Type*} [MeasurableSpace N] [MeasurableSpace R] [MeasurableSpace V] [MeasurableSpace W]
    (ν : Measure N) [SFinite ν] {g : N → R} (hg : Measurable g) (q : Kernel R V) [IsMarkovKernel q]
    (η : Kernel N W) [IsSFiniteKernel η] {f : W → V} (hf : Measurable f) (h : η.map f = q.comap g hg) :
    (ν ⊗ₘ η).map (fun t => (g t.1,f t.2)) = ν.map g ⊗ₘ q := by
  have e1 : (ν ⊗ₘ η).map (Prod.map id f) = ν ⊗ₘ q.comap g hg := by rw [← h, Measure.compProd_map hf]
  have e2 := P599.map_compProd_pull ν (q.comap g hg) q hg.aemeasurable (ae_of_all _ fun _ => rfl)
  rw [← e2, ← e1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem fieldsStandard : StandardBorelSpace Fields := by
  have h2 := P206.auxiliary_standardBorel
  have h3 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  exact inferInstance

/-- The fields show the colour of an isolated disk, for every free surface (K45; the clause of the exploration: `K13.ColourRead`). -/
def ColourRead : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ColourOf (fieldInputLaw .marks x)

/-- **The coupling**: draw the content from the common local fields, then both inputs over their fields and this content. The colours agree, because
both inputs have the same fields in U and the same place of the disk. -/
theorem gap1_of_contents (hF : FieldInputMeasurable) (h : LocalContents) (hc : ColourRead) : P1432.Gap1 := by
  intro Ω _ x hx K U hK P hP p1 p2 hp
  obtain ⟨κ,hκ,hne,hac⟩ := h Ω x hx K U hK
  obtain ⟨col,-,hcol⟩ := hc Ω x hx K U hK
  obtain ⟨i0,-,ha,-⟩ := hF .free Ω x hx .marks (by decide)
  have : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff ha).2 i0
  have := fieldsStandard
  have mI : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  have : IsProbabilityMeasure (fieldsLaw x) := (Measure.isProbabilityMeasure_map_iff mI.aemeasurable).2 inferInstance
  have : Nonempty FieldInput := (nonempty_of_isProbabilityMeasure (fieldInputLaw .marks x))
  have mL := P589.localFields_measurable U
  obtain ⟨k,hk,hkκ⟩ := exists_normal κ
  let G : S12.Address → Set FieldInput := fun a => {v | DiskAround K U v.1 a}
  let r : S12.Address → FieldInput → Fields × Content := fun a v => (inputFields .marks v,content v.1 a)
  have mG : ∀ a, MeasurableSet (G a) := fun a => measurable_fst (disk_measurable hK U a)
  have mr : ∀ a, Measurable (r a) := fun a => mI.prodMk ((content_measurable a).comp measurable_fst)
  obtain ⟨q,hq,hreach⟩ := exists_reach (fieldInputLaw .marks x) G mG r mr
  let ν : Measure ((Fields × Fields) × Content) := P ⊗ₘ k.comap (fun p => S16.localFields U p.1) (mL.comp measurable_fst)
  have wall : ∀ᵐ p ∂P, κ (S16.localFields U p.1) ≠ 0 := by
    filter_upwards [hp, ae_of_ae_map measurable_fst.aemeasurable (p1.ae_le hne)] with p h1 h2 using h2 h1.2
  -- fields and content of one side are dominated by the law of the contents
  have side {f : Fields × Fields → Fields} (hf : Measurable f) (hP' : P.map f ≪ fieldsLaw x)
      (hl : ∀ᵐ p ∂P, S16.localFields U (f p) = S16.localFields U p.1) :
      ν.map (fun t => (f t.1,t.2)) ≪ contentLaw x K U := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have h1 := hac h0
    have mA : MeasurableSet ((fun t : (Fields × Fields) × Content => (f t.1,t.2)) ⁻¹' A) := (by fun_prop :
      Measurable fun t : (Fields × Fields) × Content => (f t.1,t.2)) hA
    rw [Measure.map_apply (by fun_prop) hA, compProd_null_iff mA]
    rw [compProd_null_iff hA] at h1
    filter_upwards [ae_of_ae_map hf.aemeasurable (hP'.ae_le h1), hl, wall] with p h2 h3 h4
    refine hkκ _ h4 ?_
    rw [← h3]
    exact h2
  let g1 : (Fields × Fields) × Content → Fields × Content := fun t => (t.1.1,t.2)
  let g2 : (Fields × Fields) × Content → Fields × Content := fun t => (t.1.2,t.2)
  have m1 : Measurable g1 := by fun_prop
  have m2 : Measurable g2 := by fun_prop
  obtain ⟨a1,b1⟩ := hreach (ν.map g1) inferInstance (side measurable_fst p1 (ae_of_all _ fun _ => rfl))
  obtain ⟨a2,b2⟩ := hreach (ν.map g2) inferInstance (side measurable_snd p2 (hp.mono fun p h => h.1.symm))
  let η : Kernel ((Fields × Fields) × Content) (FieldInput × FieldInput) := q.comap g1 m1 ×ₖ q.comap g2 m2
  let ρ := ν ⊗ₘ η
  have e1 : ρ.map (fun t => (g1 t.1,t.2.1)) = ν.map g1 ⊗ₘ q :=
    one_draw ν m1 q η measurable_fst (by rw [← Kernel.fst_eq, Kernel.fst_prod])
  have e2 : ρ.map (fun t => (g2 t.1,t.2.2)) = ν.map g2 ⊗ₘ q :=
    one_draw ν m2 q η measurable_snd (by rw [← Kernel.snd_eq, Kernel.snd_prod])
  rw [← e1] at a1 b1
  rw [← e2] at a2 b2
  have n1 : Measurable fun t : ((Fields × Fields) × Content) × FieldInput × FieldInput => (g1 t.1,t.2.1) := by fun_prop
  have n2 : Measurable fun t : ((Fields × Fields) × Content) × FieldInput × FieldInput => (g2 t.1,t.2.2) := by fun_prop
  have c1 := ae_of_ae_map n1.aemeasurable b1
  have c2 := ae_of_ae_map n2.aemeasurable b2
  rw [Measure.map_map measurable_snd n1] at a1
  rw [Measure.map_map measurable_snd n2] at a2
  have mII : Measurable fun q : FieldInput × FieldInput => (inputFields .marks q.1,inputFields .marks q.2) :=
    (mI.comp measurable_fst).prodMk (mI.comp measurable_snd)
  have hQ : (ρ.map Prod.snd).map (fun q => (inputFields .marks q.1,inputFields .marks q.2)) = P := by
    rw [Measure.map_map mII measurable_snd]
    have : ((fun q : FieldInput × FieldInput => (inputFields .marks q.1,inputFields .marks q.2)) ∘ Prod.snd) =ᵐ[ρ]
        Prod.fst ∘ Prod.fst := by
      filter_upwards [c1, c2] with t h1 h2
      obtain ⟨a,-,h1⟩ := h1
      obtain ⟨b,-,h2⟩ := h2
      have h3 : inputFields .marks t.2.1 = t.1.1.1 := congrArg Prod.fst h1
      have h4 : inputFields .marks t.2.2 = t.1.1.2 := congrArg Prod.fst h2
      exact Prod.ext h3 h4
    rw [Measure.map_congr this, ← Measure.map_map measurable_fst measurable_fst]
    have h1 : ρ.map Prod.fst = ν := Measure.fst_compProd ν η
    rw [h1]
    exact Measure.fst_compProd P _
  have hQ1 : (ρ.map Prod.snd).map Prod.fst ≪ fieldInputLaw .marks x := by rw [Measure.map_map measurable_fst measurable_snd]; exact a1
  have hQ2 : (ρ.map Prod.snd).map Prod.snd ≪ fieldInputLaw .marks x := by rw [Measure.map_map measurable_snd measurable_snd]; exact a2
  refine ⟨ρ.map Prod.snd,hQ,hQ1,hQ2,?_⟩
  · have mS : MeasurableSet {w : FieldInput × FieldInput | ∃ a b, w.1 ∈ G a ∧ w.2 ∈ G b ∧ content w.1.1 a = content w.2.1 b} := by
      simp only [ofPred_exists]
      exact .iUnion fun a => .iUnion fun b => (measurable_fst (mG a)).inter ((measurable_snd (mG b)).inter
        (measurableSet_eq_fun ((content_measurable a).comp measurable_fst.fst)
          ((content_measurable b).comp measurable_snd.fst)))
    have : ∀ᵐ w ∂ρ.map Prod.snd, ∃ a b, w.1 ∈ G a ∧ w.2 ∈ G b ∧ content w.1.1 a = content w.2.1 b := by
      refine (ae_map_iff measurable_snd.aemeasurable mS).2 ?_
      filter_upwards [c1, c2] with t h1 h2
      obtain ⟨a,ha,h1⟩ := h1
      obtain ⟨b,hb,h2⟩ := h2
      exact ⟨a,b,ha,hb,(congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm⟩
    have hl : ∀ᵐ w ∂ρ.map Prod.snd, S16.localFields U (inputFields .marks w.1) = S16.localFields U (inputFields .marks w.2) := by
      rw [← hQ] at hp
      exact (ae_of_ae_map mII.aemeasurable hp).mono fun w h => h.1
    filter_upwards [this, hl, ae_of_ae_map measurable_fst.aemeasurable (hQ1.ae_le (ae_all_iff.2 hcol)),
      ae_of_ae_map measurable_snd.aemeasurable (hQ2.ae_le (ae_all_iff.2 hcol))] with w ⟨a,b,ha,hb,h⟩ h1 h2 h3
    refine shared_of_content ha hb h ((h2 a ha).trans (Eq.trans ?_ (h3 b hb).symm))
    rw [h1, place_of_content ha.1 hb.1 h]

end CriticalFK.P1586

#print axioms CriticalFK.P1586.gap1_of_contents
