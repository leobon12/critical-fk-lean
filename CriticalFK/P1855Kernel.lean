import CriticalFK.K13Borel

/-! P1855, pure measure theory: **an exchange identity gives one conditional kernel** (`kernel_of_exchange`). X is drawn by ν, then v by V X. For
countably many a there are an event `D a`, a code, an outside and an inside. If the insides of two draws with the same near part m X = m X' and the same
code can be exchanged, the inside is drawn by one kernel which reads near part and code only. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855

variable {X V M C O I A : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V] [MeasurableSpace M] [StandardBorelSpace M]
  [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace O] [MeasurableSpace I] [StandardBorelSpace I] [Nonempty I]
  [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- The event: a is there, has the code c, its outside is in P and its inside is in R. -/
def Bit (D : A → Set V) (cd : A → V → C) (out : A → X × V → O) (ins : A → V → I) (a : A) (c : C) (P : Set O) (R : Set I) (x : X) : Set V :=
  {v | v ∈ D a ∧ cd a v = c ∧ out a (x,v) ∈ P ∧ ins a v ∈ R}

/-- An integral over countably many values of a code. -/
theorem split_codes {ρ : Measure V} {f : V → C} (hf : Measurable f) {Cs : Set C} (hC : Cs.Countable) (h : ρ {v | f v ∉ Cs} = 0) (F : V → ℝ≥0∞) :
    ∫⁻ v, F v ∂ρ = ∑' c : Cs, ∫⁻ v in {v | f v = c}, F v ∂ρ := by
  have := hC.to_subtype
  have hU : (⋃ c : Cs, {v | f v = c}) = {v | f v ∈ Cs} := by ext v; simp
  rw [← lintegral_iUnion (s := fun c : Cs => {v | f v = c}) (fun c => hf (measurableSet_singleton c.1))
    (fun c c' hc => disjoint_left.2 fun v h1 h2 => hc (Subtype.ext (h1.symm.trans h2))),
    hU, Measure.restrict_eq_self_of_ae_mem]
  exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun v hv => not_not.1 hv

theorem kernel_of_exchange {ν : Measure X} [IsProbabilityMeasure ν] (K : Kernel X V) [IsMarkovKernel K] {D : A → Set V} (hD : ∀ a, MeasurableSet (D a))
    {cd : A → V → C} (hcd : ∀ a, Measurable (cd a)) {out : A → X × V → O} (hout : ∀ a, Measurable (out a)) {ins : A → V → I} (hins : ∀ a, Measurable (ins a))
    {m : X → M} (hm : Measurable m) {nr : O → M × C} (hnr : Measurable nr) {G : Set X} (hG : ∀ᵐ x ∂ν, x ∈ G)
    (hn : ∀ x ∈ G, ∀ a, ∀ᵐ v ∂K x, nr (out a (x,v)) = (m x,cd a v))
    (h1 : ∀ x ∈ G, ∀ x' ∈ G, m x = m x' → ∀ a a' c P R, MeasurableSet P → MeasurableSet R →
      K x (Bit D cd out ins a c P R x) * K x' (Bit D cd out ins a' c univ univ x') = K x (Bit D cd out ins a c P univ x) * K x' (Bit D cd out ins a' c univ R x'))
    (h2 : ∀ x ∈ G, ∀ a, ∃ Cs : Set C, Cs.Countable ∧ K x {v | v ∈ D a ∧ cd a v ∉ Cs} = 0) :
    ∃ κ : Kernel (M × C) I, IsMarkovKernel κ ∧ ∀ a, ((ν ⊗ₘ K).restrict {r | r.2 ∈ D a}).map (fun r => (out a r,ins a r.2)) =
      ((ν ⊗ₘ K).restrict {r | r.2 ∈ D a}).map (out a) ⊗ₘ κ.comap nr hnr := by
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  have hNG : ∀ x, x ∉ N → x ∈ G := fun x hx => by_contra fun h => hx (hN h)
  have : StandardBorelSpace A := inferInstance
  -- the law of the inside for given x, c, a, not normalised
  let E : Set ((X × C × A) × V) := {p | p.2 ∈ D p.1.2.2 ∧ cd p.1.2.2 p.2 = p.1.2.1}
  have hE : MeasurableSet E := by
    have : E = ⋃ a, {p : (X × C × A) × V | p.1.2.2 = a} ∩ ({p | p.2 ∈ D a} ∩ {p | cd a p.2 = p.1.2.1}) := by
      ext p; simp [E]
    rw [this]
    refine MeasurableSet.iUnion fun a => ((measurable_fst.snd.snd) (measurableSet_singleton a)).inter ((measurable_snd (hD a)).inter ?_)
    exact measurableSet_eq_fun ((hcd a).comp measurable_snd) measurable_fst.snd.fst
  let q : X × C × A → ℝ≥0∞ := fun z => K z.1 (Prod.mk z ⁻¹' E)
  have hKz : Measurable q := Kernel.measurable_kernel_prodMk_left (κ := K.comap (Prod.fst : X × C × A → X) measurable_fst) hE
  let insJ : (X × C × A) × V → I := fun p => ins p.1.2.2 p.2
  have hI : Measurable insJ := by
    have h : Measurable fun p : A × V => ins p.1 p.2 := measurable_from_prod_countable_right fun a => hins a
    exact h.comp (measurable_fst.snd.snd.prodMk measurable_snd)
  let i0 : I := Classical.arbitrary I
  let ℓ : X × C × A → Measure I := fun z => if q z = 0 then Measure.dirac i0 else (q z)⁻¹ • ((K z.1).restrict (Prod.mk z ⁻¹' E)).map (ins z.2.2)
  have hEz : ∀ z, MeasurableSet (Prod.mk z ⁻¹' E) := fun z => measurable_prodMk_left hE
  have hℓ : ∀ z, IsProbabilityMeasure (ℓ z) := fun z => by
    by_cases h : q z = 0
    · simp only [ℓ, h, ite_true]; infer_instance
    · refine ⟨?_⟩
      simp only [ℓ, h, ite_false]
      rw [Measure.smul_apply, Measure.map_apply (hins _) .univ, preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)
  have hℓm : Measurable ℓ := by
    refine Measure.measurable_of_measurable_coe _ fun R hR => ?_
    have hr : Measurable fun z : X × C × A => K z.1 (Prod.mk z ⁻¹' (E ∩ insJ ⁻¹' R)) :=
      Kernel.measurable_kernel_prodMk_left (κ := K.comap (Prod.fst : X × C × A → X) measurable_fst) (hE.inter (hI hR))
    have : (fun z => ℓ z R) = fun z => if q z = 0 then Measure.dirac i0 R else (q z)⁻¹ * K z.1 (Prod.mk z ⁻¹' (E ∩ insJ ⁻¹' R)) := by
      funext z
      by_cases h : q z = 0
      · simp only [ℓ, h, ite_true]
      · simp only [ℓ, h, ite_false]
        rw [Measure.smul_apply, Measure.map_apply (hins _) hR, Measure.restrict_apply (hins _ hR), smul_eq_mul, inter_comm]; rfl
    rw [this]
    exact Measurable.ite (hKz (measurableSet_singleton 0)) measurable_const (hKz.inv.mul hr)
  let f : X × C × A → ProbabilityMeasure I := fun z => ⟨ℓ z,hℓ z⟩
  have hf : Measurable f := hℓm.subtype_mk
  -- the good relation
  let S : Set ((X × C × A) × (M × C)) := {p | (p.1.1 ∉ N ∧ q p.1 ≠ 0) ∧ p.2 = (m p.1.1,p.1.2.1)}
  have hS : MeasurableSet S := ((measurable_fst.fst hNm).compl.inter ((hKz.comp measurable_fst) (measurableSet_singleton 0)).compl).inter
    (measurableSet_eq_fun measurable_snd ((hm.comp measurable_fst.fst).prodMk measurable_fst.snd.fst))
  have hbit : ∀ (z : X × C × A) R, K z.1 (Bit D cd out ins z.2.2 z.2.1 univ R z.1) = K z.1 (ins z.2.2 ⁻¹' R ∩ Prod.mk z ⁻¹' E) := fun z R => by
    congr 1; ext v; simp [Bit, E]; tauto
  have hq : ∀ z : X × C × A, K z.1 (Bit D cd out ins z.2.2 z.2.1 univ univ z.1) = q z := fun z => by rw [hbit]; simp [q]
  have hval : ∀ z R, MeasurableSet R → q z ≠ 0 → ℓ z R = (q z)⁻¹ * K z.1 (Bit D cd out ins z.2.2 z.2.1 univ R z.1) := fun z R hR h => by
    simp only [ℓ, h, ite_false]
    rw [Measure.smul_apply, Measure.map_apply (hins _) hR, Measure.restrict_apply (hins _ hR), smul_eq_mul, hbit]
  have hu : ∀ z z' b, (z,b) ∈ S → (z',b) ∈ S → f z = f z' := by
    rintro z z' b ⟨⟨a1,a2⟩,a3⟩ ⟨⟨b1,b2⟩,b3⟩
    have e := a3.symm.trans b3
    have e1 : m z.1 = m z'.1 := congrArg Prod.fst e
    have e2 : z.2.1 = z'.2.1 := congrArg Prod.snd e
    refine Subtype.ext (Measure.ext fun R hR => ?_)
    have h := h1 _ (hNG _ a1) _ (hNG _ b1) e1 z.2.2 z'.2.2 z.2.1 univ R .univ hR
    change ℓ z R = ℓ z' R
    rw [hval z R hR a2, hval z' R hR b2]
    rw [hq z] at h
    have h' := hq z'
    rw [← e2] at h'
    rw [h'] at h
    rw [← e2]
    have f1 : q z ≠ ⊤ := measure_ne_top _ _
    have f2 : q z' ≠ ⊤ := measure_ne_top _ _
    calc (q z)⁻¹ * K z.1 _ = (q z)⁻¹ * (K z.1 (Bit D cd out ins z.2.2 z.2.1 univ R z.1) * q z') * (q z')⁻¹ := by
          rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel b2 f2, mul_one]
      _ = (q z')⁻¹ * K z'.1 (Bit D cd out ins z'.2.2 z.2.1 univ R z'.1) := by
          rw [h, ← mul_assoc, ENNReal.inv_mul_cancel a2 f1, one_mul, mul_comm]
  have : Nonempty (ProbabilityMeasure I) := ⟨⟨Measure.dirac i0,inferInstance⟩⟩
  obtain ⟨F,hF,hFS⟩ := K13.borel_reading hS hf hu
  let κ : Kernel (M × C) I := ⟨fun b => (F b : Measure I),measurable_subtype_coe.comp hF⟩
  have hκ : IsMarkovKernel κ := ⟨fun b => (F b).2⟩
  refine ⟨κ,hκ,fun a => ?_⟩
  -- the identity for one x
  have key : ∀ x ∉ N, ∀ P R, MeasurableSet P → MeasurableSet R →
      K x {v | v ∈ D a ∧ out a (x,v) ∈ P ∧ ins a v ∈ R} = ∫⁻ v in {v | v ∈ D a ∧ out a (x,v) ∈ P}, κ (m x,cd a v) R ∂K x := by
    intro x hx P R hP hR
    obtain ⟨Cs,hCs,h0⟩ := h2 x (hNG x hx) a
    have ho : Measurable fun v => out a (x,v) := (hout a).comp measurable_prodMk_left
    have hDP : MeasurableSet {v | v ∈ D a ∧ out a (x,v) ∈ P} := (hD a).inter (ho hP)
    have z1 : (K x).restrict {v | v ∈ D a ∧ out a (x,v) ∈ P} {v | cd a v ∉ Cs} = 0 := by
      have hm' : MeasurableSet {v | cd a v ∉ Cs} := ((hcd a) hCs.measurableSet).compl
      rw [Measure.restrict_apply hm']
      exact measure_mono_null (t := {v | v ∈ D a ∧ cd a v ∉ Cs}) (fun v hv => ⟨hv.2.1,hv.1⟩) h0
    have e1 : K x {v | v ∈ D a ∧ out a (x,v) ∈ P ∧ ins a v ∈ R} = ∫⁻ v, (ins a ⁻¹' R).indicator 1 v ∂(K x).restrict {v | v ∈ D a ∧ out a (x,v) ∈ P} := by
      rw [lintegral_indicator_one (hins a hR), Measure.restrict_apply (hins a hR)]
      congr 1; ext v; simp; tauto
    rw [e1, split_codes (hcd a) hCs z1, split_codes (hcd a) hCs z1]
    refine tsum_congr fun c => ?_
    have hc : MeasurableSet {v | cd a v = c} := hcd a (measurableSet_singleton c.1)
    rw [lintegral_indicator_one (hins a hR), Measure.restrict_apply (hins a hR), Measure.restrict_apply ((hins a hR).inter hc),
      setLIntegral_congr_fun hc (g := fun _ => κ (m x,c) R) (fun v hv => by rw [show cd a v = c from hv]), setLIntegral_const, Measure.restrict_apply hc]
    have b1 : (ins a ⁻¹' R ∩ {v | cd a v = c}) ∩ {v | v ∈ D a ∧ out a (x,v) ∈ P} = Bit D cd out ins a c P R x := by
      ext v; simp [Bit]; tauto
    have b2 : {v | cd a v = c} ∩ {v | v ∈ D a ∧ out a (x,v) ∈ P} = Bit D cd out ins a c P univ x := by
      ext v; simp [Bit]; tauto
    rw [b1, b2]
    by_cases hz : q (x,c,a) = 0
    · have z2 : ∀ P R, K x (Bit D cd out ins a c P R x) = 0 := fun P R =>
        measure_mono_null (t := Bit D cd out ins a c univ univ x) (fun v hv => ⟨hv.1,hv.2.1,mem_univ _,mem_univ _⟩) ((hq (x,c,a)).trans hz)
      rw [z2, z2, mul_zero]
    · have e2 : ℓ (x,c,a) = κ (m x,c) := congrArg Subtype.val (hFS (x,c,a) (m x,c) ⟨⟨hx,hz⟩,rfl⟩)
      rw [← e2, hval _ R hR hz]
      have h := h1 x (hNG x hx) x (hNG x hx) rfl a a c P R hP hR
      have hq' : K x (Bit D cd out ins a c univ univ x) = q (x,c,a) := hq (x,c,a)
      rw [hq'] at h
      calc K x (Bit D cd out ins a c P R x) = K x (Bit D cd out ins a c P R x) * q (x,c,a) * (q (x,c,a))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), mul_one]
        _ = _ := by rw [h, mul_assoc, mul_comm, mul_comm (K x _) (q (x,c,a))⁻¹]
  have hDa : MeasurableSet {r : X × V | r.2 ∈ D a} := measurable_snd (hD a)
  have hp : Measurable fun r : X × V => (out a r,ins a r.2) := (hout a).prodMk ((hins a).comp measurable_snd)
  have : IsFiniteMeasure (((ν ⊗ₘ K).restrict {r | r.2 ∈ D a}).map fun r => (out a r,ins a r.2)) := inferInstance
  refine Measure.ext_prod (fun {P R} hP hR => ?_)
  rw [Measure.map_apply hp (hP.prod hR), Measure.restrict_apply (hp (hP.prod hR)), Measure.compProd_apply_prod hP hR,
    setLIntegral_map hP (Kernel.measurable_coe _ hR) (hout a), Measure.restrict_restrict (hout a hP)]
  have hset : MeasurableSet ((fun r : X × V => (out a r,ins a r.2)) ⁻¹' P ×ˢ R ∩ {r | r.2 ∈ D a}) := (hp (hP.prod hR)).inter hDa
  have hg : Measurable fun r : X × V => κ.comap nr hnr (out a r) R := (Kernel.measurable_coe _ hR).comp (hout a)
  rw [Measure.compProd_apply hset, ← lintegral_indicator ((hout a hP).inter hDa), Measure.lintegral_compProd (hg.indicator ((hout a hP).inter hDa))]
  refine lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hN0).mono fun x hx => ?_)
  have := key x hx P R hP hR
  have ho : Measurable fun v => out a (x,v) := (hout a).comp measurable_prodMk_left
  dsimp only
  have e1 : Prod.mk x ⁻¹' ((fun r : X × V => (out a r,ins a r.2)) ⁻¹' P ×ˢ R ∩ {r | r.2 ∈ D a}) = {v | v ∈ D a ∧ out a (x,v) ∈ P ∧ ins a v ∈ R} := by
    ext v; simp; tauto
  have hDP : MeasurableSet {v | v ∈ D a ∧ out a (x,v) ∈ P} := (hD a).inter (ho hP)
  rw [e1, this, ← lintegral_indicator hDP]
  refine lintegral_congr_ae ((hn x (hNG x hx) a).mono fun v hv' => ?_)
  dsimp only
  by_cases hv : v ∈ D a ∧ out a (x,v) ∈ P
  · rw [indicator_of_mem (show v ∈ {v | v ∈ D a ∧ out a (x,v) ∈ P} from hv), indicator_of_mem (show (x,v) ∈ out a ⁻¹' P ∩ {r : X × V | r.2 ∈ D a} from ⟨hv.2,hv.1⟩), Kernel.comap_apply, hv']
  · rw [indicator_of_notMem (show v ∉ {v | v ∈ D a ∧ out a (x,v) ∈ P} from hv), indicator_of_notMem (show (x,v) ∉ out a ⁻¹' P ∩ {r : X × V | r.2 ∈ D a} from fun h => hv ⟨h.2,h.1⟩)]

end CriticalFK.P1855
#print axioms CriticalFK.P1855.kernel_of_exchange
