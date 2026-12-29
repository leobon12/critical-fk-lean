import CriticalFK.P598Copies

/-! A choice by a common library. The library holds independent copies of the input given the local
data, and one sample of the signature for every copy. The chosen object realizes the sample of the
first copy whose signature law is dominated by the one of the actual input. If the copies have
finitely many classes, the first of them all lie below one number, which the library knows. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P598

variable {V P A S E : Type} [MeasurableSpace V] [MeasurableSpace P] [MeasurableSpace A]
  [MeasurableSpace S] [MeasurableSpace E]

/-- ρ normalized; a fixed point if the mass is 0. -/
def normal [Nonempty S] (ρ : Kernel V S) [IsFiniteKernel ρ] : Kernel V S :=
  ⟨fun v => if ρ v univ = 0 then Measure.dirac (Classical.arbitrary S) else (ρ v univ)⁻¹ • ρ v,by
    refine Measurable.ite ((ρ.measurable_coe .univ) (measurableSet_singleton 0)) measurable_const ?_
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    exact (ρ.measurable_coe .univ).inv.mul (ρ.measurable_coe hs)⟩

instance [Nonempty S] (ρ : Kernel V S) [IsFiniteKernel ρ] : IsMarkovKernel (normal ρ) := ⟨fun v => by
  change IsProbabilityMeasure (ite _ _ _)
  split_ifs with h
  · infer_instance
  · exact ⟨by simp [ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩

theorem normal_ac [Nonempty S] (ρ : Kernel V S) [IsFiniteKernel ρ] {v : V} (h : ρ v ≠ 0) :
    normal ρ v ≪ ρ v := by
  change ite _ _ _ ≪ _
  rw [ite_eq_right (fun h0 => h (Measure.measure_univ_eq_zero.1 h0))]
  exact Measure.smul_absolutelyContinuous

/-- Pairs (v',v) such that the signature law of v' is dominated by the one of v. -/
def below (ρ : Kernel V S) : Set (V × V) := {q | ρ q.1 ≪ ρ q.2}

theorem below_measurable [MeasurableSpace.CountablyGenerated S] (ρ : Kernel V S) [IsFiniteKernel ρ] :
    MeasurableSet (below ρ) :=
  Kernel.measurableSet_absolutelyContinuous (ρ.comap Prod.fst measurable_fst)
    (ρ.comap Prod.snd measurable_snd)

abbrev Library (V S : Type) := (ℕ → V) × (ℕ → S)

section Make
variable [Nonempty S] [StandardBorelSpace S] [StandardBorelSpace E] [Nonempty E]

/-- One sample for each copy. -/
def samples (ρ : Kernel V S) [IsFiniteKernel ρ] : Kernel (ℕ → V) (ℕ → S) :=
  product fun n => (normal ρ).comap (fun ω : ℕ → V => ω n) (measurable_pi_apply n)

instance (ρ : Kernel V S) [IsFiniteKernel ρ] : IsMarkovKernel (samples ρ) := by
  unfold samples; infer_instance

omit [StandardBorelSpace S] in
theorem samples_eval (ρ : Kernel V S) [IsFiniteKernel ρ] (ω : ℕ → V) (n : ℕ) :
    (samples ρ ω).map (fun s => s n) = normal ρ (ω n) :=
  Measure.infinitePi_map_eval (μ := fun n : ℕ => normal ρ (ω n)) n

/-- The library: copies from ν, then the samples. -/
def library (ν : Kernel A V) [IsMarkovKernel ν] (ρ : Kernel V S) [IsFiniteKernel ρ] :
    Kernel A (Library V S) :=
  (product fun _ : ℕ => ν) ⊗ₖ (samples ρ).comap Prod.snd measurable_snd

instance (ν : Kernel A V) [IsMarkovKernel ν] (ρ : Kernel V S) [IsFiniteKernel ρ] :
    IsMarkovKernel (library ν ρ) := by unfold library; infer_instance

omit [StandardBorelSpace S] in
theorem library_apply (ν : Kernel A V) [IsMarkovKernel ν] (ρ : Kernel V S) [IsFiniteKernel ρ] (a : A) :
    library ν ρ a = copies (ν a) ⊗ₘ samples ρ := by
  unfold library
  rw [Kernel.compProd_apply_eq_compProd_sectR]; rfl

/-- The first copy which is dominated by v. -/
def pick (ρ : Kernel V S) (v : V) (ω : ℕ → V) : ℕ := least fun k => (ω k,v) ∈ below ρ

omit [Nonempty S] in
theorem pick_measurable (ρ : Kernel V S) [IsFiniteKernel ρ] :
    Measurable fun q : V × (ℕ → V) => pick ρ q.1 q.2 :=
  measurable_least fun k => (by fun_prop : Measurable fun q : V × (ℕ → V) => (q.2 k,q.1))
    (below_measurable ρ)

/-- A number M such that every copy dominates one of the first M copies. -/
def bound (ρ : Kernel V S) (ω : ℕ → V) : ℕ := least fun M => ∀ n, ∃ k < M, (ω k,ω n) ∈ below ρ

omit [Nonempty S] in
theorem bound_measurable (ρ : Kernel V S) [IsFiniteKernel ρ] : Measurable (bound ρ) := by
  refine measurable_least fun M => ?_
  have : {ω : ℕ → V | ∀ n, ∃ k < M, (ω k,ω n) ∈ below ρ} =
      ⋂ n, ⋃ k ∈ Iio M, (fun ω : ℕ → V => (ω k,ω n)) ⁻¹' below ρ := by ext; simp
  rw [this]
  exact .iInter fun n => .biUnion (to_countable _) fun k _ =>
    (by fun_prop : Measurable fun ω : ℕ → V => (ω k,ω n)) (below_measurable ρ)

omit [Nonempty S] [StandardBorelSpace S] in
theorem pick_lt (ρ : Kernel V S) {v : V} {ω : ℕ → V} (h : ∃ n, (ω n,v) ∈ below ρ)
    (hb : ∃ M, ∀ n, ∃ k < M, (ω k,ω n) ∈ below ρ) : pick ρ v ω < bound ρ ω := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk,hr⟩ := least_spec hb n
  have h1 : (ω k,v) ∈ below ρ := Measure.AbsolutelyContinuous.trans hr hn
  exact (least_le (p := fun k => (ω k,v) ∈ below ρ) h1).trans_lt hk

/-- The sample which is realized. -/
def target (ρ : Kernel V S) (t : (V × P) × Library V S) : S := t.2.2 (pick ρ t.1.1 t.2.1)

omit [Nonempty S] in
theorem target_measurable (ρ : Kernel V S) [IsFiniteKernel ρ] :
    Measurable (target (P := P) ρ) := by
  have h1 : Measurable fun q : (ℕ → S) × ℕ => q.1 q.2 := measurable_from_prod_countable_left
    fun n => measurable_pi_apply n
  exact h1.comp (measurable_snd.snd.prodMk ((pick_measurable ρ).comp
    (measurable_fst.fst.prodMk measurable_snd.fst)))

/-- The object: conditional law of J given its signature, at the realized sample. -/
def choose (J : Kernel V (S × E)) [IsFiniteKernel J] : Kernel ((V × P) × Library V S) E :=
  J.condKernel.comap (fun t => (t.1.1,target J.fst t))
    (measurable_fst.fst.prodMk (target_measurable J.fst))

instance (J : Kernel V (S × E)) [IsFiniteKernel J] : IsMarkovKernel (choose (P := P) J) := by
  unfold choose; infer_instance

/-- For one input: what is almost sure for the pair (signature, object) of this input holds for the
realized sample and the chosen object. -/
theorem choose_ae (J : Kernel V (S × E)) [IsFiniteKernel J] (ν : Measure V) [IsProbabilityMeasure ν]
    (v : V) (p : P) {B : Set (S × E)} (hB : MeasurableSet B) (h0 : J v B = 0)
    (hν : ∀ᵐ v' ∂ν, J.fst v' ≠ 0) (hd : ∀ᵐ ω ∂copies ν, ∃ n, (ω n,v) ∈ below J.fst) :
    ∀ᵐ l ∂(copies ν ⊗ₘ samples J.fst),
      choose J ((v,p),l) {e | (target J.fst ((v,p),l),e) ∈ B} = 0 := by
  let Z : Set S := {s | J.condKernel (v,s) (Prod.mk s ⁻¹' B) ≠ 0}
  have hf : Measurable fun s => J.condKernel (v,s) (Prod.mk s ⁻¹' B) := by
    have := Kernel.measurable_kernel_prodMk_left (κ := J.condKernel.sectR v) hB
    exact this
  have hZm : MeasurableSet Z := hf (measurableSet_singleton 0).compl
  have hZ : J.fst v Z = 0 := by
    have h1 := h0
    rw [← J.disintegrate J.condKernel, Kernel.compProd_apply hB,
      lintegral_eq_zero_iff hf] at h1
    exact ae_iff.1 h1
  have hT : Measurable fun l : Library V S => target J.fst ((v,p),l) :=
    (target_measurable J.fst).comp (by fun_prop)
  have key : ∀ᵐ l ∂(copies ν ⊗ₘ samples J.fst), target J.fst ((v,p),l) ∉ Z := by
    refine Measure.ae_compProd_of_ae_ae (hT hZm.compl) ?_
    filter_upwards [copies_all ν hν,hd] with ω h1 h2
    have h3 : (ω (pick J.fst v ω),v) ∈ below J.fst := least_spec (p := fun k => (ω k,v) ∈ below J.fst) h2
    have h4 : normal J.fst (ω (pick J.fst v ω)) Z = 0 := (normal_ac J.fst (h1 _)).trans h3 hZ
    rw [← samples_eval, Measure.map_apply (measurable_pi_apply _) hZm] at h4
    exact measure_eq_zero_iff_ae_notMem.1 h4
  filter_upwards [key] with l hl
  exact not_not.1 hl

end Make

/-- The conditional law of the input given the local data. -/
def exterior [StandardBorelSpace V] [Nonempty V] (Λ : Measure (V × P)) [IsFiniteMeasure Λ]
    (a : V × P → A) : Kernel A V := condDistrib Prod.fst a Λ

instance [StandardBorelSpace V] [Nonempty V] (Λ : Measure (V × P)) [IsFiniteMeasure Λ]
    (a : V × P → A) : IsMarkovKernel (exterior Λ a) := by unfold exterior; infer_instance

/-- Finitely many classes among the copies of the input. -/
def FinitelyMany [StandardBorelSpace V] [Nonempty V] (Λ : Measure (V × P)) [IsFiniteMeasure Λ]
    (a : V × P → A) (R : Set (V × V)) : Prop :=
  ∀ᵐ l ∂Λ.map a, ∀ᵐ ω ∂copies (exterior Λ a l), ∃ M, ∀ n, ∃ k < M, (ω k,ω n) ∈ R

/-- The choice by a common library. For almost every input and pool: what is null for the pair (signature,
object) of this input is null for the realized sample and the chosen object; and the realized copy has a number
below the bound. -/
theorem choice [StandardBorelSpace V] [Nonempty V] [StandardBorelSpace S] [Nonempty S]
    [StandardBorelSpace E] [Nonempty E] (Λ : Measure (V × P)) [IsProbabilityMeasure Λ]
    {a : V × P → A} (ha : Measurable a) (J : Kernel V (S × E)) [IsFiniteKernel J]
    (h0 : ∀ᵐ q ∂Λ, J q.1 ≠ 0) (hf : FinitelyMany Λ a (below J.fst)) :
    ∀ᵐ q ∂Λ, (∀ B : Set (S × E), MeasurableSet B → J q.1 B = 0 →
        ∀ᵐ l ∂library (exterior Λ a) J.fst (a q), ∀ᵐ e ∂choose J (q,l), (target J.fst (q,l),e) ∉ B) ∧
      ∀ᵐ l ∂library (exterior Λ a) J.fst (a q), pick J.fst q.1 l.1 < bound J.fst l.1 := by
  have hJ0 : ∀ v, J v ≠ 0 ↔ J.fst v ≠ 0 := fun v => by
    rw [Kernel.fst_apply, ne_eq, ne_eq, Measure.map_eq_zero_iff measurable_fst.aemeasurable]
  have hjoint : Λ.map (fun q => (a q,q.1)) = (Λ.map a) ⊗ₘ exterior Λ a :=
    (compProd_map_condDistrib ha.aemeasurable measurable_fst.aemeasurable).symm
  have hR := below_measurable J.fst
  have h1 : ∀ᵐ l ∂Λ.map a, ∀ᵐ v ∂exterior Λ a l, J.fst v ≠ 0 := by
    have hm : MeasurableSet {r : A × V | J.fst r.2 ≠ 0} := by
      have h2 : Measurable fun r : A × V => J.fst r.2 univ :=
        (J.fst.measurable_coe .univ).comp measurable_snd
      have h3 := h2 (measurableSet_singleton 0).compl
      convert h3 using 1
      ext r; simp
    refine Measure.ae_ae_of_ae_compProd (p := fun r : A × V => J.fst r.2 ≠ 0) ?_
    rw [← hjoint]
    exact (ae_map_iff (ha.prodMk measurable_fst).aemeasurable hm).2 (h0.mono fun q hq => (hJ0 _).1 hq)
  have h2 : ∀ᵐ q ∂Λ, ∀ᵐ ω ∂copies (exterior Λ a (a q)), ∃ n, (ω n,q.1) ∈ below J.fst := by
    have hm : MeasurableSet {t : (A × V) × (ℕ → V) | ∃ n, (t.2 n,t.1.2) ∈ below J.fst} := by
      have : {t : (A × V) × (ℕ → V) | ∃ n, (t.2 n,t.1.2) ∈ below J.fst} =
          ⋃ n, (fun t : (A × V) × (ℕ → V) => (t.2 n,t.1.2)) ⁻¹' below J.fst := by ext; simp
      rw [this]
      exact .iUnion fun n => (by fun_prop : Measurable fun t : (A × V) × (ℕ → V) => (t.2 n,t.1.2)) hR
    have h3 : MeasurableSet {r : A × V | ∀ᵐ ω ∂copies (exterior Λ a r.1), ∃ n, (ω n,r.2) ∈ below J.fst} :=
      (Kernel.measurable_kernel_prodMk_left
        (κ := (product fun _ : ℕ => exterior Λ a).comap (Prod.fst : A × V → A) measurable_fst)
        hm.compl) (measurableSet_singleton 0)
    have h4 : ∀ᵐ r ∂Λ.map (fun q => (a q,q.1)), ∀ᵐ ω ∂copies (exterior Λ a r.1),
        ∃ n, (ω n,r.2) ∈ below J.fst := by
      rw [hjoint]
      refine Measure.ae_compProd_of_ae_ae h3 ?_
      filter_upwards [hf] with l hl
      exact dominated (exterior Λ a l) hR hl
    exact ae_of_ae_map (ha.prodMk measurable_fst).aemeasurable h4
  filter_upwards [h2,ae_of_ae_map ha.aemeasurable h1,ae_of_ae_map ha.aemeasurable hf]
    with q q2 q3 q4
  rw [library_apply]
  have h5 : ∀ᵐ l ∂(copies (exterior Λ a (a q)) ⊗ₘ samples J.fst),
      (∃ n, (l.1 n,q.1) ∈ below J.fst) ∧ ∃ M, ∀ n, ∃ k < M, (l.1 k,l.1 n) ∈ below J.fst := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := fun ω : ℕ → V =>
      (∃ n, (ω n,q.1) ∈ below J.fst) ∧ ∃ M, ∀ n, ∃ k < M, (ω k,ω n) ∈ below J.fst) ?_
    rw [show (copies (exterior Λ a (a q)) ⊗ₘ samples J.fst).map Prod.fst = _ from
      Measure.fst_compProd _ _]
    exact q2.and q4
  refine ⟨fun B hB q1 => ?_,h5.mono fun l l1 => pick_lt J.fst l1.1 l1.2⟩
  filter_upwards [choose_ae J (exterior Λ a (a q)) q.1 q.2 hB q1 q3 q2] with l l2
  exact measure_eq_zero_iff_ae_notMem.1 l2

end CriticalFK.P598
#print axioms CriticalFK.P598.choice
