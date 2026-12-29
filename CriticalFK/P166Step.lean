import CriticalFK.S08DefsLocalLimits
import CriticalFK.P165Tree
import Mathlib.Probability.Independence.InfinitePi

/-! Sequential laws as laws of recursively constructed sequences on one sample space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P166
open S08

variable {Ω H T G E : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace T]
  [MeasurableSpace G] [MeasurableSpace E]

/-- The law of the pair (past, next record) is given by a kernel. -/
def StepLaw (μ : Measure Ω) (y : Ω → G) (x : Ω → E) (K : G → Measure E) : Prop :=
  μ.map (fun ω => (y ω, x ω)) = (μ.map y).bind fun a => (K a).map (Prod.mk a)

lemma measurable_pairK {K : G → Measure E} (hK : Measurable K) (h1 : ∀ a, K a univ ≤ 1) :
    Measurable fun a => (K a).map (Prod.mk a) :=
  P165.measurable_map_param (μ := K) hK h1 (Ψ := fun p : G × E => p) measurable_id

/-- A new record made from the past and from independent randomness. -/
theorem stepLaw_of_indep {μ : Measure Ω} [IsProbabilityMeasure μ] {h : Ω → H} {β : Ω → T}
    (hh : Measurable h) (hβ : Measurable β) (ind : IndepFun h β μ) {g : H → G}
    (hg : Measurable g) {Φ : H × T → E} (hΦ : Measurable Φ) {K : G → Measure E}
    (hK : Measurable K) (h1 : ∀ a, K a univ ≤ 1)
    (hlaw : ∀ᵐ ω ∂μ, (μ.map β).map (fun t => Φ (h ω, t)) = K (g (h ω))) :
    StepLaw μ (fun ω => g (h ω)) (fun ω => Φ (h ω, β ω)) K := by
  have hj : μ.map (fun ω => (h ω, β ω)) = (μ.map h).prod (μ.map β) :=
    (indepFun_iff_map_prod_eq_prod_map_map hh.aemeasurable hβ.aemeasurable).1 ind
  have hF : Measurable fun p : H × T => (g p.1, Φ p) := (hg.comp measurable_fst).prodMk hΦ
  unfold StepLaw
  ext A hA
  have hKA : Measurable fun a => ((K a).map (Prod.mk a)) A :=
    (Measure.measurable_coe hA).comp (measurable_pairK hK h1)
  have hgh : Measurable fun ω => g (h ω) := hg.comp hh
  have e1 : μ.map (fun ω => (g (h ω), Φ (h ω, β ω))) =
      (μ.map fun ω => (h ω, β ω)).map fun p => (g p.1, Φ p) := by
    rw [Measure.map_map hF (hh.prodMk hβ)]; rfl
  rw [e1, hj, Measure.map_apply hF hA, Measure.prod_apply (hF hA),
    lintegral_map (measurable_measure_prodMk_left (hF hA)) hh,
    Measure.bind_apply hA (measurable_pairK hK h1).aemeasurable,
    lintegral_map hKA hgh]
  refine lintegral_congr_ae ?_
  filter_upwards [hlaw] with ω hω
  have hΦω : Measurable fun t => Φ (h ω, t) := hΦ.comp measurable_prodMk_left
  rw [Measure.map_apply measurable_prodMk_left hA, ← hω,
    Measure.map_apply hΦω (measurable_prodMk_left hA)]
  rfl

/-- The law of a function of two independent maps. -/
theorem law_of_indep {μ : Measure Ω} [IsProbabilityMeasure μ] {h : Ω → H} {β : Ω → T}
    (hh : Measurable h) (hβ : Measurable β) (ind : IndepFun h β μ) {Φ : H × T → E}
    (hΦ : Measurable Φ) : μ.map (fun ω => Φ (h ω, β ω)) =
      (μ.map h).bind fun x => (μ.map β).map fun t => Φ (x, t) := by
  have hj : μ.map (fun ω => (h ω, β ω)) = (μ.map h).prod (μ.map β) :=
    (indepFun_iff_map_prod_eq_prod_map_map hh.aemeasurable hβ.aemeasurable).1 ind
  have e1 : μ.map (fun ω => Φ (h ω, β ω)) = (μ.map fun ω => (h ω, β ω)).map Φ := by
    rw [Measure.map_map hΦ (hh.prodMk hβ)]; rfl
  have hm : Measurable fun x => (μ.map β).map fun t => Φ (x, t) :=
    P165.measurable_map_param (μ := fun _ : H => μ.map β) measurable_const
      (fun _ => prob_le_one) hΦ
  rw [e1, hj]
  ext A hA
  rw [Measure.map_apply hΦ hA, Measure.prod_apply (hΦ hA), Measure.bind_apply hA hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hx : Measurable fun t => Φ (x, t) := hΦ.comp measurable_prodMk_left
  rw [Measure.map_apply hx hA]; rfl

variable {E : Type} [MeasurableSpace E]

/-- The first `d` records, the default value afterwards. -/
def trunc (e : E) (d : ℕ) (x : ℕ → E) : ℕ → E := fun j => if j < d then x j else e

lemma measurable_trunc (e : E) (d : ℕ) : Measurable (trunc e d) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j < d
  · simp only [trunc, h, ite_true]; exact measurable_pi_apply j
  · simp only [trunc, h, ite_false]; exact measurable_const

omit [MeasurableSpace E] in
lemma trunc_succ (e : E) (d : ℕ) (x : ℕ → E) :
    trunc e (d + 1) x = Function.update (trunc e d x) d (x d) := by
  funext j
  by_cases h : j = d
  · subst h; simp [trunc]
  · rw [Function.update_of_ne h]
    simp [trunc, show j < d + 1 ↔ j < d by omega]

omit [MeasurableSpace E] in
lemma trunc_apply (e : E) {d j : ℕ} (h : j < d) (x : ℕ → E) : trunc e d x j = x j := by
  simp [trunc, h]

omit [MeasurableSpace E] in
lemma trunc_trunc (e : E) {d d' : ℕ} (h : d ≤ d') (x : ℕ → E) :
    trunc e d (trunc e d' x) = trunc e d x := by
  funext j; unfold trunc; split_ifs <;> first | rfl | omega

lemma measurable_update_pair (d : ℕ) :
    Measurable fun p : (ℕ → E) × E => Function.update p.1 d p.2 := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = d
  · subst h; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst

lemma sequentialLaw_succ (e : E) {K : ℕ → (ℕ → E) → Measure E} (hK : ∀ i, Measurable (K i))
    (h1 : ∀ i y, K i y univ ≤ 1) (d : ℕ) : sequentialLaw e K (d + 1) =
      ((sequentialLaw e K d).bind fun a => (K d a).map (Prod.mk a)).map
        fun p => Function.update p.1 d p.2 := by
  have hu := measurable_update_pair (E := E) d
  have hm := measurable_pairK (hK d) (h1 d)
  have h2 : ∀ a, (K d a).map (fun y => Function.update a d y) =
      ((K d a).map (Prod.mk a)).map fun p => Function.update p.1 d p.2 := fun a => by
    rw [Measure.map_map hu measurable_prodMk_left]; rfl
  ext A hA
  rw [Measure.map_apply hu hA, Measure.bind_apply (hu hA) hm.aemeasurable]
  change (Measure.bind _ _) A = _
  simp only [h2]
  have hm2 : AEMeasurable (fun a => ((K d a).map (Prod.mk a)).map fun p => Function.update p.1 d p.2)
      (sequentialLaw e K d) := ((Measure.measurable_map _ hu).comp hm).aemeasurable
  rw [Measure.bind_apply hA hm2]
  exact lintegral_congr fun a => Measure.map_apply hu hA

/-- **Laws of sequences which are built step by step.** -/
theorem sequential_of_steps {μ : Measure Ω} [IsProbabilityMeasure μ] (e : E)
    {K : ℕ → (ℕ → E) → Measure E} (hK : ∀ i, Measurable (K i)) (h1 : ∀ i y, K i y univ ≤ 1)
    {x : Ω → ℕ → E} (hx : Measurable x) (d : ℕ)
    (hs : ∀ i < d, StepLaw μ (fun ω => trunc e i (x ω)) (fun ω => x ω i) (K i)) :
    μ.map (fun ω => trunc e d (x ω)) = sequentialLaw e K d := by
  induction d with
  | zero =>
    have : (fun ω => trunc e 0 (x ω)) = fun _ => fun _ => e := by funext ω j; simp [trunc]
    rw [this, Measure.map_const, measure_univ, one_smul]; rfl
  | succ d ih =>
    have ih := ih fun i hi => hs i (by omega)
    have hpair : Measurable fun ω => (trunc e d (x ω), x ω d) :=
      ((measurable_trunc e d).comp hx).prodMk ((measurable_pi_apply d).comp hx)
    have hs := hs d (by omega)
    unfold StepLaw at hs
    rw [sequentialLaw_succ e hK h1, ← ih, ← hs, Measure.map_map (measurable_update_pair d) hpair]
    congr 1
    funext ω
    exact trunc_succ e d (x ω)

/-- Kernels which agree almost surely give the same sequential law. -/
theorem sequentialLaw_congr (e : E) {K K' : ℕ → (ℕ → E) → Measure E} (d : ℕ)
    (h : ∀ i < d, ∀ᵐ y ∂sequentialLaw e K i, K i y = K' i y) :
    sequentialLaw e K d = sequentialLaw e K' d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ih := ih fun i hi => h i (by omega)
    change (sequentialLaw e K d).bind _ = (sequentialLaw e K' d).bind _
    rw [← ih]
    unfold Measure.bind
    congr 1
    refine Measure.map_congr ?_
    filter_upwards [h d (by omega)] with y hy
    rw [hy]

/-! ### Noise -/

abbrev Noise (T : Type*) := ℕ → T

def noiseLaw {T : Type*} [MeasurableSpace T] (ρ : Measure T) : Measure (Noise T) :=
  Measure.infinitePi fun _ => ρ

section noise
variable {T : Type*} [MeasurableSpace T] (ρ : Measure T) [IsProbabilityMeasure ρ]

instance : IsProbabilityMeasure (noiseLaw ρ) := by unfold noiseLaw; infer_instance

lemma noise_indep : iIndepFun (fun (i : ℕ) (ω : Noise T) => ω i) (noiseLaw ρ) :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

lemma noise_eval (i : ℕ) : (noiseLaw ρ).map (fun ω => ω i) = ρ :=
  Measure.infinitePi_map_eval (fun _ : ℕ => ρ) i

/-- Values at an injective list of places are again noise. -/
lemma noise_places {ι : Type*} {f : ι → ℕ} (hf : Function.Injective f) :
    (noiseLaw ρ).map (fun ω i => ω (f i)) = Measure.infinitePi fun _ : ι => ρ :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ρ) hf

/-- Two maps which read disjoint sets of places are independent. -/
lemma noise_disjoint {A B : Set ℕ} (hAB : Disjoint A B) :
    IndepFun (fun (ω : Noise T) (i : A) => ω i) (fun (ω : Noise T) (i : B) => ω i)
      (noiseLaw ρ) := by
  have hm : ∀ i, MeasurableSpace.comap (fun ω : Noise T => ω i) inferInstance ≤
      (inferInstance : MeasurableSpace (Noise T)) := fun i => (measurable_pi_apply i).comap_le
  have h := indep_iSup_of_disjoint hm (noise_indep ρ).iIndep hAB
  have e : ∀ S : Set ℕ, MeasurableSpace.comap (fun (ω : Noise T) (i : S) => ω i) inferInstance =
      ⨆ i ∈ S, MeasurableSpace.comap (fun ω : Noise T => ω i) inferInstance := by
    intro S
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_subtype]
    rfl
  rw [IndepFun_iff_Indep, e, e]
  exact h
end noise

end CriticalFK.P166
