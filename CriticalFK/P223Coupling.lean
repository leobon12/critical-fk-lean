import CriticalFK.P223Random
import CriticalFK.P223FreshLaw
import CriticalFK.S04DefsMarks

/-! P223: the coupling of the sources and the target pools of all copies, from two sharing relations between slots:
`R₁` (the same caller: share everything) and `R₂` (the same germ of the rim in `V`: share the source if it is in `V`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11 S04

abbrev Slot := ℕ × ℕ

/-! ### Representatives -/

variable {R : Slot → Slot → Prop}

theorem ex_rep (R : Slot → Slot → Prop) (i : Slot) : ∃ n, R i (Nat.unpair n) ∨ ∀ m, ¬ R i (Nat.unpair m) := by
  by_cases h : ∃ n, R i (Nat.unpair n)
  · exact h.imp fun n => Or.inl
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

/-- The least slot which is related to `i`; if there is none, `i`. -/
def rep (R : Slot → Slot → Prop) (i : Slot) : Slot :=
  if ∃ n, R i (Nat.unpair n) then Nat.unpair (Nat.find (ex_rep R i)) else i

theorem ex_unpair {i j : Slot} (h : R i j) : ∃ n, R i (Nat.unpair n) := ⟨Nat.pair j.1 j.2, by rw [Nat.unpair_pair]; exact h⟩

theorem rep_rel {i : Slot} (h : R i i) : R i (rep R i) := by
  rw [rep, ite_eq_left (ex_unpair h)]
  refine (Nat.find_spec (ex_rep R i)).resolve_right fun hn => ?_
  obtain ⟨n, hn'⟩ := ex_unpair h
  exact hn n hn'

variable (hs : ∀ i j, R i j → R j i) (ht : ∀ i j k, R i j → R j k → R i k)
include hs ht

theorem rep_self {i : Slot} (h : ¬ R i i) : rep R i = i := by
  rw [rep, ite_eq_right]
  rintro ⟨n, hn⟩
  exact h (ht _ _ _ hn (hs _ _ hn))

theorem rep_congr {i j : Slot} (h : R i j) : rep R i = rep R j := by
  have e : R i = R j := funext fun k => propext ⟨ht _ _ _ (hs _ _ h), ht _ _ _ h⟩
  have e' : ∀ n, (R i (Nat.unpair n) ∨ ∀ m, ¬ R i (Nat.unpair m)) ↔ (R j (Nat.unpair n) ∨ ∀ m, ¬ R j (Nat.unpair m)) := fun n => by
    rw [e]
  rw [rep, rep, ite_eq_left (ex_unpair h), ite_eq_left (ex_unpair (ht _ _ _ (hs _ _ h) h))]
  congr 1
  exact Nat.find_congr' (fun {n} => e' n)

theorem rep_inj {i j : Slot} (h : rep R i = rep R j) : i = j ∨ R i j := by
  by_cases hi : R i i <;> by_cases hj : R j j
  · exact Or.inr (ht _ _ _ (h ▸ rep_rel hi) (hs _ _ (rep_rel hj)))
  · exact absurd (by have := rep_rel hi; rw [h, rep_self hs ht hj] at this; exact ht _ _ _ (hs _ _ this) this) hj
  · exact absurd (by have := rep_rel hj; rw [← h, rep_self hs ht hi] at this; exact ht _ _ _ (hs _ _ this) this) hi
  · exact Or.inl (by rw [← rep_self hs ht hi, h, rep_self hs ht hj])

omit hs ht

theorem measurable_rep {X : Type} [MeasurableSpace X] {R : X → Slot → Slot → Prop} (h : ∀ i j, MeasurableSet {x | R x i j})
    (i : Slot) : Measurable fun x => rep (R x) i := by
  have h1 : ∀ n, MeasurableSet {x | R x i (Nat.unpair n)} := fun n => h _ _
  have h2 : MeasurableSet {x | ∀ m, ¬ R x i (Nat.unpair m)} := by
    rw [show {x | ∀ m, ¬ R x i (Nat.unpair m)} = ⋂ m, {x | R x i (Nat.unpair m)}ᶜ by ext; simp]
    exact MeasurableSet.iInter fun m => (h1 m).compl
  have h3 : MeasurableSet {x | ∃ n, R x i (Nat.unpair n)} := by
    rw [show {x | ∃ n, R x i (Nat.unpair n)} = ⋃ n, {x | R x i (Nat.unpair n)} by ext; simp]
    exact MeasurableSet.iUnion h1
  refine Measurable.ite h3 ?_ measurable_const
  exact (measurable_from_top (f := Nat.unpair)).comp (measurable_find (fun x => ex_rep (R x) i) fun n => (h1 n).union h2)

/-! ### The coupling -/

def qu (b : ComparisonBase) (i : Slot) : QuantumChart := b.quantum i.1 i.2
def lenOf (b : ComparisonBase) (i : Slot) : Measure ℂ := (qu b i).disk.2.2
def rimOf (b : ComparisonBase) (i : Slot) : Measure Sph := (lenOf b i).map (qu b i).embed

/-- What the geometry has to supply. -/
structure Shares (b : ComparisonBase) (V : Set Sph) (Pr : Slot → Prop) (R₁ R₂ : Slot → Slot → Prop) : Prop where
  s1 : ∀ i j, R₁ i j → R₁ j i
  t1 : ∀ i j k, R₁ i j → R₁ j k → R₁ i k
  s2 : ∀ i j, R₂ i j → R₂ j i
  t2 : ∀ i j k, R₂ i j → R₂ j k → R₂ i k
  sep1 : ∀ s n m, R₁ (s, n) (s, m) → n = m
  sep2 : ∀ s n m, R₂ (s, n) (s, m) → n = m
  pr1 : ∀ i j, R₁ i j → Pr i
  pr2 : ∀ i j, R₂ i j → Pr i
  good : ∀ i, Pr i → InjOn (qu b i).embed (closure IGBlueprint.D) ∧ ∃ s > 0, CircleLength (lenOf b i) s
  m1 : ∀ i j, R₁ i j → rimOf b i = rimOf b j
  m2 : ∀ i j, R₂ i j → (rimOf b i).restrict V = (rimOf b j).restrict V
  r12 : ∀ i j, R₁ i j → R₂ i i → R₂ i j
  off : ∀ i, Pr i → ¬ R₂ i i → rimOf b i V = 0

/-- The seeds: full samples, common samples in `V`, target pools. -/
abbrev Seeds := ((Slot → unitInterval) × (Slot → unitInterval)) × (Slot → ℕ → unitInterval)

def seedsLaw : Measure Seeds :=
  ((Measure.infinitePi fun _ => volume).prod (Measure.infinitePi fun _ => volume)).prod
    (Measure.infinitePi fun _ => Measure.infinitePi fun _ => volume)

instance : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance

variable {V : Set Sph}

def smp (b : ComparisonBase) (i : Slot) : Measure ℂ := seedLaw 0 (lenOf b i)
def smpV (V : Set Sph) (b : ComparisonBase) (i : Slot) : Measure ℂ := seedLaw 0 ((smp b i).restrict ((qu b i).embed ⁻¹' V))

instance (b : ComparisonBase) (i : Slot) : IsProbabilityMeasure (smp b i) := seed_prob _ _
instance (b : ComparisonBase) (i : Slot) : IsProbabilityMeasure (smpV V b i) := seed_prob _ _

theorem embed_meas (q : QuantumChart) : Measurable q.embed := by
  let _ : BorelSpace Sph := ⟨rfl⟩
  exact q.continuous_embed.measurable

theorem measurable_qu (i : Slot) : Measurable fun b : ComparisonBase => qu b i := measurable_quantum _ _

theorem measurable_qdisk : Measurable fun q : QuantumChart => q.disk := by
  have h : Measurable fun q : QuantumChart => (q.disk, q.chart) := comap_measurable _
  exact h.fst

theorem measurable_smp (i : Slot) : Measurable fun b => smp b i :=
  measurable_seedLaw (measurable_subtype_coe.comp ((measurable_qdisk.comp (measurable_qu i)).snd.snd))

theorem measurable_smpV (hV : MeasurableSet V) (i : Slot) : Measurable fun b => smpV V b i := by
  refine measurable_seedLaw (measurable_restrict (measurable_smp i) (fun _ => inferInstance)
    (A := {p : ComparisonBase × ℂ | (qu p.1 i).embed p.2 ∈ V}) ?_)
  exact measurable_embed'.comp (((measurable_qu i).comp measurable_fst).prodMk measurable_snd) hV

theorem smp_eq {b : ComparisonBase} {i : Slot} {s : ℝ} (hs : 0 < s) (h : CircleLength (lenOf b i) s) :
    smp b i = (lenOf b i univ)⁻¹ • lenOf b i := by
  unfold smp seedLaw lengthSampling
  rw [ite_eq_left]
  rw [h.2.1]; exact ⟨by simpa using hs, ENNReal.ofReal_lt_top⟩

theorem mass_eq (b : ComparisonBase) (i : Slot) : rimOf b i univ = lenOf b i univ := by
  rw [rimOf, Measure.map_apply (embed_meas _) MeasurableSet.univ, preimage_univ]

theorem smp_rim {b : ComparisonBase} {i : Slot} {s : ℝ} (hs : 0 < s) (h : CircleLength (lenOf b i) s) :
    (smp b i).map (qu b i).embed = (rimOf b i univ)⁻¹ • rimOf b i := by
  rw [smp_eq hs h, Measure.map_smul, mass_eq]
  · rfl
  · exact (embed_meas _).aemeasurable

theorem closure_ae {b : ComparisonBase} {i : Slot} {s : ℝ} (hs : 0 < s) (h : CircleLength (lenOf b i) s) :
    ∀ᵐ z ∂smp b i, z ∈ closure IGBlueprint.D := by
  rw [smp_eq hs h]
  refine Measure.ae_smul_measure ?_ _
  have h1 : ∀ᵐ z ∂lenOf b i, z ∈ boundaryCircle := by
    have := compl_mem_ae_iff.2 h.1; rwa [compl_compl] at this
  refine h1.mono fun z hz => ?_
  rw [show closure IGBlueprint.D = Metric.closedBall 0 1 from closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.2 (show ‖z‖ = 1 from hz).le

/-- The common sample has the law of the part in `V` of every sharing slot. -/
theorem common_law (hV : MeasurableSet V) {b : ComparisonBase} {i j : Slot} {s t : ℝ} (hs : 0 < s) (hi : CircleLength (lenOf b i) s)
    (ht : 0 < t) (hj : CircleLength (lenOf b j) t) (h : (rimOf b i).restrict V = (rimOf b j).restrict V) :
    (smp b i).map (qu b i).embed V • (smpV V b j).map (qu b j).embed = ((smp b i).map (qu b i).embed).restrict V := by
  have ej := embed_meas (qu b j)
  set k : ℝ≥0∞ := (rimOf b i univ)⁻¹ with hk
  set l : ℝ≥0∞ := (rimOf b j univ)⁻¹ with hl
  have mi : rimOf b i univ = ENNReal.ofReal s := by rw [mass_eq, hi.2.1]
  have mj : rimOf b j univ = ENNReal.ofReal t := by rw [mass_eq, hj.2.1]
  have hl0 : l ≠ 0 := by rw [hl, mj]; exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hlt : l ≠ ⊤ := by rw [hl, mj]; exact ENNReal.inv_ne_top.2 (by simpa using ht)
  have hm : rimOf b i V = rimOf b j V := by
    have := congrArg (fun μ : Measure Sph => μ univ) h; simpa using this
  -- the part of the slot `j`
  have h1 : (smp b j).map (qu b j).embed V • (smpV V b j).map (qu b j).embed = ((smp b j).map (qu b j).embed).restrict V := by
    have h4 := mass_mul_seedLaw 0 ((smp b j).restrict ((qu b j).embed ⁻¹' V)) (measure_lt_top _ _)
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at h4
    rw [Measure.map_apply ej hV, Measure.restrict_map ej hV, ← h4, Measure.map_smul]
    · rfl
    · exact ej.aemeasurable
  rw [smp_rim hs hi, ← hk]
  rw [smp_rim ht hj, ← hl] at h1
  rw [Measure.restrict_smul, h, Measure.smul_apply, hm]
  rw [Measure.restrict_smul, Measure.smul_apply] at h1
  have h2 : (rimOf b j).restrict V = l⁻¹ • (l • rimOf b j V) • (smpV V b j).map (qu b j).embed := by
    rw [h1, smul_smul, ENNReal.inv_mul_cancel hl0 hlt, one_smul]
  rw [h2]
  simp only [smul_smul, smul_eq_mul]
  congr 1
  rw [← mul_assoc l⁻¹, ENNReal.inv_mul_cancel hl0 hlt, one_mul]

end CriticalFK.P223
