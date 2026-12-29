import CriticalFK.P149CornerLocal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P662
open F04 S07

abbrev jump (w : RawPath) (a : Side) (t : ℝ≥0) : ℝ := sideJump (0, w) a t

def eps (n : ℕ) : ℝ≥0 := 1 / (n + 1 : ℕ)

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma eps_small {T : ℝ≥0} (hT : 0 < T) : ∃ n, eps n < T := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hT
  exact ⟨n, by simpa [eps] using hn⟩

def Avoid (w : RawPath) (A : Set ℝ) : Prop :=
  ∀ t, 0 < t → jump w .left t ≠ 0 → |jump w .left t| ∉ A

def Distinct (w : RawPath) : Prop :=
  Set.InjOn (fun t => |jump w .left t|) {t | 0 < t ∧ jump w .left t ≠ 0}

def Accum (w : RawPath) : Prop :=
  ∀ n : ℕ, ∃ t ∈ Ioo 0 (eps n), jump w .left t ≠ 0

def ScalarGood (w : RawPath) (A : Set ℝ) : Prop := Avoid w A ∧ Distinct w ∧ Accum w

lemma measurable_jump (a : Side) : Measurable (fun p : RawPath × ℝ≥0 => jump p.1 a p.2) :=
  (P145.measurable_sideJump_joint a).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

lemma avoid_null (A : Set ℝ) (hA : MeasurableSet A) (μ : Measure RawPath) [SFinite μ] :
    NullMeasurableSet {w | Avoid w A} μ := by
  have h := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (Y := ℝ≥0)
    (E := {p | 0 < p.2 ∧ jump p.1 .left p.2 ≠ 0 ∧ |jump p.1 .left p.2| ∈ A})
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_eq_fun (measurable_jump .left) measurable_const).compl.inter
        ((measurable_jump .left).abs hA)))
  convert h.compl using 1
  ext w
  simp only [Avoid, mem_setOf_eq, mem_compl_iff, not_exists, not_and]

lemma distinct_null (μ : Measure RawPath) [SFinite μ] :
    NullMeasurableSet {w | Distinct w} μ := by
  have hs : Measurable (fun p : RawPath × (ℝ≥0 × ℝ≥0) => jump p.1 .left p.2.1) :=
    (measurable_jump .left).comp (measurable_fst.prodMk measurable_snd.fst)
  have ht : Measurable (fun p : RawPath × (ℝ≥0 × ℝ≥0) => jump p.1 .left p.2.2) :=
    (measurable_jump .left).comp (measurable_fst.prodMk measurable_snd.snd)
  have h := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (Y := ℝ≥0 × ℝ≥0)
    (E := {p | (0 < p.2.1 ∧ jump p.1 .left p.2.1 ≠ 0) ∧
      (0 < p.2.2 ∧ jump p.1 .left p.2.2 ≠ 0) ∧
      |jump p.1 .left p.2.1| = |jump p.1 .left p.2.2| ∧ p.2.1 ≠ p.2.2})
    (((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_eq_fun hs measurable_const).compl).inter
      (((measurableSet_lt measurable_const measurable_snd.snd).inter
        (measurableSet_eq_fun ht measurable_const).compl).inter
        ((measurableSet_eq_fun hs.abs ht.abs).inter
          (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl)))
  convert h.compl using 1
  ext w
  simp only [Distinct, Set.InjOn, mem_setOf_eq, mem_compl_iff, Prod.exists,
    not_exists, not_and, not_not]
  constructor
  · intro h s t hs ht; exact h hs ht
  · intro h s hs t ht; exact h s t hs ht

lemma accum_null (μ : Measure RawPath) [SFinite μ] :
    NullMeasurableSet {w | Accum w} μ := by
  simp only [Accum, setOf_forall]
  apply NullMeasurableSet.iInter
  intro n
  exact MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (Y := ℝ≥0)
    (((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)).inter
      (measurableSet_eq_fun (measurable_jump .left) measurable_const).compl)

lemma scalar_null {A : Set ℝ} (hA : A.Countable) (μ : Measure RawPath) [SFinite μ] :
    NullMeasurableSet {w | ScalarGood w A} μ :=
  (avoid_null A hA.measurableSet μ).inter ((distinct_null μ).inter (accum_null μ))

lemma ae_prod_of_ae_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} [SFinite Q] {p : X × Y → Prop}
    (hm : NullMeasurableSet {z | p z} (P.prod Q))
    (h : ∀ᵐ x ∂ P, ∀ᵐ y ∂ Q, p (x, y)) : ∀ᵐ z ∂ P.prod Q, p z := by
  change (P.prod Q) {z | p z}ᶜ = 0
  rw [Measure.prod_apply₀ hm.compl]
  have he : ∀ᵐ x ∂ P, Q (Prod.mk x ⁻¹' {z | p z}ᶜ) = 0 := h
  exact (lintegral_congr_ae he).trans (by simp)

lemma ae_map_of_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {f : X → Y} (hf : Measurable f) {p : Y → Prop}
    (hm : NullMeasurableSet {y | p y} (P.map f))
    (h : ∀ᵐ x ∂ P, p (f x)) : ∀ᵐ y ∂ P.map f, p y := by
  change P.map f {y | p y}ᶜ = 0
  rw [Measure.map_apply₀ hf.aemeasurable hm.compl]
  exact h

lemma accum_infinite {w : RawPath} (h : Accum w) {T : ℝ≥0} (hT : 0 < T) :
    {t | t ∈ Ioo 0 T ∧ jump w .left t ≠ 0}.Infinite := by
  have small : ∀ U : ℝ≥0, 0 < U → ∃ t ∈ Ioo 0 U, jump w .left t ≠ 0 := by
    intro U hU
    obtain ⟨n, hn⟩ := eps_small hU
    obtain ⟨t, ht, hj⟩ := h n
    exact ⟨t, ⟨ht.1, ht.2.trans hn⟩, hj⟩
  intro hf
  obtain ⟨t, ht⟩ := small T hT
  obtain ⟨s, hs, hmin⟩ := hf.exists_minimalFor id _ ⟨t, ht⟩
  obtain ⟨u, hu, hj⟩ := small s hs.1.1
  exact (not_le_of_gt hu.2) (hmin ⟨⟨hu.1, hu.2.trans hs.1.2⟩, hj⟩ hu.2.le)

end CriticalFK.P662
