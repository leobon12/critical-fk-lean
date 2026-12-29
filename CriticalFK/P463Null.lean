import CriticalFK.P106Limit
import Mathlib.Topology.Order.Cadlag

/-! P463: continuity and cadlag paths read at rational times; the inverse of a clock at all times;
a set of full measure on which countably many almost measurable objects are measurable. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open CriticalFK.S05 (rationalTime)

theorem all_set {X : Type*} [MeasurableSpace X] {P : ℕ → X → Prop} (h : ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∀ i, P i x} := by
  have : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by ext; simp
  rw [this]; exact MeasurableSet.iInter h
theorem ex_set {X : Type*} [MeasurableSpace X] {P : ℕ → X → Prop} (h : ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∃ i, P i x} := by
  have : {x | ∃ i, P i x} = ⋃ i, {x | P i x} := by ext; simp
  rw [this]; exact MeasurableSet.iUnion h

section paths
variable {E : Type*} [MetricSpace E]

/-- error -/
def er (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
theorem er_pos (k : ℕ) : 0 < er k := by unfold er; positivity
theorem er_small {ε : ℝ} (h : 0 < ε) : ∃ k, er k < ε := exists_nat_one_div_lt h

def Ct (u : ℝ≥0 → E) (t : ℝ≥0) : Prop :=
  ∀ k, ∃ m, ∀ n, |(rationalTime n : ℝ) - t| < er m → dist (u (rationalTime n)) (u t) ≤ er k
def Rt (u : ℝ≥0 → E) (t : ℝ≥0) : Prop :=
  ∀ k, ∃ m, ∀ n, t < rationalTime n → (rationalTime n : ℝ) < t + er m → dist (u (rationalTime n)) (u t) ≤ er k
def Lt (u : ℝ≥0 → E) (t : ℝ≥0) : Prop :=
  ∀ k, ∃ m, ∀ n n', rationalTime n < t → (t : ℝ) - er m < rationalTime n → rationalTime n' < t → (t : ℝ) - er m < rationalTime n' →
    dist (u (rationalTime n)) (u (rationalTime n')) ≤ er k

theorem rat_btw {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : ∃ n, a < rationalTime n ∧ (rationalTime n : ℝ) < b := by
  have h1 : a.toNNReal < b.toNNReal := (Real.toNNReal_lt_toNNReal_iff (ha.trans_lt h)).2 h
  obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1)
  refine ⟨n, ?_, ?_⟩
  · have := NNReal.coe_lt_coe.2 hn.1; rwa [Real.coe_toNNReal _ ha] at this
  · have := NNReal.coe_lt_coe.2 hn.2; rwa [Real.coe_toNNReal _ (ha.trans h.le)] at this

theorem continuous_iff_rat {u : ℝ≥0 → E} : Continuous u ↔ ∀ t, Ct u t := by
  constructor
  · intro h t k
    obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 h t (er k) (er_pos k)
    obtain ⟨m, hm⟩ := er_small hδ
    exact ⟨m, fun n hn => (h1 _ (by rw [NNReal.dist_eq]; exact hn.trans hm)).le⟩
  · intro h
    refine Metric.continuous_iff.2 fun t ε hε => ?_
    obtain ⟨k, hk⟩ := er_small (half_pos hε)
    obtain ⟨m, hm⟩ := h t k
    refine ⟨er m, er_pos m, fun s hs => ?_⟩
    rw [NNReal.dist_eq] at hs
    obtain ⟨m', hm'⟩ := h s k
    obtain ⟨n, h1, h2⟩ := rat_btw (a := s) (b := s + min (er m') (er m - |(s : ℝ) - t|)) s.2
      (lt_add_of_pos_right _ (lt_min (er_pos _) (sub_pos.2 hs)))
    have a1 := min_le_left (er m') (er m - |(s : ℝ) - t|)
    have a2 := min_le_right (er m') (er m - |(s : ℝ) - t|)
    have b1 := hm n (by
      have := abs_sub_le (rationalTime n : ℝ) s t
      rw [abs_of_pos (sub_pos.2 h1)] at this; linarith)
    have b2 := hm' n (by rw [abs_of_pos (sub_pos.2 h1)]; linarith)
    calc dist (u s) (u t) ≤ dist (u s) (u (rationalTime n)) + dist (u (rationalTime n)) (u t) := dist_triangle _ _ _
      _ < ε := by rw [dist_comm (u s)]; linarith

/-- a value at a real time is close to a value at a rational time a little later -/
theorem near_right {u : ℝ≥0 → E} (h : ∀ t, Rt u t) (s : ℝ≥0) {b : ℝ} (hb : (s : ℝ) < b) (k : ℕ) :
    ∃ n, s < rationalTime n ∧ (rationalTime n : ℝ) < b ∧ dist (u (rationalTime n)) (u s) ≤ er k := by
  obtain ⟨m, hm⟩ := h s k
  obtain ⟨n, h1, h2⟩ := rat_btw (a := s) (b := min b (s + er m)) s.2 (lt_min hb (lt_add_of_pos_right _ (er_pos _)))
  exact ⟨n, NNReal.coe_lt_coe.1 h1, h2.trans_le (min_le_left _ _), hm n (NNReal.coe_lt_coe.1 h1) (h2.trans_le (min_le_right _ _))⟩

theorem cadlag_iff_rat [CompleteSpace E] {u : ℝ≥0 → E} : IsCadlag u ↔ ∀ t, Rt u t ∧ Lt u t := by
  constructor
  · intro h t
    constructor
    · intro k
      obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (h.isRightContinuous t) (er k) (er_pos k)
      obtain ⟨m, hm⟩ := er_small hδ
      refine ⟨m, fun n h2 h3 => (h1 h2 ?_).le⟩
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 h2))]; linarith
    · intro k
      obtain ⟨l, hl⟩ := h.tendsto_nhdsLT t
      obtain ⟨δ, hδ, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hl (er k / 2) (half_pos (er_pos k))
      obtain ⟨m, hm⟩ := er_small hδ
      have h2 : ∀ n, rationalTime n < t → (t : ℝ) - er m < rationalTime n → dist (u (rationalTime n)) l < er k / 2 := fun n a b =>
        h1 a (by rw [NNReal.dist_eq, abs_of_neg (sub_neg.2 (NNReal.coe_lt_coe.2 a))]; linarith)
      refine ⟨m, fun n n' a b a' b' => ?_⟩
      have c1 := h2 n a b
      have c2 := h2 n' a' b'
      have := dist_triangle_right (u (rationalTime n)) (u (rationalTime n')) l
      linarith
  · intro h
    have hR := fun t => (h t).1
    refine ⟨fun t => Metric.continuousWithinAt_iff.2 fun ε hε => ?_, fun t => ?_⟩
    · obtain ⟨k, hk⟩ := er_small (half_pos hε)
      obtain ⟨m, hm⟩ := hR t k
      refine ⟨er m, er_pos m, fun {s} hs hd => ?_⟩
      have hs' : (t : ℝ) < s := NNReal.coe_lt_coe.2 hs
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 hs')] at hd
      obtain ⟨n, h1, h2, h3⟩ := near_right hR s (b := t + er m) (by linarith) k
      have h4 := hm n (lt_trans hs h1) h2
      have := dist_triangle_left (u s) (u t) (u (rationalTime n))
      linarith
    · by_cases h0 : t = 0
      · subst h0
        refine ⟨u 0, ?_⟩
        have : Iio (0 : ℝ≥0) = ∅ := by ext x; simp
        rw [this, nhdsWithin_empty]; exact tendsto_bot
      have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
      obtain ⟨k, hk⟩ := er_small (show 0 < ε / 3 by positivity)
      obtain ⟨m, hm⟩ := (h t).2 k
      refine ⟨u '' {s | s < t ∧ (t : ℝ) - er m < s}, image_mem_map ?_, ?_⟩
      · have hO : IsOpen {s : ℝ≥0 | (t : ℝ) - er m < s} := isOpen_lt continuous_const NNReal.continuous_coe
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (by
          show (t : ℝ) - er m < t; linarith [er_pos m])))
      · rintro _ ⟨s, ⟨a, b⟩, rfl⟩ _ ⟨s', ⟨a', b'⟩, rfl⟩
        obtain ⟨n, h1, h2, h3⟩ := near_right hR s (NNReal.coe_lt_coe.2 a) k
        obtain ⟨n', h1', h2', h3'⟩ := near_right hR s' (NNReal.coe_lt_coe.2 a') k
        have h4 := hm n n' (NNReal.coe_lt_coe.1 h2) (b.trans (NNReal.coe_lt_coe.2 h1)) (NNReal.coe_lt_coe.1 h2')
          (b'.trans (NNReal.coe_lt_coe.2 h1'))
        have e1 := dist_triangle4 (u s) (u (rationalTime n)) (u (rationalTime n')) (u s')
        rw [dist_comm (u s) (u (rationalTime n))] at e1
        linarith

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem dist_set {u : X → ℝ≥0 → E} (hu : Measurable fun p : X × ℝ≥0 => u p.1 p.2) {a b : X × ℝ≥0 → ℝ≥0} (ha : Measurable a) (hb : Measurable b) (r : ℝ) :
    MeasurableSet {p : X × ℝ≥0 | dist (u p.1 (a p)) (u p.1 (b p)) ≤ r} := by
  have h1 : Measurable fun p : X × ℝ≥0 => u p.1 (a p) := hu.comp (measurable_fst.prodMk ha)
  have h2 : Measurable fun p : X × ℝ≥0 => u p.1 (b p) := hu.comp (measurable_fst.prodMk hb)
  exact measurableSet_le (h1.dist h2) measurable_const

theorem null_continuous {u : X → ℝ≥0 → E} (hu : Measurable fun p : X × ℝ≥0 => u p.1 p.2) :
    NullMeasurableSet {x | Continuous (u x)} μ := by
  have hE : MeasurableSet {p : X × ℝ≥0 | Ct (u p.1) p.2} := by
    unfold Ct
    refine all_set fun k => ex_set fun m => all_set fun n => ?_
    have h1 : MeasurableSet {p : X × ℝ≥0 | |(rationalTime n : ℝ) - p.2| < er m} :=
      measurableSet_lt (continuous_abs.measurable.comp (measurable_const.sub (measurable_coe_nnreal_real.comp measurable_snd))) measurable_const
    exact h1.imp (dist_set hu measurable_const measurable_snd _)
  have := P106.null_forall μ (E := fun x t => Ct (u x) t) hE
  simpa only [← continuous_iff_rat] using this

theorem null_cadlag [CompleteSpace E] {u : X → ℝ≥0 → E} (hu : Measurable fun p : X × ℝ≥0 => u p.1 p.2) :
    NullMeasurableSet {x | IsCadlag (u x)} μ := by
  have hc : Measurable fun p : X × ℝ≥0 => (p.2 : ℝ) := measurable_coe_nnreal_real.comp measurable_snd
  have g1 : ∀ n, MeasurableSet {p : X × ℝ≥0 | p.2 < rationalTime n} := fun n => measurableSet_lt measurable_snd measurable_const
  have g2 : ∀ n, MeasurableSet {p : X × ℝ≥0 | rationalTime n < p.2} := fun n => measurableSet_lt measurable_const measurable_snd
  have g3 : ∀ n m, MeasurableSet {p : X × ℝ≥0 | (rationalTime n : ℝ) < p.2 + er m} := fun n m => measurableSet_lt measurable_const (hc.add_const _)
  have g4 : ∀ n m, MeasurableSet {p : X × ℝ≥0 | (p.2 : ℝ) - er m < rationalTime n} := fun n m => measurableSet_lt (hc.sub_const _) measurable_const
  have hE : MeasurableSet {p : X × ℝ≥0 | Rt (u p.1) p.2 ∧ Lt (u p.1) p.2} := by
    refine MeasurableSet.inter (s₁ := {p : X × ℝ≥0 | Rt (u p.1) p.2}) (s₂ := {p : X × ℝ≥0 | Lt (u p.1) p.2}) ?_ ?_
    · unfold Rt
      refine all_set fun k => ex_set fun m => all_set fun n => ?_
      exact (g1 n).imp ((g3 n m).imp (dist_set hu measurable_const measurable_snd _))
    · unfold Lt
      refine all_set fun k => ex_set fun m => all_set fun n =>
        all_set fun n' => ?_
      exact (g2 n).imp ((g4 n m).imp ((g2 n').imp ((g4 n' m).imp (dist_set hu measurable_const measurable_const _))))
  have := P106.null_forall μ (E := fun x t => Rt (u x) t ∧ Lt (u x) t) hE
  simpa only [← cadlag_iff_rat] using this
end paths

/-! ### The inverse of a clock -/

/-- The inverse at a real time, from the inverses at rational times. -/
theorem inverse_rat (q : ℝ≥0 → ℝ) (t : ℝ≥0) : sInf {s | (t : ℝ) < q s} =
    (⨅ n, if t < rationalTime n ∧ ∃ s, (rationalTime n : ℝ) < q s then ((sInf {s | (rationalTime n : ℝ) < q s} : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal := by
  by_cases h : ∃ s, (t : ℝ) < q s
  · refine (ENNReal.toNNReal_coe _).symm.trans (congrArg ENNReal.toNNReal ?_)
    refine le_antisymm (le_iInf fun n => ?_) (le_of_forall_gt fun a ha => ?_)
    · split_ifs with hn
      · exact ENNReal.coe_le_coe.2 (csInf_le_csInf (OrderBot.bddBelow _) hn.2 fun s hs =>
          lt_trans (NNReal.coe_lt_coe.2 hn.1) hs)
      · exact le_top
    · obtain ⟨c, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
      obtain ⟨s, hs, hsc⟩ := (csInf_lt_iff (OrderBot.bddBelow _) h).1 (ENNReal.coe_lt_coe.1 h1)
      obtain ⟨n, h3, h4⟩ := rat_btw t.2 hs
      refine (iInf_le _ n).trans_lt ?_
      rw [ite_eq_left ⟨NNReal.coe_lt_coe.1 h3, s, h4⟩]
      have h5 : sInf {s | (rationalTime n : ℝ) < q s} ≤ s := csInf_le (OrderBot.bddBelow _) h4
      exact lt_trans (ENNReal.coe_lt_coe.2 (h5.trans_lt hsc)) h2
  · have e : {s | (t : ℝ) < q s} = ∅ := eq_empty_of_forall_notMem fun s hs => h ⟨s, hs⟩
    rw [e, NNReal.sInf_empty]
    have : ∀ n, ¬ (t < rationalTime n ∧ ∃ s, (rationalTime n : ℝ) < q s) := fun n ⟨h1, s, h2⟩ =>
      h ⟨s, lt_trans (NNReal.coe_lt_coe.2 h1) h2⟩
    simp only [this, ite_false, iInf_top, ENNReal.toNNReal_top]

theorem inverse_meas {X : Type*} [MeasurableSpace X] {q : X → ℝ≥0 → ℝ}
    (h1 : ∀ n, Measurable fun x => sInf {s | (rationalTime n : ℝ) < q x s})
    (h2 : ∀ n, MeasurableSet {x | ∃ s, (rationalTime n : ℝ) < q x s}) :
    Measurable fun p : X × ℝ≥0 => sInf {s | (p.2 : ℝ) < q p.1 s} := by
  have e : (fun p : X × ℝ≥0 => sInf {s | (p.2 : ℝ) < q p.1 s}) = fun p => _ := funext fun p => inverse_rat (q p.1) p.2
  rw [e]
  refine (Measurable.iInf fun n => Measurable.ite ?_ ((h1 n).comp measurable_fst).coe_nnreal_ennreal measurable_const).ennreal_toNNReal
  exact (measurableSet_lt measurable_snd measurable_const).inter (measurable_fst (h2 n))

theorem null_sup {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {q : X → ℝ≥0 → ℝ≥0∞} (hq : Measurable fun p : X × ℝ≥0 => q p.1 p.2) :
    AEMeasurable (fun x => ⨆ s, q x s) μ := by
  have h : NullMeasurable (fun x => ⨆ s, q x s) μ := by
    refine @measurable_of_Ioi ℝ≥0∞ (NullMeasurableSpace X μ) _ _ _ _ _ _ _ _ fun c => ?_
    show NullMeasurableSet ((fun x => ⨆ s, q x s) ⁻¹' Ioi c) μ
    have e : (fun x => ⨆ s, q x s) ⁻¹' Ioi c = {x | ∃ s, c < q x s} := by ext x; exact lt_iSup_iff (a := c) (f := q x)
    rw [e]
    exact P106.null_exists μ (E := fun x s => c < q x s) (measurableSet_lt measurable_const hq)
  exact h.aemeasurable

/-! ### Passing to a set of full measure -/

variable {X : Type} [MeasurableSpace X]

theorem good_set {Z : Type*} [MeasurableSpace Z] (μ : Measure X) {A : ℕ → Set X} (hA : ∀ i, NullMeasurableSet (A i) μ) {f : ℕ → X → Z} (hf : ∀ i, AEMeasurable (f i) μ) :
    ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧ (∀ i, MeasurableSet {x : S | x.1 ∈ A i}) ∧ ∀ i, Measurable fun x : S => f i x := by
  have h1 : ∀ i, ∃ T, MeasurableSet T ∧ ∀ᵐ x ∂μ, (x ∈ A i ↔ x ∈ T) := fun i => by
    obtain ⟨T, hT, e⟩ := hA i
    exact ⟨T, hT, e.mono fun x hx => iff_of_eq hx⟩
  choose T mT eT using h1
  have h2 : ∀ᵐ x ∂μ, (∀ i, x ∈ A i ↔ x ∈ T i) ∧ ∀ i, f i x = (hf i).mk _ x :=
    (ae_all_iff.2 eT).and (ae_all_iff.2 fun i => (hf i).ae_eq_mk)
  obtain ⟨S, h0, mS, h⟩ := h2.exists_measurable_mem
  refine ⟨S, mS, h0, fun i => ?_, fun i => ?_⟩
  · have e : {x : S | x.1 ∈ A i} = Subtype.val ⁻¹' T i := by ext x; exact (h x x.2).1 i
    rw [e]; exact measurable_subtype_coe (mT i)
  · have e : (fun x : S => f i x) = fun x : S => (hf i).mk _ x := funext fun x => (h x x.2).2 i
    rw [e]; exact (hf i).measurable_mk.comp measurable_subtype_coe

theorem ae_from {Z : Type*} [MeasurableSpace Z] {μ : Measure X} {S : Set X} (mS : MeasurableSet S) (h0 : μ Sᶜ = 0) {F : X → Z}
    (h : AEMeasurable (fun x : S => F x) (μ.comap ((↑) : S → X))) : AEMeasurable F μ := by
  have h1 := (MeasurableEmbedding.subtype_coe mS).aemeasurable_map_iff.2 h
  rwa [map_comap_subtype_coe mS, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h0)] at h1

theorem finite_sub {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} (mS : MeasurableSet S) : IsFiniteMeasure (μ.comap ((↑) : S → X)) :=
  ⟨by rw [comap_subtype_coe_apply mS]; exact measure_lt_top _ _⟩

end CriticalFK.P463
