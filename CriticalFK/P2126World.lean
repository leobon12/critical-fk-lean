import CriticalFK.P2126Law
import CriticalFK.P2126Product
import CriticalFK.P962Node

/-! P2126: `P1192.PoolLaw` from the limit law of the free labels and the coin of the central loop. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}
  {bound : ℕ} {s : ChartScales}

/-- Names of the free labels of living pools. -/
abbrev Name (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales) : Type :=
  {e : S12.Address × ℕ // PoolLives p c bound s e.1 ∧ (e.1,e.2+1) ∉ c.key.marks}

/-- All labels and coins, from the free labels and the central coin. -/
def fill (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales) (place : S12.Address → ℕ → ℝ) (shape : Option ℕ × ℕ → Option Bool)
    (x : (Name p c bound s → ℝ) × Bool) : World :=
  (fun a k => if h : PoolLives p c bound s a ∧ (a,k+1) ∉ c.key.marks then x.1 ⟨(a,k),h⟩ else if PoolLives p c bound s a then place a k else 0,
    fun k => (shape k).getD x.2)

theorem fill_continuous (place : S12.Address → ℕ → ℝ) (shape : Option ℕ × ℕ → Option Bool) : Continuous (fill p c bound s place shape) := by
  refine (continuous_pi fun a => continuous_pi fun k => ?_).prodMk (continuous_pi fun k => ?_)
  · by_cases h : PoolLives p c bound s a ∧ (a,k+1) ∉ c.key.marks
    · simp only [h, not_false_eq_true, and_self, dite_true]; exact (continuous_apply _).comp continuous_fst
    · simp only [h, dite_false]; exact continuous_const
  · cases shape k with
    | none => exact continuous_snd
    | some v => exact continuous_const

theorem label_range (x : PalmSample) (a : S12.Address) (k : ℕ) : poolLabel x a k ∈ Icc (0:ℝ) 1 := by
  unfold poolLabel labelIn
  cases h : mosaicCaller x a with
  | none => simp
  | some d =>
    simp only [Option.map_some, Option.getD_some, rimPlace]
    cases d.targetAt x.2.1 k with
    | none => simp
    | some t =>
      simp only [Option.map_some, Option.getD_some]
      refine ⟨by positivity,div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
      exact_mod_cast List.idxOf_le_length

def coinIn {k : ℕ} (y : FiniteSample k) (o : Option (FanCaller (ST1.representative y.1.1))) : Bool := (o.map (callerDirection y)).getD false

theorem central_measurable : Measurable centralCoin := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size k) × Seeds → Bool := fun q => centralCoin (tapeAt q.1 t (ST1.cornerMarks _,q.2))
  have hf : Measurable f := measurable_from_prod_countable_right fun M => by
    refine measurable_varying (B := Bool) (f := fun (u : Seeds) (o : Option (Cl (corner M))) => coinIn (k := k) (corner M,u) o) (fun o => ?_)
      (mosaicCaller_measurable (corner M) t [])
    cases o with
    | none => exact measurable_const
    | some d => exact CriticalFK.P962.callerDirection_measurable (corner M) d
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact congrArg (coinIn (sampleAt x.1.1 (x.1.2,x.2))) (mosaicCaller_marks (t := t) (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl [])

theorem sub_mem {A : Type} {q : A → Prop} (S : Finset {a // q a}) (e : S) : e.1.1 ∈ S.map (Function.Embedding.subtype q) :=
  Finset.mem_map_of_mem _ e.2

theorem reindex {A : Type} {q : A → Prop} (S : Finset {a // q a}) (ν : A → Measure ℝ) (hν : ∀ a, IsProbabilityMeasure (ν a)) :
    (Measure.pi fun e : (S.map (Function.Embedding.subtype q) : Finset A) => ν e.1).map
      (fun v (e : S) => v ⟨e.1.1,sub_mem S e⟩) = Measure.pi fun e : S => ν e.1.1 := by
  refine (Measure.pi_eq fun t ht => ?_).symm
  let E : S ≃ (S.map (Function.Embedding.subtype q) : Finset A) := Equiv.ofBijective
    (fun e => ⟨e.1.1,sub_mem S e⟩)
    ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun e : (S.map (Function.Embedding.subtype q) : Finset A) => e.1) h)),fun ⟨a,ha⟩ => by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.1 ha; exact ⟨⟨b,hb⟩,rfl⟩⟩
  refine (Measure.map_apply (measurable_pi_iff.2 fun e : S => measurable_pi_apply (⟨e.1.1,sub_mem S e⟩ : (S.map (Function.Embedding.subtype q) : Finset A))) (.univ_pi ht)).trans ?_
  have h : (fun v (e : S) => v ⟨e.1.1,sub_mem S e⟩) ⁻¹' (univ.pi t) =
      univ.pi fun e : (S.map (Function.Embedding.subtype q) : Finset A) => t (E.symm e) := by
    ext v
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h e
      have := h (E.symm e)
      have e2 : E (E.symm e) = e := E.apply_symm_apply e
      rwa [show (⟨(E.symm e).1.1,_⟩ : (S.map (Function.Embedding.subtype q) : Finset A)) = e from e2] at this
    · intro h e
      have := h (E e)
      rwa [E.symm_apply_apply] at this
  rw [h, Measure.pi_pi, ← E.prod_comp]
  exact Finset.prod_congr rfl fun e _ => by rw [E.symm_apply_apply]; rfl

/-- **The law of all labels and coins.** -/
theorem pool_law (h : IsBlockExtraction p F L) (hcb : ChartCutBorel) {place : S12.Address → ℕ → ℝ} {ν : S12.Address → ℕ → Measure ℝ}
    (hl : LabelLimit p c bound s place ν) {shape : Option ℕ × ℕ → Option Bool}
    (hs : ∀ k, Surely p c bound s fun j z => entryCoin c (p.finite j z.1) (p.scale j) z.2 k = (shape k).getD (centralCoin (p.finite j z.1))) :
    PoolLaw p c bound s ((bigLaw fun e : Name p c bound s => ν e.1.1 e.1.2).map (fill p c bound s place shape)) := by
  let μ : Name p c bound s → Measure ℝ := fun e => ν e.1.1 e.1.2
  have hμ : ∀ e, IsProbabilityMeasure (μ e) := fun e => hl.prob _ _
  have hb : IsProbabilityMeasure (bigLaw μ) := big_prob
  have hf := (fill_continuous (p := p) (c := c) (bound := bound) (s := s) place shape).measurable
  have hp : ∀ j, Measurable (p.finite j) := fun j => (h.1.1.2.1 j).2.1
  have eval : ∀ a k, Measurable fun w : World => w.1 a k := fun a k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply a).comp measurable_fst)
  have efree : ∀ a k (h' : PoolLives p c bound s a ∧ (a,k+1) ∉ c.key.marks) x, (fill p c bound s place shape x).1 a k = x.1 ⟨(a,k),h'⟩ := fun a k h' x => by
    simp only [fill, h', not_false_eq_true, and_self, dite_true]
  have emark : ∀ a k, PoolLives p c bound s a → (a,k+1) ∈ c.key.marks → ∀ x, (fill p c bound s place shape x).1 a k = place a k := fun a k h1 h2 x => by
    simp only [fill, h1, h2, not_true_eq_false, and_false, dite_false, ite_true]
  have noatom : ∀ (e : Name p c bound s) u, ∀ᵐ x ∂bigLaw μ, x.1 e ≠ u := fun e u =>
    big_ae (μ := μ) (coordinate_ae e (A := fun v => v ≠ u) (measure_eq_zero_iff_ae_notMem.1 (hl.atoms e.1.1 e.1.2 u)))
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hb,fun a ha => ?_,fun a ha k hk u => ?_,fun κ hκ f => ?_⟩
  · -- different and dense
    have h1 : ∀ᵐ x ∂bigLaw μ, ∀ k l, k ≠ l → (fill p c bound s place shape x).1 a k ≠ (fill p c bound s place shape x).1 a l := by
      refine ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
      by_cases hkl : k = l
      · exact .of_forall fun x h => absurd hkl h
      by_cases hk : (a,k+1) ∈ c.key.marks <;> by_cases hl' : (a,l+1) ∈ c.key.marks
      · exact .of_forall fun x _ => by
          rw [emark a k ha hk, emark a l ha hl']; exact fun e => hkl (hl.apart a ha k l hk hl' e)
      · filter_upwards [noatom ⟨(a,l),ha,hl'⟩ (place a k)] with x hx _
        rw [emark a k ha hk, efree a l ⟨ha,hl'⟩]; exact hx.symm
      · filter_upwards [noatom ⟨(a,k),ha,hk⟩ (place a l)] with x hx _
        rw [emark a l ha hl', efree a k ⟨ha,hk⟩]; exact hx
      · have hne : (⟨(a,k),ha,hk⟩ : Name p c bound s) ≠ ⟨(a,l),ha,hl'⟩ := fun e => hkl (congrArg (fun e : Name p c bound s => e.1.2) e)
        filter_upwards [big_ae (big_ne (μ := μ) hne fun u => hl.atoms _ _ u)] with x hx _
        rw [efree a k ⟨ha,hk⟩, efree a l ⟨ha,hl'⟩]; exact hx
    have h2 : ∀ᵐ x ∂bigLaw μ, ∀ u v : ℚ, (0:ℝ) ≤ u → (u:ℝ) < v → (v:ℝ) ≤ 1 → ∃ k, (fill p c bound s place shape x).1 a k ∈ Ioo (u:ℝ) v := by
      have hfree : ∀ᶠ k in atTop, (a,k+1) ∉ c.key.marks := by
        have : {k | (a,k+1) ∈ c.key.marks}.Finite := (c.key.marks.finite_toSet.image fun e => e.2 - 1).subset fun k hk => ⟨_,hk,rfl⟩
        exact Nat.cofinite_eq_atTop ▸ this.compl_mem_cofinite
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hfree.and (hl.usual a))
      refine ae_all_iff.2 fun u => ae_all_iff.2 fun v => ?_
      by_cases q : (0:ℝ) ≤ u ∧ (u:ℝ) < v ∧ (v:ℝ) ≤ 1
      swap
      · exact .of_forall fun x h1 h2 h3 => absurd ⟨h1,h2,h3⟩ q
      let k : ℕ → Name p c bound s := fun n => ⟨(a,N+n),ha,(hN _ (Nat.le_add_right _ _)).1⟩
      have hk : Function.Injective k := fun n m e => by
        have := congrArg (fun e : Name p c bound s => e.1.2) e
        simpa [k] using this
      filter_upwards [big_ae (big_hit (μ := μ) hk (fun n => (hN _ (Nat.le_add_right _ _)).2) q.1 q.2.1 q.2.2)] with x ⟨n,hn⟩ _ _ _
      exact ⟨N+n,by rw [efree a _ (k n).2]; exact hn⟩
    -- the set is measurable, by the rational form
    have hset : ∀ᵐ x ∂bigLaw μ, Function.Injective ((fill p c bound s place shape x).1 a) ∧
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ k, (fill p c bound s place shape x).1 a k ∈ Ioo u v := by
      filter_upwards [h1, h2] with x x1 x2
      refine ⟨fun k l e => by_contra fun hne => x1 k l hne e,fun u v h0 huv hv => ?_⟩
      obtain ⟨u',a1,a2⟩ := exists_rat_btwn huv
      obtain ⟨v',a3,a4⟩ := exists_rat_btwn a2
      obtain ⟨k,k1,k2⟩ := x2 u' v' (h0.trans a1.le) a3 (a4.le.trans hv)
      exact ⟨k,a1.trans k1,k2.trans a4⟩
    have hm : MeasurableSet {w : World | Function.Injective (w.1 a) ∧ ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ k, w.1 a k ∈ Ioo u v} := by
      have e : {w : World | Function.Injective (w.1 a) ∧ ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ k, w.1 a k ∈ Ioo u v} =
          (⋂ (k : ℕ) (l : ℕ) (_ : k ≠ l), {w : World | w.1 a k = w.1 a l}ᶜ) ∩
            ⋂ (u : ℚ) (v : ℚ) (_ : (0:ℝ) ≤ u ∧ (u:ℝ) < v ∧ (v:ℝ) ≤ 1), ⋃ k : ℕ, {w : World | w.1 a k ∈ Ioo (u:ℝ) v} := by
        ext w
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_iUnion]
        constructor
        · exact fun ⟨a1,a2⟩ => ⟨fun k l hne e => hne (a1 e),fun u v ⟨q1,q2,q3⟩ => a2 u v q1 q2 q3⟩
        · rintro ⟨a1,a2⟩
          refine ⟨fun k l e => by_contra fun hne => a1 k l hne e,fun u v h0 huv hv => ?_⟩
          obtain ⟨u',b1,b2⟩ := exists_rat_btwn huv
          obtain ⟨v',b3,b4⟩ := exists_rat_btwn b2
          obtain ⟨k,k1,k2⟩ := a2 u' v' ⟨h0.trans b1.le,b3,b4.le.trans hv⟩
          exact ⟨k,b1.trans k1,k2.trans b4⟩
      rw [e]
      refine (MeasurableSet.iInter fun k => .iInter fun l => .iInter fun _ => (measurableSet_eq_fun (eval a k) (eval a l)).compl).inter
        (.iInter fun u => .iInter fun v => .iInter fun _ => .iUnion fun k => eval a k measurableSet_Ioo)
    exact (ae_map_iff hf.aemeasurable hm).2 hset
  · refine (Measure.map_apply hf (eval a k (measurableSet_singleton u))).trans ?_
    have := noatom ⟨(a,k),ha,hk⟩ u
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 this)
    have hx' : (fill p c bound s place shape x).1 a k = u := hx
    rw [efree a k ⟨ha,hk⟩] at hx'
    exact not_not.2 hx'
  · -- the limit along keys
    obtain ⟨N,hN⟩ := given_probability (finite_law h c bound) hκ
    let A := {a | PoolLives p c bound s a}
    let V : ℕ → Ω × MosaicMarks → (Name p c bound s → ℝ) × Bool := fun j z =>
      (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1))
    have hV : ∀ j, Measurable (V j) := fun j => by
      refine (measurable_pi_iff.2 fun e => ?_).prodMk (central_measurable.comp ((hp j).comp measurable_fst))
      exact (measurable_pi_apply e.1.2).comp ((measurable_pi_apply e.1.1).comp (pools_measurable.comp ((hp j).comp measurable_fst)))
    have hlim : ∀ φ : ((Name p c bound s → ℝ) × Bool) →ᵇ ℝ, Tendsto (fun j => ∫ z, φ (V (j+N) z) ∂givenKey p c bound (j+N) (κ (j+N))) atTop
        (𝓝 (∫ x, φ x ∂bigLaw μ)) := by
      refine product_limit (fun e => hl.range _ _) (fun j => hN _ (Nat.le_add_left _ _)) (fun j => hV _) (fun j z e => label_range _ _ _) fun S φ => ?_
      refine (tendsto_add_atTop_iff_nat N (f := fun j => ∫ z, φ (fun e => (V j z).1 e,(V j z).2) ∂givenKey p c bound j (κ j))).2 ?_
      let S' : Finset (S12.Address × ℕ) := S.map (Function.Embedding.subtype _)
      have mem : ∀ e : S, e.1.1 ∈ S' := sub_mem S
      let r : (S' → ℝ) → S → ℝ := fun v e => v ⟨e.1.1,mem e⟩
      have hr : Continuous r := continuous_pi fun e => continuous_apply _
      have h1 := hl.free κ hκ S' (fun e he => by
        obtain ⟨e',-,rfl⟩ := Finset.mem_map.1 he; exact e'.2) (φ.compContinuous ⟨fun y => (r y.1,y.2),(hr.comp continuous_fst).prodMk continuous_snd⟩)
      have h2 : (Measure.pi fun e : S' => ν e.1.1 e.1.2).map r = Measure.pi fun e : S => μ e :=
        reindex S (fun e => ν e.1 e.2) fun e => hl.prob _ _
      have h3 : ((Measure.pi fun e : S' => ν e.1.1 e.1.2).prod fairCoin).map (Prod.map r id) = (Measure.pi fun e : S => μ e).prod fairCoin := by
        have := fair_prob
        have := fun e : S' => hl.prob e.1.1 e.1.2
        rw [← Measure.map_prod_map _ _ hr.measurable measurable_id, Measure.map_id, h2]
      rw [← h3, integral_map (hr.measurable.prodMap measurable_id).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
      exact h1
    let E : (Option ℕ × ℕ) ⊕ ((S12.Address × ℕ) × ℕ) → ℕ → Set (Ω × MosaicMarks) := fun i j => match i with
      | .inl k => {z | ¬ entryCoin c (p.finite j z.1) (p.scale j) z.2 k = (shape k).getD (centralCoin (p.finite j z.1))}
      | .inr (e,n) => if PoolLives p c bound s e.1 ∧ (e.1,e.2+1) ∈ c.key.marks then
          {z | ¬ |poolLabel (p.finite j z.1) e.1 e.2 - place e.1 e.2| < 1 / ((n:ℝ) + 1)} else ∅
    have hE : ∀ i, Tendsto (fun j => givenKey p c bound (j+N) (κ (j+N)) (E i (j+N))) atTop (𝓝 0) := by
      intro i
      refine (tendsto_add_atTop_iff_nat N (f := fun j => givenKey p c bound j (κ j) (E i j))).2 ?_
      rcases i with k | ⟨e,n⟩
      · exact hs k κ hκ
      · by_cases q : PoolLives p c bound s e.1 ∧ (e.1,e.2+1) ∈ c.key.marks
        · simp only [E, q, and_self, ite_true]; exact hl.marked _ q.1 _ q.2 _ (by positivity) κ hκ
        · simp only [E, q, ite_false, measure_empty]; exact tendsto_const_nhds
    refine (tendsto_add_atTop_iff_nat N).1 (law_of_readings (ν := fun j => givenKey p c bound (j+N) (κ (j+N))) (fun j => hN _ (Nat.le_add_left _ _))
      (W := fun j => V (j+N)) (fun j => hV _) hb hlim
      (H := fun j z => World.only A (world c (p.finite (j+N) z.1) (p.scale (j+N)) z.2))
      (fun j => (only_measurable A).comp (sample_world hp hcb _)) hf (.of_forall fun x => (fill_continuous place shape).continuousAt)
      (E := fun n j => ⋃ i ∈ (Encodable.decode n : Option ((Option ℕ × ℕ) ⊕ ((S12.Address × ℕ) × ℕ))), E i (j+N)) (fun n => ?_)
      (.of_forall fun x l l1 l2 l3 => ?_) f)
    · cases Encodable.decode (α := (Option ℕ × ℕ) ⊕ ((S12.Address × ℕ) × ℕ)) n with
      | none => simp
      | some i => simpa using hE i
    have out : ∀ i, ∀ᶠ e in l, e.2 ∉ E i (e.1+N) := fun i => by
      filter_upwards [l3 (Encodable.encode i)] with e he hc
      exact he (mem_iUnion₂.2 ⟨i,by rw [Encodable.encodek]; rfl,hc⟩)
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun k => ?_) (tendsto_pi_nhds.2 fun k => ?_)
    · change Tendsto _ l (𝓝 ((fill p c bound s place shape x).1 a k))
      by_cases ha : PoolLives p c bound s a
      swap
      · have h1 : (fill p c bound s place shape x).1 a k = 0 := by simp only [fill, ha, false_and, dite_false, ite_false]
        rw [h1]
        refine tendsto_const_nhds.congr fun e => ?_
        have : a ∉ A := ha
        simp only [this, ite_false]
      have haA : a ∈ A := ha
      by_cases hk : (a,k+1) ∈ c.key.marks
      · rw [emark a k ha hk]
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
        filter_upwards [out (.inr ((a,k),n))] with e he
        simp only [E, ha, hk, and_self, ite_true, mem_ofPred_eq, not_not] at he
        simp only [World.only, haA, ite_true, Real.dist_eq]
        exact he.trans hn
      · rw [efree a k ⟨ha,hk⟩]
        refine (tendsto_pi_nhds.1 ((continuous_fst.tendsto x).comp l2) ⟨(a,k),ha,hk⟩).congr fun e => ?_
        simp only [World.only, haA, ite_true]
        rfl
    · have h2 : Tendsto (fun e : ℕ × (Ω × MosaicMarks) => (shape k).getD (centralCoin (p.finite (e.1+N) e.2.1))) l (𝓝 ((shape k).getD x.2)) := by
        cases shape k with
        | none => exact (continuous_snd.tendsto x).comp l2
        | some v => exact tendsto_const_nhds
      refine h2.congr' ?_
      filter_upwards [out (.inl k)] with e he
      exact (not_not.1 he).symm

#print axioms pool_law
end CriticalFK.P2126
