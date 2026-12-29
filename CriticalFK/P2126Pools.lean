import CriticalFK.P2126Free

/-! P2126: `P1192.PoolLaw` from the limit law of the free labels, which are not independent; only the absolute continuity to independent uniform
labels is used (`FreeLimit.ac`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}
  {bound : ℕ} {s : ChartScales}

/-- A property of the law on finitely many coordinates is enough, also without independence. -/
theorem law_limit {ι : Type} [Countable ι] {Λ : Measure ((ι → ℝ) × Bool)} [IsProbabilityMeasure Λ] (h01' : ∀ᵐ x ∂Λ, ∀ e, x.1 e ∈ Icc (0:ℝ) 1)
    {Z : Type*} [MeasurableSpace Z] {ν : ℕ → Measure Z} (hν : ∀ j, IsProbabilityMeasure (ν j))
    {W : ℕ → Z → (ι → ℝ) × Bool} (hW : ∀ j, Measurable (W j)) (h01 : ∀ j z e, (W j z).1 e ∈ Icc (0:ℝ) 1)
    (h : ∀ (S : Finset ι) (f : ((S → ℝ) × Bool) →ᵇ ℝ), Tendsto (fun j => ∫ z, f (fun e => (W j z).1 e,(W j z).2) ∂ν j) atTop
      (𝓝 (∫ x, f (fun e => x.1 e,x.2) ∂Λ))) (f : ((ι → ℝ) × Bool) →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, f (W j z) ∂ν j) atTop (𝓝 (∫ x, f x ∂Λ)) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨S,hS⟩ := finite_coordinates f (show 0 < δ / 4 by linarith)
  let ext : (S → ℝ) × Bool → (ι → ℝ) × Bool := fun y => (fun e => if he : e ∈ S then y.1 ⟨e,he⟩ else 0,y.2)
  have hext : Continuous ext := by
    refine (continuous_pi fun e => ?_).prodMk continuous_snd
    by_cases he : e ∈ S
    · simp only [he, dite_true]; exact (continuous_apply _).comp continuous_fst
    · simp only [he, dite_false]; exact continuous_const
  let φ : ((S → ℝ) × Bool) →ᵇ ℝ := f.compContinuous ⟨ext,hext⟩
  have hφ : ∀ x : (ι → ℝ) × Bool, φ (fun e => x.1 e,x.2) = f (cutOff S x) := fun x => by
    refine congrArg f (Prod.ext (funext fun e => ?_) rfl)
    by_cases he : e ∈ S <;> simp [ext, cutOff, he]
  have a2 := cutOff_near f hS Λ measurable_id h01'
  filter_upwards [Metric.tendsto_nhds.1 (h S φ) (δ / 4) (by linarith)] with j hj
  have := hν j
  have a1 := cutOff_near f hS (ν j) (hW j) (.of_forall fun z => h01 j z)
  simp only [hφ, Real.dist_eq] at hj
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at a1 a2
  rw [abs_lt] at hj
  simp only [id] at a2
  constructor <;> linarith

/-- The labels which have a name. -/
def named (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales) (x : (Slot → ℝ) × Bool) : (Name p c bound s → ℝ) × Bool :=
  (fun e => x.1 e.1,x.2)

theorem named_measurable : Measurable (named p c bound s) :=
  (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd

theorem named_ac {Λ : Measure ((Slot → ℝ) × Bool)} (h : Λ ≪ bigLaw fun _ : Slot => seedLaw) :
    Λ.map (named p c bound s) ≪ bigLaw fun _ : Name p c bound s => seedLaw := by
  have := seed_prob
  have hr : Measurable fun (w : Slot → ℝ) (e : Name p c bound s) => w e.1 := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have e : (bigLaw fun _ : Slot => seedLaw).map (named p c bound s) = bigLaw fun _ : Name p c bound s => seedLaw := by
    have e2 : (Measure.infinitePi fun _ : Slot => seedLaw).map (fun w (e : Name p c bound s) => w e.1) = Measure.infinitePi fun _ => seedLaw := by
      refine Measure.eq_infinitePi _ fun S t ht => ?_
      rw [Measure.map_apply hr (MeasurableSet.pi S.countable_toSet fun i _ => ht i)]
      have e3 : (fun (w : Slot → ℝ) (e : Name p c bound s) => w e.1) ⁻¹' (Set.pi S t) =
          Set.pi (S.map (Function.Embedding.subtype _) : Finset Slot) fun e => if h : PoolLives p c bound s e.1 ∧ (e.1,e.2+1) ∉ c.key.marks then t ⟨e,h⟩ else univ := by
        ext w
        simp only [mem_preimage, Set.mem_pi, Finset.coe_map, mem_image, Finset.mem_coe]
        constructor
        · rintro h _ ⟨e, he, rfl⟩
          rw [Function.Embedding.subtype_apply, dite_eq_left e.2]
          exact h e he
        · intro h e he
          have h1 := h e.1 ⟨e, he, rfl⟩
          rw [dite_eq_left e.2] at h1
          exact h1
      rw [e3, Measure.infinitePi_pi, Finset.prod_map]
      · refine Finset.prod_congr rfl fun e _ => ?_
        rw [Function.Embedding.subtype_apply, dite_eq_left e.2]
      · intro e _
        split_ifs
        · exact ht _
        · exact .univ
    have hid : named p c bound s = Prod.map (fun w (e : Name p c bound s) => w e.1) id := rfl
    have := fair_prob
    rw [bigLaw, bigLaw, hid, ← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id, e2]
  rw [← e]
  exact h.map named_measurable

theorem named_range {Λ : Measure ((Slot → ℝ) × Bool)} (h : Λ ≪ bigLaw fun _ : Slot => seedLaw) :
    ∀ᵐ x ∂Λ.map (named p c bound s), ∀ e, x.1 e ∈ Icc (0:ℝ) 1 := by
  have := seed_prob
  refine (named_ac h).ae_le (big_ae (A := fun w => ∀ e, w e ∈ Icc (0:ℝ) 1) (ae_all_iff.2 fun e => coordinate_ae (μ := fun _ => seedLaw) e (A := fun u => u ∈ Icc (0:ℝ) 1) ?_))
  exact (ae_restrict_mem measurableSet_Ico).mono fun u hu => ⟨hu.1,hu.2.le⟩

/-- **The law of all labels and coins.** -/
theorem free_pool_law (h : IsBlockExtraction p F L) (hcb : ChartCutBorel) {place : S12.Address → ℕ → ℝ} {Λ : Measure ((Slot → ℝ) × Bool)}
    (hl : FreeLimit p c bound s place Λ) {shape : Option ℕ × ℕ → Option Bool}
    (hs : ∀ k, Surely p c bound s fun j z => entryCoin c (p.finite j z.1) (p.scale j) z.2 k = (shape k).getD (centralCoin (p.finite j z.1))) :
    PoolLaw p c bound s ((Λ.map (named p c bound s)).map (fill p c bound s place shape)) := by
  let μ : Name p c bound s → Measure ℝ := fun _ => seedLaw
  have hs0 := seed_prob
  have hμ : ∀ e, IsProbabilityMeasure (μ e) := fun e => hs0
  have hatom : ∀ u, seedLaw {u} = 0 := fun u => Measure.restrict_le_self.absolutelyContinuous (by simp)
  have hΛ := hl.prob
  have hb : IsProbabilityMeasure (Λ.map (named p c bound s)) := (Measure.isProbabilityMeasure_map_iff named_measurable.aemeasurable).2 hΛ
  have hac : Λ.map (named p c bound s) ≪ bigLaw μ := named_ac hl.ac
  have hf := (fill_continuous (p := p) (c := c) (bound := bound) (s := s) place shape).measurable
  have hp : ∀ j, Measurable (p.finite j) := fun j => (h.1.1.2.1 j).2.1
  have eval : ∀ a k, Measurable fun w : World => w.1 a k := fun a k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply a).comp measurable_fst)
  have efree : ∀ a k (h' : PoolLives p c bound s a ∧ (a,k+1) ∉ c.key.marks) x, (fill p c bound s place shape x).1 a k = x.1 ⟨(a,k),h'⟩ := fun a k h' x => by
    simp only [fill, h', not_false_eq_true, and_self, dite_true]
  have emark : ∀ a k, PoolLives p c bound s a → (a,k+1) ∈ c.key.marks → ∀ x, (fill p c bound s place shape x).1 a k = place a k := fun a k h1 h2 x => by
    simp only [fill, h1, h2, not_true_eq_false, and_false, dite_false, ite_true]
  have noatom : ∀ (e : Name p c bound s) u, ∀ᵐ x ∂bigLaw μ, x.1 e ≠ u := fun e u =>
    big_ae (μ := μ) (coordinate_ae e (A := fun v => v ≠ u) (measure_eq_zero_iff_ae_notMem.1 (hatom u)))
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
        filter_upwards [big_ae (big_ne (μ := μ) hne fun u => hatom u)] with x hx _
        rw [efree a k ⟨ha,hk⟩, efree a l ⟨ha,hl'⟩]; exact hx
    have h2 : ∀ᵐ x ∂bigLaw μ, ∀ u v : ℚ, (0:ℝ) ≤ u → (u:ℝ) < v → (v:ℝ) ≤ 1 → ∃ k, (fill p c bound s place shape x).1 a k ∈ Ioo (u:ℝ) v := by
      have hfree : ∀ᶠ k in atTop, (a,k+1) ∉ c.key.marks := by
        have : {k | (a,k+1) ∈ c.key.marks}.Finite := (c.key.marks.finite_toSet.image fun e => e.2 - 1).subset fun k hk => ⟨_,hk,rfl⟩
        exact Nat.cofinite_eq_atTop ▸ this.compl_mem_cofinite
      obtain ⟨N,hN⟩ := eventually_atTop.1 hfree
      refine ae_all_iff.2 fun u => ae_all_iff.2 fun v => ?_
      by_cases q : (0:ℝ) ≤ u ∧ (u:ℝ) < v ∧ (v:ℝ) ≤ 1
      swap
      · exact .of_forall fun x h1 h2 h3 => absurd ⟨h1,h2,h3⟩ q
      let k : ℕ → Name p c bound s := fun n => ⟨(a,N+n),ha,hN _ (Nat.le_add_right _ _)⟩
      have hk : Function.Injective k := fun n m e => by
        have := congrArg (fun e : Name p c bound s => e.1.2) e
        simpa [k] using this
      filter_upwards [big_ae (big_hit (μ := μ) hk (fun n => rfl) q.1 q.2.1 q.2.2)] with x ⟨n,hn⟩ _ _ _
      exact ⟨N+n,by rw [efree a _ (k n).2]; exact hn⟩
    -- the set is measurable, by the rational form
    have hset : ∀ᵐ x ∂Λ.map (named p c bound s), Function.Injective ((fill p c bound s place shape x).1 a) ∧
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ k, (fill p c bound s place shape x).1 a k ∈ Ioo u v := by
      filter_upwards [hac.ae_le h1, hac.ae_le h2] with x x1 x2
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
    have := hac.ae_le (noatom ⟨(a,k),ha,hk⟩ u)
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
        (𝓝 (∫ x, φ x ∂Λ.map (named p c bound s))) := by
      refine law_limit (named_range hl.ac) (fun j => hN _ (Nat.le_add_left _ _)) (fun j => hV _) (fun j z e => label_range _ _ _) fun S φ => ?_
      refine (tendsto_add_atTop_iff_nat N (f := fun j => ∫ z, φ (fun e => (V j z).1 e,(V j z).2) ∂givenKey p c bound j (κ j))).2 ?_
      let S' : Finset (S12.Address × ℕ) := S.map (Function.Embedding.subtype _)
      have mem : ∀ e : S, e.1.1 ∈ S' := sub_mem S
      let r : (S' → ℝ) → S → ℝ := fun v e => v ⟨e.1.1,mem e⟩
      have hr : Continuous r := continuous_pi fun e => continuous_apply _
      have h1 := hl.free κ hκ S' (fun e he => by
        obtain ⟨e',-,rfl⟩ := Finset.mem_map.1 he; exact e'.2) (φ.compContinuous ⟨fun y => (r y.1,y.2),(hr.comp continuous_fst).prodMk continuous_snd⟩)
      have hm : Measurable fun x : (Name p c bound s → ℝ) × Bool => φ (fun e : S => x.1 e.1,x.2) :=
        φ.continuous.measurable.comp ((measurable_pi_iff.2 fun e => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
      rw [integral_map named_measurable.aemeasurable hm.aestronglyMeasurable]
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

end CriticalFK.P2126
#print axioms CriticalFK.P2126.free_pool_law
