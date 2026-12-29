import CriticalFK.P539Correct
import CriticalFK.P192Push

/-! P539: from one coupling to all offsets. The variables are redrawn given a reading of the limit; a shift of the
limit gives the other offsets, and each stage is corrected to its exact law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P539

/-- What is known in one coupling: the limit `limit`, its reading, the event `A`, the variables `var n`, and for each
offset the laws with densities `dens i n`, which converge in mean to a function `weight i` of the reading on `A`. -/
structure Input (ι : Type) (Ω Q Z R : Type) [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace Z]
    [MeasurableSpace R] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  limit : Ω → Q
  limit_meas : Measurable limit
  read : Q → R
  read_meas : Measurable read
  var : ℕ → Ω → Z
  var_meas : ∀ n, Measurable (var n)
  A : Set Ω
  A_meas : MeasurableSet A
  A_pos : law A ≠ 0
  target : ι → ℕ → Measure Z
  dens : ι → ℕ → Ω → ℝ≥0∞
  dens_meas : ∀ i n, Measurable (dens i n)
  dens_one : ∀ i n, ∫⁻ ω, dens i n ω ∂law = 1
  target_eq : ∀ i n, target i n = (law.withDensity (dens i n)).map (var n)
  weight : ι → R → ℝ≥0∞
  weight_meas : ∀ i, Measurable (weight i)
  weight_one : ∀ i, ∫⁻ ω in A, weight i (read (limit ω)) ∂law = 1
  weight_lim : ∀ i, Tendsto (fun n => ∫⁻ ω, (A.indicator (fun ω => weight i (read (limit ω))) ω - dens i n ω) ∂law)
    atTop (𝓝 0)
  zero : ι
  shift : ι → Q ≃ᵐ Q
  shift_zero : ∀ q, shift zero q = q
  shift_law : ∀ i, ((law.restrict A).withDensity (fun ω => weight i (read (limit ω)))).map (fun ω => read (limit ω)) =
    (law A)⁻¹ • (law.restrict A).map (fun ω => read (shift i (limit ω)))
  shift_ac : ∀ i, (((law A)⁻¹ • law.restrict A).map limit).map (shift i) ≪ ((law A)⁻¹ • law.restrict A).map limit ∧
    ((law A)⁻¹ • law.restrict A).map limit ≪ (((law A)⁻¹ • law.restrict A).map limit).map (shift i)

variable {ι Ω Q Z R : Type} [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace Z] [MeasurableSpace R]

/-- The law of the limit given the event. -/
def Input.limitLaw (x : Input ι Ω Q Z R) : Measure Q := ((x.law x.A)⁻¹ • x.law.restrict x.A).map x.limit

theorem Input.limitLaw_prob (x : Input ι Ω Q Z R) : IsProbabilityMeasure x.limitLaw := by
  have := x.prob
  refine ⟨?_⟩
  rw [Input.limitLaw, Measure.map_apply x.limit_meas MeasurableSet.univ, preimage_univ, Measure.smul_apply,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
    ENNReal.inv_mul_cancel x.A_pos (measure_ne_top _ _)]

/-- One subsequence for countably many null sequences. -/
theorem fast_subsequence [Countable ι] (ε : ι → ℕ → ℝ≥0∞) (h1 : ∀ i n, ε i n ≤ 1)
    (h : ∀ i, Tendsto (ε i) atTop (𝓝 0)) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∑' k, ε i (s k) ≠ ∞ := by
  have := Encodable.ofCountable ι
  obtain ⟨s, hs, hsε⟩ := extraction_forall_of_eventually (P := fun k n =>
      ∀ i : ι, Encodable.encode i ≤ k → ε i n ≤ (2⁻¹ : ℝ≥0∞) ^ k) fun k => by
    have hfin : {i : ι | Encodable.encode i ≤ k}.Finite :=
      (finite_Iic k).preimage Encodable.encode_injective.injOn
    refine (hfin.eventually_all).2 fun i _ => ?_
    exact (h i).eventually_le_const (ENNReal.pow_pos (by simp) k)
  refine ⟨s, hs, fun i => ?_⟩
  let b : ℕ → ℝ≥0∞ := fun k => (if k ∈ Finset.range (Encodable.encode i) then 1 else 0) + (2⁻¹ : ℝ≥0∞) ^ k
  refine ne_top_of_le_ne_top (b := ∑' k, b k) ?_ (ENNReal.tsum_le_tsum fun k => ?_)
  · rw [ENNReal.tsum_add, ENNReal.tsum_geometric, tsum_eq_sum (s := Finset.range (Encodable.encode i))
      (fun k hk => ite_eq_right hk)]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => by split_ifs; all_goals simp, by simp⟩
  · by_cases hk : k < Encodable.encode i
    · exact (h1 i _).trans (by simp [b, hk])
    · exact (hsε k i (not_lt.1 hk)).trans (by simp [b])

variable [StandardBorelSpace Ω] [StandardBorelSpace Q] [StandardBorelSpace Z] [StandardBorelSpace R]

/-- The density of offset `i` on the first space. -/
def Input.full (x : Input ι Ω Q Z R) (i : ι) : Ω → ℝ≥0∞ :=
  x.A.indicator fun ω => x.weight i (x.read (x.limit ω))

omit [StandardBorelSpace Ω] [StandardBorelSpace Q] [StandardBorelSpace Z] [StandardBorelSpace R] in
theorem Input.full_meas (x : Input ι Ω Q Z R) (i : ι) : Measurable (x.full i) :=
  ((x.weight_meas i).comp (x.read_meas.comp x.limit_meas)).indicator x.A_meas

omit [StandardBorelSpace Ω] [StandardBorelSpace Q] [StandardBorelSpace Z] [StandardBorelSpace R] in
theorem Input.full_one (x : Input ι Ω Q Z R) (i : ι) : ∫⁻ ω, x.full i ω ∂x.law = 1 := by
  rw [Input.full, lintegral_indicator x.A_meas, x.weight_one]

omit [StandardBorelSpace Ω] [StandardBorelSpace Q] [StandardBorelSpace Z] [StandardBorelSpace R] in
theorem Input.full_eq (x : Input ι Ω Q Z R) (i : ι) : x.law.withDensity (x.full i) =
    (x.law.restrict x.A).withDensity (fun ω => x.weight i (x.read (x.limit ω))) :=
  withDensity_indicator x.A_meas _

omit [StandardBorelSpace Ω] [StandardBorelSpace Q] [StandardBorelSpace R] in
/-- The redrawn sequence, together with its reading, has at every offset the law of the first space with the
density of this offset. -/
theorem Input.redraw (x : Input ι Ω Q Z R) : ∃ F : R → I → ℕ → Z, Measurable (Function.uncurry F) ∧
    ∀ i, (x.limitLaw.prod (volume : Measure I)).map
        (fun z => (F (x.read (x.shift i z.1)) z.2,x.read (x.shift i z.1))) =
      (x.law.withDensity (x.full i)).map (fun ω => ((fun n => x.var n ω),x.read (x.limit ω))) := by
  have := x.prob
  have hlp := x.limitLaw_prob
  set C : Measure Ω := (x.law x.A)⁻¹ • x.law.restrict x.A with hC
  have hrl : Measurable fun ω => x.read (x.limit ω) := x.read_meas.comp x.limit_meas
  have hV : Measurable fun ω => ((fun n => x.var n ω),x.read (x.limit ω)) :=
    (Measurable.of_eval x.var_meas).prodMk hrl
  let J : Measure ((ℕ → Z) × R) := C.map fun ω => ((fun n => x.var n ω),x.read (x.limit ω))
  have hJ2 : J.map Prod.snd = C.map fun ω => x.read (x.limit ω) := by
    rw [Measure.map_map measurable_snd hV]; rfl
  have hCp : IsProbabilityMeasure C := ⟨by
    rw [hC, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel x.A_pos (measure_ne_top _ _)]⟩
  have hJ : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  obtain ⟨F, hF, hFJ⟩ := P191.noise (Q := J)
  rw [hJ2] at hFJ
  refine ⟨F, hF, fun i => ?_⟩
  have hF' : Measurable (fun z : R × I => (F z.1 z.2,z.1)) := hF.prodMk measurable_fst
  have hsh : Measurable fun q => x.read (x.shift i q) := x.read_meas.comp (x.shift i).measurable
  -- the law of the shifted reading has a density
  let w : R → ℝ≥0∞ := fun r => x.law x.A * x.weight i r
  have hw : Measurable w := measurable_const.mul (x.weight_meas i)
  have hCw : C.withDensity (fun ω => w (x.read (x.limit ω))) = x.law.withDensity (x.full i) := by
    rw [x.full_eq, hC, withDensity_smul_measure]
    have e : (fun ω => w (x.read (x.limit ω))) = x.law x.A • fun ω => x.weight i (x.read (x.limit ω)) := rfl
    rw [e, withDensity_smul (f := fun ω => x.weight i (x.read (x.limit ω))) _ ((x.weight_meas i).comp hrl), smul_smul,
      ENNReal.inv_mul_cancel x.A_pos (measure_ne_top _ _), one_smul]
  have h1 : x.limitLaw.map (fun q => x.read (x.shift i q)) =
      (C.map fun ω => x.read (x.limit ω)).withDensity w := by
    rw [withDensity_map_eq hrl hw, hCw, x.full_eq, x.shift_law, Input.limitLaw, Measure.map_map hsh x.limit_meas,
      Measure.map_smul]
    · rfl
    · exact (hsh.comp x.limit_meas).aemeasurable
  have h2 : (x.limitLaw.prod (volume : Measure I)).map (fun z => (x.read (x.shift i z.1),z.2)) =
      ((C.map fun ω => x.read (x.limit ω)).prod volume).withDensity (fun z => w z.1) := by
    have e : (fun z : Q × I => (x.read (x.shift i z.1),z.2)) = Prod.map (fun q => x.read (x.shift i q)) id := rfl
    have : IsProbabilityMeasure (C.map fun ω => x.read (x.limit ω)) :=
      (Measure.isProbabilityMeasure_map_iff hrl.aemeasurable).2 inferInstance
    rw [e, ← Measure.map_prod_map _ _ hsh measurable_id, Measure.map_id, h1, prod_withDensity_left hw]
  have h3 : (fun z : Q × I => (F (x.read (x.shift i z.1)) z.2,x.read (x.shift i z.1))) =
      (fun z : R × I => (F z.1 z.2,z.1)) ∘ fun z => (x.read (x.shift i z.1),z.2) := rfl
  have h4 : Measurable fun z : Q × I => (x.read (x.shift i z.1),z.2) := (hsh.comp measurable_fst).prodMk measurable_snd
  rw [h3, ← Measure.map_map hF' h4, h2,
    ← withDensity_map_eq hF' (g := fun v => w v.2) (hw.comp measurable_snd), hFJ,
    withDensity_map_eq hV (g := fun v => w v.2) (hw.comp measurable_snd), hCw]

theorem Input.build [Countable ι] (x : Input ι Ω Q Z R) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (μ : Measure Ω') (q : Ω' → Q)
      (X : ι → ℕ → Ω' → Z) (τ : ι → Ω' ≃ᵐ Ω') (s : ℕ → ℕ),
      StrictMono s ∧ IsProbabilityMeasure μ ∧ Measurable q ∧ μ.map q = x.limitLaw ∧
      (∀ i n, Measurable (X i n) ∧ μ.map (X i n) = x.target i (s n)) ∧
      (∀ i, μ.map (τ i) ≪ μ ∧ μ ≪ μ.map (τ i)) ∧
      (∀ i ω, q (τ i ω) = x.shift i (q ω)) ∧
      (∀ i, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X x.zero n (τ i ω) = X i n ω) ∧
      ∀ G : Set Ω, (∀ᵐ ω ∂x.law, ω ∈ G) → ∀ᵐ ω ∂μ, ∀ i, ∃ ω₁ ∈ G, ω₁ ∈ x.A ∧
        x.read (x.shift i (q ω)) = x.read (x.limit ω₁) ∧ ∀ᶠ n in atTop, X i n ω = x.var (s n) ω₁ := by
  have := x.prob
  have hlp := x.limitLaw_prob
  obtain ⟨F, hF, hFl⟩ := x.redraw
  have hfull (i) : IsProbabilityMeasure (x.law.withDensity (x.full i)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, x.full_one]⟩
  obtain ⟨s, hs, hsum⟩ := fast_subsequence (fun i n => ∫⁻ ω, (x.full i ω - x.dens i n ω) ∂x.law)
    (fun i n => (lintegral_mono fun ω => tsub_le_self).trans (x.full_one i).le) x.weight_lim
  choose T hT hTl hTe using fun i n => correction (P := x.law) (x.var_meas (s n)) (x.full_meas i)
    (x.dens_meas i (s n)) (x.full_one i) (x.dens_one i (s n))
  let V : Measure (ι × ℕ → I) := Measure.infinitePi fun _ => volume
  let μ : Measure ((Q × I) × (ι × ℕ → I)) := (x.limitLaw.prod volume).prod V
  let Y : ι → ℕ → (Q × I) × (ι × ℕ → I) → Z := fun i n ω => F (x.read (x.shift i ω.1.1)) ω.1.2 (s n)
  have hsh (i) : Measurable fun q => x.read (x.shift i q) := x.read_meas.comp (x.shift i).measurable
  have hR (i) : Measurable fun z : Q × I => (F (x.read (x.shift i z.1)) z.2,x.read (x.shift i z.1)) :=
    (hF.comp ((((hsh i).comp measurable_fst)).prodMk measurable_snd)).prodMk ((hsh i).comp measurable_fst)
  have hY (i n) : Measurable (Y i n) :=
    ((measurable_pi_apply (s n)).comp (measurable_fst.comp (hR i))).comp measurable_fst
  let X : ι → ℕ → (Q × I) × (ι × ℕ → I) → Z := fun i n ω => T i n (Y i n ω) (ω.2 (i,n))
  have hYv (i n) : Measurable fun ω : (Q × I) × (ι × ℕ → I) => (Y i n ω,ω.2 (i,n)) :=
    (hY i n).prodMk ((measurable_pi_apply (i,n)).comp measurable_snd)
  have hX (i n) : Measurable (X i n) := (hT i n).comp (hYv i n)
  have hjoint (i n) : μ.map (fun ω => (Y i n ω,ω.2 (i,n))) =
      ((x.law.withDensity (x.full i)).map (x.var (s n))).prod volume := by
    have e : (fun ω : (Q × I) × (ι × ℕ → I) => (Y i n ω,ω.2 (i,n))) =
      Prod.map (fun z : Q × I => F (x.read (x.shift i z.1)) z.2 (s n)) (fun v : ι × ℕ → I => v (i,n)) := rfl
    have h1 : Measurable fun z : Q × I => F (x.read (x.shift i z.1)) z.2 (s n) :=
      (measurable_pi_apply (s n)).comp (measurable_fst.comp (hR i))
    rw [e, ← Measure.map_prod_map _ _ h1 (measurable_pi_apply _), Measure.infinitePi_map_eval]
    congr 1
    have h2 := congrArg (Measure.map fun v : (ℕ → Z) × R => v.1 (s n)) (hFl i)
    have h3 : Measurable fun v : (ℕ → Z) × R => v.1 (s n) := (measurable_pi_apply (s n)).comp measurable_fst
    have h4 : Measurable fun ω => ((fun n => x.var n ω),x.read (x.limit ω)) :=
      (Measurable.of_eval x.var_meas).prodMk (x.read_meas.comp x.limit_meas)
    rw [Measure.map_map h3 (hR i), Measure.map_map h3 h4] at h2
    exact h2
  have hlaw (i n) : μ.map (X i n) = x.target i (s n) := by
    rw [x.target_eq, ← hTl i n, ← hjoint i n, Measure.map_map (hT i n) (hYv i n)]
    rfl
  have hev (i) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X i n ω = Y i n ω := by
    have hbad (n) : μ {ω | X i n ω ≠ Y i n ω} ≤ ∫⁻ ω, (x.full i ω - x.dens i (s n) ω) ∂x.law := by
      refine le_trans (le_of_eq ?_) (hTe i n)
      have h1 : MeasurableSet {z : Z × I | T i n z.1 z.2 ≠ z.1} :=
        (measurableSet_eq_fun (hT i n) measurable_fst).compl
      rw [← hjoint i n, Measure.map_apply (hYv i n) h1]
      rfl
    have h1 : ∑' n, μ {ω | X i n ω ≠ Y i n ω} ≠ ∞ := ne_top_of_le_ne_top (hsum i) (ENNReal.tsum_le_tsum hbad)
    filter_upwards [ae_eventually_notMem h1] with ω hω
    filter_upwards [hω] with n hn
    simpa using hn
  let τ : ι → ((Q × I) × (ι × ℕ → I)) ≃ᵐ ((Q × I) × (ι × ℕ → I)) := fun i =>
    ((x.shift i).prodCongr (MeasurableEquiv.refl I)).prodCongr (MeasurableEquiv.refl _)
  have hτ (i) : μ.map (τ i) = ((x.limitLaw.map (x.shift i)).prod volume).prod V := by
    have e : (τ i : (Q × I) × (ι × ℕ → I) → _) = Prod.map (Prod.map (x.shift i) id) id := rfl
    rw [e, ← Measure.map_prod_map _ _ ((x.shift i).measurable.prodMap measurable_id) measurable_id,
      ← Measure.map_prod_map _ _ (x.shift i).measurable measurable_id, Measure.map_id, Measure.map_id]
  have hac (i) : μ.map (τ i) ≪ μ ∧ μ ≪ μ.map (τ i) := by
    rw [hτ]
    have : IsProbabilityMeasure (x.limitLaw.map (x.shift i)) :=
      (Measure.isProbabilityMeasure_map_iff (x.shift i).measurable.aemeasurable).2 inferInstance
    exact ⟨((x.shift_ac i).1.prod .rfl).prod .rfl,((x.shift_ac i).2.prod .rfl).prod .rfl⟩
  refine ⟨_, inferInstance, inferInstance, μ, fun ω => ω.1.1, X, τ, s, hs, inferInstance,
    measurable_fst.comp measurable_fst, ?_, fun i n => ⟨hX i n,hlaw i n⟩, hac, fun i ω => rfl, fun i => ?_, fun G hG => ?_⟩
  · have e : (fun ω : (Q × I) × (ι × ℕ → I) => ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  · filter_upwards [hev i, ae_of_ae_map (τ i).measurable.aemeasurable ((hac i).1.ae_le (hev x.zero))] with ω h1 h2
    filter_upwards [h1, h2] with n h3 h4
    rw [h3, h4]
    change F (x.read (x.shift x.zero (x.shift i ω.1.1))) ω.1.2 (s n) = _
    rw [x.shift_zero]
  · refine ae_all_iff.2 fun i => ?_
    have h1 : ∀ᵐ ω ∂x.law.withDensity (x.full i), ω ∈ G ∧ ω ∈ x.A := by
      have h2 : ∀ᵐ ω ∂x.law.withDensity (x.full i), ω ∈ x.A := by
        rw [x.full_eq]
        exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem x.A_meas)
      have h3 : ∀ᵐ ω ∂x.law.withDensity (x.full i), ω ∈ G := (withDensity_absolutelyContinuous _ _).ae_le hG
      exact h3.and h2
    have hV : Measurable fun ω => ((fun n => x.var n ω),x.read (x.limit ω)) :=
      (Measurable.of_eval x.var_meas).prodMk (x.read_meas.comp x.limit_meas)
    have h2 := P192.ae_map_push (P := fun v => ∃ ω₁ ∈ G, ω₁ ∈ x.A ∧
      ((fun n => x.var n ω₁),x.read (x.limit ω₁)) = v) hV (h1.mono fun ω h => ⟨ω, h.1, h.2, rfl⟩)
    rw [← hFl i] at h2
    have h3 : ∀ᵐ ω ∂μ, ∃ ω₁ ∈ G, ω₁ ∈ x.A ∧ ((fun n => x.var n ω₁),x.read (x.limit ω₁)) =
        (F (x.read (x.shift i ω.1.1)) ω.1.2,x.read (x.shift i ω.1.1)) := by
      have h4 := ae_of_ae_map (hR i).aemeasurable h2
      have h5 : (μ.map Prod.fst) = x.limitLaw.prod volume := by rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [← h5] at h4
      exact ae_of_ae_map measurable_fst.aemeasurable h4
    filter_upwards [h3, hev i] with ω h4 h5
    obtain ⟨ω₁, hG1, hA1, h6⟩ := h4
    refine ⟨ω₁, hG1, hA1, (congrArg Prod.snd h6).symm, ?_⟩
    filter_upwards [h5] with n h7
    rw [h7]
    exact (congrFun (congrArg Prod.fst h6) (s n)).symm

end CriticalFK.P539
