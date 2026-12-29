import CriticalFK.P288Times

/-! P288, 20: the observable is measurable, and it converges in probability. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

namespace CriticalFK.P288

open IGBlueprint IGBlueprint.Lib Geo

/-- A function which is almost a measurable function, at each precision, is measurable. -/
theorem aem_of_approx {X S : Type} [MeasurableSpace X] [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S] {μ : Measure X} {F : X → S}
    (h : ∀ n : ℕ, ∃ Φ : X → S, Measurable Φ ∧ μ {x | (1 / 2 : ℝ) ^ n < dist (Φ x) (F x)} ≤ ENNReal.ofReal ((1 / 2) ^ n)) : AEMeasurable F μ := by
  choose Φ hΦ hb using h
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hΦ n).aemeasurable) ?_
  have hs : ∑' n, μ {x | (1 / 2 : ℝ) ^ n < dist (Φ n x) (F x)} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hs] with x hx
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun n => dist_nonneg) ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
  exact hx.mono fun n h => not_lt.1 h

variable {k ρ θ : ℝ} {q : ℚ × ℚ}

/-- The finite sets of times. -/
def Tm (m : ℕ) : Finset ℝ≥0 := (Finset.range m).image (denseSeq ℝ≥0)

theorem meas_near (σ : Side) (hq : 0 < q.2) (t : ℝ≥0) : MeasurableSet {f : Sm | Near (sg f) σ θ (qq q) t} := (upto t).near σ θ (qq_im hq)

theorem meas_fst (m : ℕ) (σ : Side) (hq : 0 < q.2) (t : ℝ≥0) : MeasurableSet {f : Sm | Fst (Tm m) (sg f) σ θ (qq q) t} := (upto t).fst _ σ θ (qq_im hq)

theorem meas_cl {σ : Side} (hq : 0 < q.2) {z : ℚ × ℚ} (hz : 0 < z.2) (t : ℝ≥0) (w' : ℂ) (δ : ℝ) : MeasurableSet {f : Sm | Cl (sg f) σ t (qq q) (qq z) w' δ} :=
  (measurableSet_lt measurable_const (Complex.measurable_im.comp ((upto t).fwd (qq_im hz)))).inter
    (measurableSet_lt ((((upto t).pos σ (qq_im hz)).div (Complex.measurable_ofReal.comp ((upto t).pos σ (qq_im hq)).norm)).sub_const _).norm measurable_const)

/-- Good times in a large finite set, with high probability. -/
theorem ex_Tm {μ : Measure Sm} [IsProbabilityMeasure μ] (h : ∀ᵐ f ∂μ, Ok ρ f) (hq : 0 < q.2) (hθ : 0 < θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, μ {f | ¬ ∃ t ∈ Tm m, ∃ σ, Near (sg f) σ θ (qq q) t} ≤ ENNReal.ofReal ε := by
  let A : ℕ → Set Sm := fun m => {f | ¬ ∃ t ∈ Tm m, ∃ σ, Near (sg f) σ θ (qq q) t}
  have hA : ∀ m, MeasurableSet (A m) := fun m => by
    have e : A m = (⋃ t ∈ Tm m, ⋃ σ, {f : Sm | Near (sg f) σ θ (qq q) t})ᶜ := by ext f; simp [A]
    rw [e]
    exact (Finset.measurableSet_biUnion _ fun t _ => MeasurableSet.iUnion fun σ => meas_near σ hq t).compl
  have hanti : Antitone A := fun m n hmn f hf ⟨t, ht, h⟩ => hf ⟨t, Finset.image_subset_image (Finset.range_mono hmn) ht, h⟩
  have h0 : μ (⋂ m, A m) = 0 := by
    refine measure_mono_null (fun f hf => show f ∈ {f | ¬ Ok ρ f} from fun hok => ?_) (ae_iff.1 h)
    obtain ⟨i, σ, hi⟩ := Ok.ex_time hok hq hθ
    exact (mem_iInter.1 hf (i + 1)) ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_self i)), σ, hi⟩
  have h1 := tendsto_measure_iInter_atTop (fun m => (hA m).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  rw [h0] at h1
  exact ((h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).mono fun _ h => h.le).exists

/-- **The observable is measurable.** -/
theorem aem_obs (hk3 : 3 < k) (hk4 : k ≤ 4) (hρ : ρ = (k - 6) / 2) (hq : 0 < q.2) (w' : UpperHalfPlane) : AEMeasurable (fun f => obs (sg f) (qq q) w') (law k ρ) := by
  classical
  have hko : ordinary k := ⟨by linarith, hk4⟩
  have hρ2 : -2 < ρ := by linarith
  have hP := law_prob hko hρ2
  have hok := ae_ok hko hρ2
  refine aem_of_approx fun n => ?_
  have hn : (0 : ℝ) < (1 / 2) ^ n := by positivity
  obtain ⟨K, θ₀, δ, hK, hθ₀, hδ, hb, hD⟩ := params w' hn (half_pos hn)
  obtain ⟨m, hm⟩ := ex_Tm hok hq hθ₀ (half_pos hn)
  let J := (Side × ℝ≥0) × (ℚ × ℚ)
  let I : Type := (Side × Fin m) × (ℚ × ℚ)
  let j₀ : I → J := fun x => ((x.1.1, denseSeq ℝ≥0 x.1.2), x.2)
  let R : Sm → J → Prop := fun f x => 0 < x.2.2 ∧ Fst (Tm m) (sg f) x.1.1 θ₀ (qq q) x.1.2 ∧ Cl (sg f) x.1.1 x.1.2 (qq q) (qq x.2) w' δ
  by_cases hI : Nonempty I
  swap
  · -- no times at all
    refine ⟨fun _ => (UpperHalfPlane.I, 0), measurable_const, ?_⟩
    have h1 : law k ρ {f | ¬ ∃ t ∈ Tm m, ∃ σ, Near (sg f) σ θ₀ (qq q) t} = law k ρ univ := by
      congr 1
      refine eq_univ_of_forall fun f => ?_
      rintro ⟨t, ht, σ, -⟩
      obtain ⟨i, hi, -⟩ := Finset.mem_image.1 ht
      exact hI ⟨((σ, ⟨i, Finset.mem_range.1 hi⟩), 0)⟩
    rw [h1] at hm
    exact (measure_mono (subset_univ _)).trans (hm.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  obtain ⟨e, he⟩ := exists_surjective_nat I
  have hRm : ∀ j, MeasurableSet {f | R f (j₀ (e j))} := fun j => by
    by_cases hz : 0 < (e j).2.2
    · have : {f | R f (j₀ (e j))} = {f : Sm | Fst (Tm m) (sg f) (j₀ (e j)).1.1 θ₀ (qq q) (j₀ (e j)).1.2} ∩ {f : Sm | Cl (sg f) (j₀ (e j)).1.1 (j₀ (e j)).1.2 (qq q) (qq (j₀ (e j)).2) w' δ} := by
        ext f; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
      rw [this]
      exact (meas_fst m _ hq _).inter (meas_cl hq hz _ _ _)
    · have : {f | R f (j₀ (e j))} = ∅ := by ext f; exact ⟨fun h => absurd h.1 hz, fun h => h.elim⟩
      rw [this]; exact MeasurableSet.empty
  let p : Sm → ℕ → Prop := fun f j => R f (j₀ (e j)) ∨ ¬ ∃ j, R f (j₀ (e j))
  have hp : ∀ f, ∃ j, p f j := fun f => by
    by_cases h : ∃ j, R f (j₀ (e j))
    · exact h.imp fun j hj => .inl hj
    · exact ⟨0, .inr h⟩
  have hpm : ∀ j, MeasurableSet {f | p f j} := fun j => by
    have : {f | p f j} = {f | R f (j₀ (e j))} ∪ (⋃ j, {f | R f (j₀ (e j))})ᶜ := by ext f; simp [p]
    rw [this]
    exact (hRm j).union (MeasurableSet.iUnion hRm).compl
  let v : ℕ → UpperHalfPlane × ℝ := fun j => (toH (qq (j₀ (e j)).2), (j₀ (e j)).1.1.sign)
  refine ⟨fun f => v (Nat.find (hp f)), (measurable_from_nat (f := v)).comp (measurable_find hp hpm), ?_⟩
  have hbd := law_bound hk3 hk4 hρ (Tm m) θ₀ hK (qq_im hq)
  calc _ ≤ law k ρ ({f | ¬ Ok ρ f} ∪ ({f | ¬ ∃ t ∈ Tm m, ∃ σ, Near (sg f) σ θ₀ (qq q) t} ∪ {f | ∃ t ∈ Tm m, ∃ σ, Fst (Tm m) (sg f) σ θ₀ (qq q) t ∧ ¬ Slow (sg f) σ K t})) := by
        refine measure_mono fun f hf => ?_
        by_contra hn
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
        obtain ⟨h1, h2, h3⟩ := hn
        obtain ⟨t, ht, σ, hF⟩ := exists_fst h2
        obtain ⟨z, hz, hcl⟩ := h1.ex_z hq hθ₀ hF.1 w' hδ
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨j, hj⟩ := he ((σ, ⟨i, Finset.mem_range.1 hi⟩), z)
        have hex : ∃ j, R f (j₀ (e j)) := ⟨j, by rw [hj]; exact ⟨hz, hF, hcl⟩⟩
        obtain ⟨g1, g2, g3⟩ : R f (j₀ (e (Nat.find (hp f)))) := (Nat.find_spec (hp f)).resolve_right (not_not.2 hex)
        have ht' : (j₀ (e (Nat.find (hp f)))).1.2 ∈ Tm m := Finset.mem_image_of_mem _ (Finset.mem_range.2 (e (Nat.find (hp f))).1.2.2)
        have hS : Slow (sg f) (j₀ (e (Nat.find (hp f)))).1.1 K (j₀ (e (Nat.find (hp f)))).1.2 := by
          by_contra hS; exact h3 ⟨_, ht', _, g2, hS⟩
        have hd := hD θ₀ hθ₀ le_rfl ρ f h1 q _ hq g1 _ _ g2.1 hS g3
        rw [dist_comm] at hd
        exact absurd hf (not_lt.2 hd)
    _ ≤ 0 + (ENNReal.ofReal ((1 / 2) ^ n / 2) + ENNReal.ofReal ((1 / 2) ^ n / 2)) :=
        (measure_union_le _ _).trans (add_le_add (ae_iff.1 hok).le ((measure_union_le _ _).trans (add_le_add hm (hbd.trans hb))))
    _ = _ := by rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### Convergence in probability -/

/-- A threshold which is not attained. -/
theorem ex_generic {μ : Measure Sm} [IsProbabilityMeasure μ] (h : ∀ᵐ f ∂μ, Ok ρ f) (hq : 0 < q.2) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) : ∃ θ, 0 < θ ∧ θ ≤ θ₀ ∧
    ∀ᵐ f ∂μ, ∀ i σ, 0 < (QuantumZipper.fwdMap (drv (sg f)) (denseSeq ℝ≥0 i) (qq q)).im →
      ‖Geo.pos (sg f) σ (denseSeq ℝ≥0 i) (qq q)‖ ≠ θ * gap (sg f) σ (denseSeq ℝ≥0 i) := by
  let g : ℕ × Side → Sm → ℝ := fun x f => ‖Geo.pos (sg f) x.2 (denseSeq ℝ≥0 x.1) (qq q)‖ / gap (sg f) x.2 (denseSeq ℝ≥0 x.1)
  have hg : ∀ x, Measurable (g x) := fun x => ((upto _).pos _ (qq_im hq)).norm.div ((upto _).gap _)
  have hc : (⋃ x, {θ : ℝ | 0 < μ {f | g x f = θ}}).Countable := countable_iUnion fun x => Measure.countable_meas_level_set_pos (hg x)
  obtain ⟨θ, hθ, hθ'⟩ : (Ioo 0 θ₀ \ ⋃ x, {θ : ℝ | 0 < μ {f | g x f = θ}}).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, diff_eq_empty] at hn
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hθ₀)) (hc.mono hn)
  refine ⟨θ, hθ.1, hθ.2.le, ?_⟩
  have h1 : ∀ᵐ f ∂μ, ∀ x, g x f ≠ θ := ae_all_iff.2 fun x => by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    by_contra h0
    exact hθ' (mem_iUnion.2 ⟨x, pos_iff_ne_zero.2 h0⟩)
  filter_upwards [h1, h] with f h2 hf i σ ha e
  have h3 := h2 (i, σ)
  by_cases h0 : gap (sg f) σ (denseSeq ℝ≥0 i) = 0
  · rw [h0, mul_zero] at e
    exact pos_ne hf.eqs.toReg σ (qq_im hq) ((hf.al (qq_im hq)).2 ha) (norm_eq_zero.1 e)
  · exact h3 (by show _ / _ = θ; rw [e, mul_div_cancel_right₀ _ h0])

/-- **Convergence in probability.** -/
theorem obs_prob {kn : ℕ → ℝ} (hk : ∀ n, 3 < kn n ∧ kn n ≤ 4) {Q : Measure ((ℕ → Sm) × Sm)} [IsProbabilityMeasure Q]
    (hQn : ∀ n, Q.map (fun x => x.1 n) = law (kn n) ((kn n - 6) / 2)) (hQ : Q.map Prod.snd = law 4 ((4 - 6) / 2)) (hL : ∀ᵐ x ∂Q, Lim x.1 x.2)
    (hq : 0 < q.2) (w' : UpperHalfPlane) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Q {x | η < dist (obs (sg (x.1 n)) (qq q) w') (obs (sg x.2) (qq q) w')} ≤ ENNReal.ofReal ε := by
  have mn : ∀ n, Measurable fun x : (ℕ → Sm) × Sm => x.1 n := fun n => (measurable_pi_apply n).comp measurable_fst
  have hok4 : ∀ᵐ f ∂law 4 ((4 - 6) / 2), Ok ((4 - 6) / 2) f := ae_ok ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hokn : ∀ n, ∀ᵐ f ∂law (kn n) ((kn n - 6) / 2), Ok ((kn n - 6) / 2) f := fun n => ae_ok ⟨by linarith [(hk n).1], (hk n).2⟩ (by linarith [(hk n).1])
  have hP4 := law_prob (k := 4) (ρ := (4 - 6) / 2) ⟨by norm_num, le_rfl⟩ (by norm_num)
  have o4 : ∀ᵐ x ∂Q, Ok ((4 - 6) / 2) x.2 := ae_of_ae_map measurable_snd.aemeasurable (by rw [hQ]; exact hok4)
  have on : ∀ n, ∀ᵐ x ∂Q, Ok ((kn n - 6) / 2) (x.1 n) := fun n => ae_of_ae_map (mn n).aemeasurable (by rw [hQn]; exact hokn n)
  have b4 : ∀ S, Q {x | x.2 ∈ S} ≤ law 4 ((4 - 6) / 2) S := fun S => by rw [← hQ]; exact Measure.le_map_apply measurable_snd.aemeasurable S
  have bn : ∀ n S, Q {x | x.1 n ∈ S} ≤ law (kn n) ((kn n - 6) / 2) S := fun n S => by rw [← hQn]; exact Measure.le_map_apply (mn n).aemeasurable S
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨K, θ₀, δ, hK, hθ₀, hδ, hb, hD⟩ := params w' (half_pos hη) hε4
  obtain ⟨θ, hθ, hθθ, hgen⟩ := ex_generic hok4 hq hθ₀
  obtain ⟨m, hm⟩ := ex_Tm hok4 hq hθ hε4
  have hgen' : ∀ᵐ x ∂Q, ∀ i σ, 0 < (QuantumZipper.fwdMap (drv (sg x.2)) (denseSeq ℝ≥0 i) (qq q)).im →
      ‖Geo.pos (sg x.2) σ (denseSeq ℝ≥0 i) (qq q)‖ ≠ θ * gap (sg x.2) σ (denseSeq ℝ≥0 i) := ae_of_ae_map measurable_snd.aemeasurable (by rw [hQ]; exact hgen)
  -- the event that the data at the first good time are the same
  let E : ℕ → Set ((ℕ → Sm) × Sm) := fun n => ⋂ t ∈ Tm m, ⋂ σ : Side, ({x | Fst (Tm m) (sg x.2) σ θ (qq q) t}ᶜ ∪ ({x | Fst (Tm m) (sg (x.1 n)) σ θ (qq q) t} ∩
    ⋃ z : ℚ × ℚ, ⋃ _ : 0 < z.2, ({x | Cl (sg x.2) σ t (qq q) (qq z) w' δ} ∩ {x | Cl (sg (x.1 n)) σ t (qq q) (qq z) w' δ})))
  have hEm : ∀ n, MeasurableSet (E n) := fun n => by
    refine Finset.measurableSet_biInter _ fun t _ => MeasurableSet.iInter fun σ => ?_
    refine (measurable_snd (meas_fst m σ hq t)).compl.union (((mn n) (meas_fst m σ hq t)).inter (MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun hz => ?_))
    exact (measurable_snd (meas_cl hq hz t w' δ)).inter ((mn n) (meas_cl hq hz t w' δ))
  have hEe : ∀ᵐ x ∂Q, ∀ᶠ n in atTop, x ∈ E n := by
    filter_upwards [hL, o4, hgen'] with x L h1 h2
    have h2' : ∀ t ∈ Tm m, ∀ σ, 0 < (QuantumZipper.fwdMap (drv (sg x.2)) t (qq q)).im → ‖Geo.pos (sg x.2) σ t (qq q)‖ ≠ θ * gap (sg x.2) σ t := fun t ht σ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      exact h2 i σ
    have h3 : ∀ t ∈ Tm m, ∀ σ, ∀ᶠ n in atTop, x ∈ ({x | Fst (Tm m) (sg x.2) σ θ (qq q) t}ᶜ ∪ ({x | Fst (Tm m) (sg (x.1 n)) σ θ (qq q) t} ∩
        ⋃ z : ℚ × ℚ, ⋃ _ : 0 < z.2, ({x | Cl (sg x.2) σ t (qq q) (qq z) w' δ} ∩ {x | Cl (sg (x.1 n)) σ t (qq q) (qq z) w' δ})) : Set ((ℕ → Sm) × Sm)) := fun t ht σ => by
      by_cases hF : Fst (Tm m) (sg x.2) σ θ (qq q) t
      · obtain ⟨z, hz, hcl⟩ := h1.ex_z hq hθ hF.1 w' hδ
        filter_upwards [L.fst h1 hq (Tm m) h2' hF, L.cl hq hz hF.1.1 hcl] with n g1 g2
        exact .inr ⟨g1, mem_iUnion₂.2 ⟨z, hz, hcl, g2⟩⟩
      · exact .of_forall fun n => .inl hF
    have h4 := (Finset.eventually_all (Tm m)).2 fun t ht => (h3 t ht .left).and (h3 t ht .right)
    filter_upwards [h4] with n g1
    refine mem_iInter₂.2 fun t ht => mem_iInter.2 fun σ => ?_
    cases σ
    · exact (g1 t ht).1
    · exact (g1 t ht).2
  have hE0 : Tendsto (fun n => Q (E n)ᶜ) atTop (𝓝 0) := by
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := Q) atTop (A := ∅) (As := fun n => (E n)ᶜ) MeasurableSet.empty (fun n => (hEm n).compl)
      (hEe.mono fun x hx => hx.mono fun n hn => iff_of_false (not_not.2 hn) (notMem_empty x))
    rwa [measure_empty] at this
  filter_upwards [hE0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε4))] with n hn
  have hbd := law_bound (k := 4) (by norm_num) le_rfl rfl (Tm m) θ hK (qq_im hq)
  have hbdn := law_bound (hk n).1 (hk n).2 rfl (Tm m) θ hK (qq_im hq)
  let N : Set ((ℕ → Sm) × Sm) := {x | ¬ (Ok ((4 - 6) / 2) x.2 ∧ Ok ((kn n - 6) / 2) (x.1 n))}
  have hN : Q N = 0 := ae_iff.1 (o4.and (on n))
  calc _ ≤ Q (N ∪ (((E n)ᶜ ∪ {x | x.2 ∈ {f | ¬ ∃ t ∈ Tm m, ∃ σ, Near (sg f) σ θ (qq q) t}}) ∪
        ({x | x.2 ∈ {f | ∃ t ∈ Tm m, ∃ σ, Fst (Tm m) (sg f) σ θ (qq q) t ∧ ¬ Slow (sg f) σ K t}} ∪
          {x | x.1 n ∈ {f | ∃ t ∈ Tm m, ∃ σ, Fst (Tm m) (sg f) σ θ (qq q) t ∧ ¬ Slow (sg f) σ K t}}))) := by
        refine measure_mono fun x hx => ?_
        by_contra hc
        simp only [N, mem_union, mem_ofPred_eq, not_or, not_not, mem_compl_iff] at hc
        obtain ⟨⟨h1, h1n⟩, ⟨h2, h3⟩, h4, h5⟩ := hc
        obtain ⟨t, ht, σ, hF⟩ := exists_fst h3
        obtain ⟨hFn, h6⟩ := (mem_iInter.1 (mem_iInter₂.1 h2 t ht) σ).resolve_left (not_not.2 hF)
        obtain ⟨z, hz, c1, c2⟩ := mem_iUnion₂.1 h6
        have s1 : Slow (sg x.2) σ K t := by by_contra hS; exact h4 ⟨t, ht, σ, hF, hS⟩
        have s2 : Slow (sg (x.1 n)) σ K t := by by_contra hS; exact h5 ⟨t, ht, σ, hFn, hS⟩
        have d1 := hD θ hθ hθθ _ _ h1 q z hq hz σ t hF.1 s1 c1
        have d2 := hD θ hθ hθθ _ _ h1n q z hq hz σ t hFn.1 s2 c2
        have d3 := dist_triangle_right (obs (sg (x.1 n)) (qq q) w') (obs (sg x.2) (qq q) w') (toH (qq z), σ.sign)
        have hx' : η < dist (obs (sg (x.1 n)) (qq q) w') (obs (sg x.2) (qq q) w') := hx
        linarith
    _ ≤ 0 + ((ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4))) :=
        (measure_union_le _ _).trans (add_le_add hN.le ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add hn.le ((b4 _).trans hm)))
          ((measure_union_le _ _).trans (add_le_add ((b4 _).trans (hbd.trans hb)) ((bn n _).trans (hbdn.trans hb)))))))
    _ = _ := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end CriticalFK.P288
