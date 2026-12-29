import CriticalFK.P1698Index

/-! P1698: couplings which are good up to a small probability, one for each index, give one coupling of the WHOLE sequence which is good
almost surely (Dudley, Skorokhod), when nearness to `y` is stable under small changes of the readings of `y`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1698
open P191

variable {E F X : Type} [MeasurableSpace E] [MeasurableSpace F] [StandardBorelSpace E] [StandardBorelSpace F]

omit [StandardBorelSpace F] in
/-- One precision: cells with their errors, and the number `η` which is small against all errors and all masses of the first `K` cells. -/
theorem one_scale {ν : Measure F} [IsProbabilityMeasure ν] {c : F → ℕ} (hc : Measurable c) (d : ℕ → ℝ) (hd : ∀ k, 0 < d k) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (K : ℕ) (η : ℝ), 0 < η ∧ ν {y | K ≤ c y} ≤ ENNReal.ofReal θ ∧
      ∀ k < K, η ≤ d k ∧ (ν {y | c y = k} ≠ 0 → ENNReal.ofReal η ≤ ENNReal.ofReal θ * ν {y | c y = k}) := by
  obtain ⟨K, hK⟩ : ∃ K, ν {y | K ≤ c y} ≤ ENNReal.ofReal θ := by
    have h1 : Tendsto (fun K : ℕ => ν {y | K ≤ c y}) atTop (𝓝 (ν (⋂ K : ℕ, {y | K ≤ c y}))) :=
      tendsto_measure_iInter_atTop (fun K => (hc measurableSet_Ici).nullMeasurableSet) (fun a b h y hy => h.trans hy) ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ K : ℕ, {y | K ≤ c y}) = ∅ := by
      ext y; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]; exact ⟨c y + 1, Nat.lt_succ_self _⟩
    rw [h2, measure_empty] at h1
    exact (h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hθ))).exists
  have h3 : ∀ k, ∃ e > 0, e ≤ d k ∧ (ν {y | c y = k} ≠ 0 → ENNReal.ofReal e ≤ ENNReal.ofReal θ * ν {y | c y = k}) := fun k => by
    by_cases h : ν {y | c y = k} = 0
    · exact ⟨d k, hd k, le_rfl, fun h' => absurd h h'⟩
    · have h4 : 0 < θ * (ν {y | c y = k}).toReal := mul_pos hθ (ENNReal.toReal_pos h (measure_ne_top _ _))
      refine ⟨min (d k) (θ * (ν {y | c y = k}).toReal), lt_min (hd k) h4, min_le_left _ _, fun _ => ?_⟩
      refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ?_
      rw [ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  choose e he0 he1 he2 using h3
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, ∀ k < K, η ≤ e k := by
    clear hK
    induction K with
    | zero => exact ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ K ih =>
      obtain ⟨η, h5, h6⟩ := ih
      refine ⟨min η (e K), lt_min h5 (he0 K), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact (min_le_left _ _).trans (h6 k h)
      · exact min_le_right _ _
  exact ⟨K, η, hη0, hK, fun k hk => ⟨(hη k hk).trans (he1 k), fun h => (ENNReal.ofReal_le_ofReal (hη k hk)).trans (he2 k h)⟩⟩

/-- A slow sequence of precisions. -/
theorem slow (J : ℕ → ℕ) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ j, J 0 ≤ j → J (m j) ≤ j := by
  let m : ℕ → ℕ := fun j => Nat.findGreatest (fun n => J n ≤ j) j
  refine ⟨m, tendsto_atTop.2 fun n => ?_, fun j hj => Nat.findGreatest_spec (P := fun n => J n ≤ j) (Nat.zero_le j) hj⟩
  filter_upwards [eventually_ge_atTop (max n (J n))] with j hj
  exact Nat.le_findGreatest ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)

omit [StandardBorelSpace E] [StandardBorelSpace F] in
/-- Couplings with one second law, put on one space. -/
theorem combine [StandardBorelSpace E] {Q : ℕ → Measure (E × F)} (h1 : ∀ j, IsProbabilityMeasure (Q j)) {ρ : Measure F} (h2 : ∀ j, (Q j).map Prod.snd = ρ) :
    ∃ R : Measure ((ℕ → E) × F), IsProbabilityMeasure R ∧ ∀ j, R.map (fun x => (x.1 j, x.2)) = Q j := by
  have hρ : IsProbabilityMeasure ρ := by
    rw [← h2 0]; exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  choose g hg hgQ using fun j => noise (Q := Q j)
  let R : Measure (F × (ℕ → I)) := ρ.prod (Measure.infinitePi fun _ => volume)
  let Φ : F × (ℕ → I) → (ℕ → E) × F := fun z => (fun j => g j z.1 (z.2 j), z.1)
  have hΦ : Measurable Φ := by
    refine (Measurable.of_eval fun j => ?_).prodMk measurable_fst
    exact (hg j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  refine ⟨R.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance, fun j => ?_⟩
  have hj : Measurable (fun x : (ℕ → E) × F => (x.1 j, x.2)) := ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  have hh : Measurable (fun z : F × I => (g j z.1 z.2, z.1)) := (hg j).prodMk measurable_fst
  have he : Measurable (Prod.map id (fun u : ℕ → I => u j) : F × (ℕ → I) → F × I) := measurable_id.prodMap (measurable_pi_apply j)
  have e : R.map (Prod.map id fun u : ℕ → I => u j) = ρ.prod volume := by
    rw [← Measure.map_prod_map ρ _ measurable_id (measurable_pi_apply j), Measure.map_id, Measure.infinitePi_map_eval]
  rw [Measure.map_map hj hΦ, ← hgQ j, h2 j, ← e, Measure.map_map hh he]
  rfl

/-- **The whole sequence.** `D`: the good points; `f`: the readings; `p`: what the couplings give; `p'`: what is wanted. -/
theorem whole [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : ℕ → Measure E}
    (hμ : ∀ j, IsProbabilityMeasure (μ j)) {ν : Measure F} [IsProbabilityMeasure ν] {f : F → X} (hf : Measurable f) {D : Set F}
    (hD : MeasurableSet D) (hDν : ∀ᵐ y ∂ν, y ∈ D) {p p' : ℝ → ℕ → E → F → Prop} (hm : ∀ ε δ j x y, 0 < ε → ε ≤ δ → p ε j x y → p δ j x y)
    (hm' : ∀ ε δ j x y, 0 < ε → ε ≤ δ → p' ε j x y → p' δ j x y) (h : ∀ ε > 0, ∀ᶠ j in atTop, CoupledUpTo ε (μ j) ν (p ε j))
    (hs : ∀ ε > 0, ∀ y₀ ∈ D, ∃ δ > 0, ∀ᶠ q in around f D y₀ ×ˢ around f D y₀, ∀ j x, p δ j x q.1 → p' ε j x q.2) :
    ∃ Q : Measure ((ℕ → E × F) × (F × I)), IsProbabilityMeasure Q ∧ (∀ j, Q.map (fun z => (z.1 j).1) = μ j) ∧ Q.map (fun z => z.2.1) = ν ∧
      ∀ᵐ z ∂Q, ∀ ε > 0, ∀ᶠ j in atTop, p' ε j (z.1 j).1 z.2.1 := by
  have hDne : D.Nonempty := by
    obtain ⟨y, hy⟩ := hDν.exists; exact ⟨y, hy⟩
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hε : ∀ m, 0 < ε m := fun m => by positivity
  have hs' : ∀ m, ∀ y₀, ∃ δ > 0, y₀ ∈ D → ∀ᶠ q in around f D y₀ ×ˢ around f D y₀, ∀ j x, p δ j x q.1 → p' (ε m) j x q.2 := fun m y₀ => by
    by_cases h0 : y₀ ∈ D
    · obtain ⟨δ, h1, h2⟩ := hs _ (hε m) y₀ h0; exact ⟨δ, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h => absurd h h0⟩
  choose δ hδ hδs using hs'
  choose c r hc hr hcr using fun m => cells hf hDne (G := fun y₀ => {q | ∀ j x, p (δ m y₀) j x q.1 → p' (ε m) j x q.2}) (hδs m)
  let θ : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ m
  have hθ : ∀ m, 0 < θ m := fun m => by positivity
  choose K η hη hK hηk using fun m => one_scale (ν := ν) (hc m) (fun k => δ m (r m k)) (fun k => hδ _ _) (hθ m)
  choose J hJ using fun m => eventually_atTop.1 (h (η m) (hη m))
  obtain ⟨m, hm1, hm2⟩ := slow J
  have hC : ∀ j, ∃ C : Measure (E × F), IsProbabilityMeasure C ∧ C.map Prod.fst = μ j ∧ C.map Prod.snd = ν ∧
      (J 0 ≤ j → C {z | ¬ p (η (m j)) j z.1 z.2} ≤ ENNReal.ofReal (η (m j))) := fun j => by
    by_cases h0 : J 0 ≤ j
    · obtain ⟨C, c1, c2, c3, c4⟩ := hJ (m j) j (hm2 j h0)
      exact ⟨C, c1, c2, c3, fun _ => c4⟩
    · have := hμ j
      exact ⟨(μ j).prod ν, inferInstance, by simp, by simp, fun h => absurd h h0⟩
  choose C c1 c2 c3 c4 using hC
  let W : ℕ → Set (E × F) := fun j => (toMeasurable (C j) {z | ¬ p (η (m j)) j z.1 z.2})ᶜ ∩ Prod.snd ⁻¹' D
  have hW : ∀ j, MeasurableSet (W j) := fun j => (measurableSet_toMeasurable _ _).compl.inter (measurable_snd hD)
  have hWp : ∀ j v, v ∈ W j → p (η (m j)) j v.1 v.2 ∧ v.2 ∈ D := fun j v hv =>
    ⟨by by_contra h; exact hv.1 (subset_toMeasurable _ _ h), hv.2⟩
  have hWc : ∀ j, J 0 ≤ j → C j (W j)ᶜ ≤ ENNReal.ofReal (η (m j)) := fun j hj => by
    have h1 : C j (Prod.snd ⁻¹' Dᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd hD.compl, c3]; exact hDν
    calc C j (W j)ᶜ ≤ C j (toMeasurable (C j) {z | ¬ p (η (m j)) j z.1 z.2}) + C j (Prod.snd ⁻¹' Dᶜ) := by
          refine (measure_mono ?_).trans (measure_union_le _ _)
          rw [show (W j)ᶜ = _ from compl_inter _ _, compl_compl]; rfl
      _ ≤ _ := by rw [h1, add_zero, measure_toMeasurable]; exact c4 j hj
  choose Q q1 q2 q3 q4 using fun j => one_index (c3 j) (hW j) (hc (m j))
  obtain ⟨Λ, r1, r2⟩ := combine q1 q3
  have mj : ∀ j, Measurable fun z : (ℕ → E × F) × (F × I) => (z.1 j, z.2) := fun j =>
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  have hsnd : Λ.map Prod.snd = ν.prod volume := by
    rw [← q3 0, ← r2 0, Measure.map_map measurable_snd (mj 0)]; rfl
  have hy : Λ.map (fun z => z.2.1) = ν := by
    have : (fun z : (ℕ → E × F) × (F × I) => z.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map measurable_fst measurable_snd, hsnd, Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨Λ, r1, fun j => ?_, hy, ?_⟩
  · rw [← c2 j, ← q2 j, ← r2 j, Measure.map_map measurable_fst (mj j), Measure.map_map measurable_fst (measurable_fst.comp (mj j))]; rfl
  have onF : ∀ {P : F → Prop}, (∀ᵐ y ∂ν, P y) → ∀ᵐ z ∂Λ, P z.2.1 := fun {P} hP =>
    ae_of_ae_map (f := fun z : (ℕ → E × F) × (F × I) => z.2.1) (by fun_prop) (hy.symm ▸ hP)
  have g1 : ∀ᵐ z ∂Λ, z.2.2.1 < 1 := by
    have h1 : ∀ᵐ v ∂ν.prod (volume : Measure I), v.2.1 < 1 := by
      refine Measure.quasiMeasurePreserving_snd.ae (p := fun u : I => u.1 < 1) ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure I)) 1)] with u hu
      exact lt_of_le_of_ne u.2.2 fun h => hu (Subtype.ext h)
    exact ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (p := fun v : F × I => v.2.1 < 1) (hsnd.symm ▸ h1)
  have g2 : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, c n y < K n := by
    have h1 : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, y ∉ {y | K n ≤ c n y} := by
      refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hK))
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top
    filter_upwards [h1] with y hy using hy.mono fun n hn => not_le.1 hn
  have g3 : ∀ᵐ y ∂ν, ∀ n, ν {y' | c n y' = c n y} ≠ 0 := by
    refine ae_all_iff.2 fun n => ?_
    have h1 : ν (⋃ k ∈ {k | ν {y' | c n y' = k} = 0}, {y' | c n y' = k}) = 0 :=
      (measure_biUnion_null_iff (to_countable _)).2 fun k hk => hk
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y h2 h3
    exact h2 (mem_iUnion₂.2 ⟨_, h3, rfl⟩)
  have g4 : ∀ᵐ z ∂Λ, ∀ j, ENNReal.ofReal z.2.2 < C j (W j ∩ {v | c (m j) v.2 = c (m j) z.2.1}) / ν {y | c (m j) y = c (m j) z.2.1} →
      z.1 j ∈ W j ∧ c (m j) (z.1 j).2 = c (m j) z.2.1 := ae_all_iff.2 fun j =>
    ae_of_ae_map (f := fun z : (ℕ → E × F) × (F × I) => (z.1 j, z.2)) (mj j).aemeasurable (r2 j ▸ q4 j)
  filter_upwards [g1, onF g2, onF g3, onF hDν, g4] with z h1 h2 h3 h4 h5 e he
  have a1 : ∀ᶠ j in atTop, ε (m j) < e := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm1).eventually (gt_mem_nhds he)
  have a2 : ∀ᶠ j in atTop, θ (m j) < 1 - z.2.2.1 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hm1).eventually (gt_mem_nhds (sub_pos.2 h1))
  filter_upwards [a1, a2, hm1.eventually h2, eventually_ge_atTop (J 0)] with j b1 b2 b3 b4
  set k := c (m j) z.2.1 with hk
  obtain ⟨b5, b6⟩ := hηk (m j) k b3
  have b7 : MeasurableSet {y | c (m j) y = k} := hc (m j) (measurableSet_singleton k)
  set N := ν {y | c (m j) y = k} with hN
  have hN0 : N ≠ 0 := h3 (m j)
  have hNt : N ≠ ⊤ := measure_ne_top _ _
  have b8 : N ≤ C j (W j ∩ {v | c (m j) v.2 = k}) + ENNReal.ofReal (θ (m j)) * N := by
    calc N = C j (Prod.snd ⁻¹' {y | c (m j) y = k}) := by rw [← Measure.map_apply measurable_snd b7, c3]
      _ ≤ C j (W j ∩ {v | c (m j) v.2 = k}) + C j (W j)ᶜ := by
          refine (measure_mono fun v hv => ?_).trans (measure_union_le _ _)
          by_cases hw : v ∈ W j
          · exact Or.inl ⟨hw, hv⟩
          · exact Or.inr hw
      _ ≤ _ := by gcongr; exact (hWc j b4).trans (b6 hN0)
  have b9 : ENNReal.ofReal z.2.2.1 < C j (W j ∩ {v | c (m j) v.2 = k}) / N := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hN0) (Or.inl hNt)]
    by_contra hcon
    have h6 : N ≤ ENNReal.ofReal (z.2.2.1 + θ (m j)) * N := by
      rw [ENNReal.ofReal_add z.2.2.2.1 (hθ _).le, add_mul]
      exact b8.trans (add_le_add (not_lt.1 hcon) le_rfl)
    have h7 : ENNReal.ofReal (z.2.2.1 + θ (m j)) * N < 1 * N :=
      ENNReal.mul_lt_mul_left hN0 hNt (ENNReal.ofReal_lt_one.2 (by linarith))
    rw [one_mul] at h7
    exact absurd h6 (not_le.2 h7)
  obtain ⟨d1, d2⟩ := h5 j b9
  obtain ⟨d3, d4⟩ := hWp j _ d1
  have d5 := hcr (m j) _ d4 _ h4 d2
  rw [d2] at d5
  exact hm' _ _ _ _ _ (hε _) b1.le (d5 j _ (hm _ _ _ _ _ (hη _) b5 d3))

end CriticalFK.P1698
