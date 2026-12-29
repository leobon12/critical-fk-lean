import CriticalFK.P1382Neutral

/-! P1382: the neutral recoupling, final form. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1382

theorem Settles.mix {x y : ℕ → Bits} (hx : Settles x) (hy : Settles y) :
    Settles fun j => mix (x j) (y j) := by
  intro n
  by_cases h : n % 2 = 0
  · simpa [P1382.mix, h] using hx (n / 2)
  · simpa [P1382.mix, h] using hy (n / 2)

/-- In the limit the embedded bits keep the conditional law which reads the tree only. -/
theorem limit_neutral {S T B : Type} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace B]
    {N : Measure S} [IsProbabilityMeasure N] {g : ℕ → S → T × B} (hg : ∀ j, Measurable (g j))
    {x : ℕ → S → Bits} (hx : ∀ j, Measurable (x j)) {θ : T → Bits} (hθ : Measurable θ)
    {κ : Kernel T Bits} [IsMarkovKernel κ] (htst : ∀ u, odd (θ u) = tst (mass (κ u)))
    (hset : ∀ᵐ s ∂N, Settles (fun j => θ (g j s).1) ∧ Settles fun j => x j s)
    (hran : ∀ᵐ s ∂N, lim (fun j => θ (g j s).1) ∈ range θ) (w : List Bool)
    (hD : ∀ D : Set (ℕ → T × B), MeasurableSet D → ∀ j,
      N {s | (fun i => g i s) ∈ D ∧ x j s ∈ evn ⁻¹' {y | pre w.length y = w}} =
        ∫⁻ s in {s | (fun i => g i s) ∈ D}, κ (g j s).1 {y | pre w.length y = w} ∂N)
    {h : Bits → ℝ} (hhθ : ∀ u, h (θ u) = mass (κ u) w)
    {D : Set (Bits × (ℕ → B))} (hDm : MeasurableSet D) :
    N {s | (lim fun j => θ (g j s).1, fun j => (g j s).2) ∈ D ∧
        pre w.length (lim fun j => evn (x j s)) = w} =
      ∫⁻ s in {s | (lim fun j => θ (g j s).1, fun j => (g j s).2) ∈ D},
        ENNReal.ofReal (h (lim fun j => θ (g j s).1)) ∂N := by
  let φ : (ℕ → T × B) → Bits × (ℕ → B) := fun u => (lim fun j => θ (u j).1, fun j => (u j).2)
  have hφ : Measurable φ := by
    refine (measurable_lim fun j => hθ.comp (measurable_fst.comp (measurable_pi_apply j))).prodMk ?_
    exact measurable_pi_iff.2 fun j => measurable_snd.comp (measurable_pi_apply j)
  have hgs : Measurable fun s => fun i => g i s := measurable_pi_iff.2 hg
  let D₀ : Set S := {s | (fun i => g i s) ∈ φ ⁻¹' D}
  have hD₀ : MeasurableSet D₀ := hgs (hφ hDm)
  have hy : Measurable fun s => lim fun j => evn (x j s) :=
    measurable_lim fun j => measurable_evn.comp (hx j)
  have h1 : Tendsto (fun j => N (D₀ ∩ {s | pre w.length (evn (x j s)) = w})) atTop
      (𝓝 (N (D₀ ∩ {s | pre w.length (lim fun j => evn (x j s)) = w}))) := by
    refine tendsto_word (fun j => measurable_evn.comp (hx j)) hy ?_ hD₀ w
    filter_upwards [hset] with s hs n using hs.2.evn.lim n
  have hl : Measurable fun s => lim fun j => θ (g j s).1 :=
    measurable_lim fun j => hθ.comp (measurable_fst.comp (hg j))
  have h2 : Tendsto (fun j => ∫⁻ s in D₀, κ (g j s).1 {y | pre w.length y = w} ∂N) atTop
      (𝓝 (∫⁻ s in D₀, ENNReal.ofReal (h (lim fun j => θ (g j s).1)) ∂N)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun j => (κ.measurable_coe (measurableSet_word w)).comp (measurable_fst.comp (hg j)))
      (fun j => Eventually.of_forall fun s => prob_le_one) (by simp) ?_
    filter_upwards [ae_restrict_of_ae hset, ae_restrict_of_ae hran] with s hs ⟨u, hu⟩
    rw [← hu, hhθ]
    have h3 : Tendsto (fun j => mass (κ (g j s).1) w) atTop (𝓝 (mass (κ u) w)) := by
      refine tendsto_of_tests' fun p => ?_
      have h4 := hs.1.lim (2 * Encodable.encode (w, p) + 1)
      rw [← hu] at h4
      filter_upwards [h4] with j hj
      have e : ∀ u, θ u (2 * Encodable.encode (w, p) + 1) = decide ((p : ℝ) < mass (κ u) w) :=
        fun u => by
          have := congrFun (htst u) (Encodable.encode (w, p))
          rw [tst_encode] at this
          exact this
      rwa [e, e] at hj
    refine (ENNReal.tendsto_ofReal h3).congr fun j => ?_
    exact ofReal_measureReal
  refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
  exact (hD _ (hφ hDm) j).symm

variable {Ω : Type} [MeasurableSpace Ω]

theorem neutral_coupling (P : Measure Ω) [IsProbabilityMeasure P] {T E A B : Type}
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    {t : Ω → T} {e : Ω → E} {a : ℕ → Ω → A} {b : A → B} (ht : Measurable t) (he : Measurable e)
    (ha : ∀ j, Measurable (a j)) (hb : Measurable b) {q : Kernel T E} [IsMarkovKernel q]
    (hq : P.map (fun ω => ((t ω, fun j => b (a j ω)), e ω)) =
      P.map (fun ω => (t ω, fun j => b (a j ω))) ⊗ₘ q.comap Prod.fst measurable_fst)
    {w : Ω → Bits} (hw : Measurable w) {v : ℕ → A → Bits} (hv : ∀ j, Measurable (v j)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ Q : Measure (Ω × (ℕ → A × Bits)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = P ∧ (∀ A, Q (Prod.fst ⁻¹' A) = P A) ∧
      (∀ j, Q.map (fun z => z.2 j) = P.map (fun ω => (a (r j) ω, w ω))) ∧
      (∀ᵐ z ∂Q, ∀ n, ∀ᶠ j in atTop, (z.2 j).2 n = w z.1 n) ∧
      (∀ᵐ z ∂Q, Settles fun j => v (r j) (z.2 j).1) ∧
      Q.map (fun z => ((t z.1, fun j => b (z.2 j).1), e z.1)) =
        Q.map (fun z => (t z.1, fun j => b (z.2 j).1)) ⊗ₘ q.comap Prod.fst measurable_fst := by
  have hneE : Nonempty E := (nonempty_of_isProbabilityMeasure P).map e
  obtain ⟨θ₀, hθ₀⟩ := exists_code T
  obtain ⟨cE, hcE⟩ := exists_code E
  let κ : Kernel T Bits := q.map cE
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map q hcE.measurable
  let θ : T → Bits := fun u => mix (θ₀ u) (tst (mass (κ u)))
  have hθm : Measurable θ :=
    Measurable.mix hθ₀.measurable (measurable_tst.comp (measurable_mass_kernel κ))
  have hθ : MeasurableEmbedding θ := hθm.measurableEmbedding fun u u' h =>
    hθ₀.injective (by simpa only [θ, evn_mix] using congrArg evn h)
  let x : ℕ → Ω → Bits := fun j ω => mix (cE (e ω)) (mix (w ω) (v j (a j ω)))
  have hx : ∀ j, Measurable (x j) := fun j =>
    Measurable.mix (hcE.measurable.comp he) (Measurable.mix hw ((hv j).comp (ha j)))
  have hg : ∀ j, Measurable fun ω => (t ω, b (a j ω)) := fun j => ht.prodMk (hb.comp (ha j))
  obtain ⟨r, hr, S, _, N, g', x', a', _, hm, hlaw, hset, hcond⟩ :=
    couple_stages P hg hx ha (hθm.comp measurable_fst)
  -- the stage determines its map and its tests
  have hread : ∀ᵐ s ∂N, ∀ j, b (a' j s) = (g' j s).2 ∧ v (r j) (a' j s) = odd (odd (x' j s)) := by
    refine ae_all_iff.2 fun j => ?_
    have hM : MeasurableSet {p : ((T × B) × Bits) × A | b p.2 = p.1.1.2 ∧
        v (r j) p.2 = odd (odd p.1.2)} :=
      (measurableSet_eq_fun (hb.comp measurable_snd) measurable_fst.fst.snd).inter
        (measurableSet_eq_fun ((hv _).comp measurable_snd)
          (measurable_odd.comp (measurable_odd.comp measurable_fst.snd)))
    have h1 := (ae_map_iff (((hg (r j)).prodMk (hx (r j))).prodMk (ha (r j))).aemeasurable hM).2
      (Eventually.of_forall fun ω => ⟨rfl, by simp [x]⟩ : ∀ᵐ ω ∂P, _)
    rw [← hlaw j] at h1
    exact (ae_map_iff (((hm j).1.prodMk (hm j).2.1).prodMk (hm j).2.2).aemeasurable hM).1 h1
  -- the readings of the limit
  let l : Ω → Bits := fun ω => mix (θ (t ω)) (mix (cE (e ω)) (w ω))
  have hl : Measurable l :=
    Measurable.mix (hθm.comp ht) (Measurable.mix (hcE.measurable.comp he) hw)
  let l' : ℕ → S → Bits := fun j s => mix (θ (g' j s).1) (mix (evn (x' j s)) (evn (odd (x' j s))))
  have hl' : ∀ j, Measurable (l' j) := fun j =>
    Measurable.mix (hθm.comp (hm j).1.fst) (Measurable.mix (measurable_evn.comp (hm j).2.1)
      (measurable_evn.comp (measurable_odd.comp (hm j).2.1)))
  let y : S → Bits := fun s => lim fun j => l' j s
  have hy : Measurable y := measurable_lim hl'
  have hsl : ∀ᵐ s ∂N, Settles fun j => l' j s := by
    filter_upwards [hset] with s hs using hs.1.mix (hs.2.evn.mix hs.2.odd.evn)
  have hylaw : N.map y = P.map l := by
    refine lim_law hl' hy (hsl.mono fun s hs n => hs.lim n) fun j => ?_
    let ψ : ((T × B) × Bits) × A → Bits := fun p =>
      mix (θ p.1.1.1) (mix (evn p.1.2) (evn (odd p.1.2)))
    have hψ : Measurable ψ := Measurable.mix (hθm.comp measurable_fst.fst.fst)
      (Measurable.mix (measurable_evn.comp measurable_fst.snd)
        (measurable_evn.comp (measurable_odd.comp measurable_fst.snd)))
    have h1 := congrArg (Measure.map ψ) (hlaw j)
    rw [Measure.map_map hψ (((hm j).1.prodMk (hm j).2.1).prodMk (hm j).2.2),
      Measure.map_map hψ (((hg (r j)).prodMk (hx (r j))).prodMk (ha (r j)))] at h1
    refine h1.trans (congrArg (fun f => P.map f) ?_)
    ext1 ω
    simp [ψ, x, l]
  let z' : S → ℕ → A × Bits := fun s j => (a' j s, evn (odd (x' j s)))
  have hz' : Measurable z' := measurable_pi_iff.2 fun j =>
    (hm j).2.2.prodMk (measurable_evn.comp (measurable_odd.comp (hm j).2.1))
  obtain ⟨Q, hQ, hQ1, hQ0, hQ2⟩ := exists_lift hl hy hz' hylaw
  have hlz : Measurable fun z : Ω × (ℕ → A × Bits) => (l z.1, z.2) :=
    (hl.comp measurable_fst).prodMk measurable_snd
  have hyz : Measurable fun s => (y s, z' s) := hy.prodMk hz'
  -- what holds almost surely for the variables holds for Q
  have move : ∀ M : Set (Bits × (ℕ → A × Bits)), MeasurableSet M →
      (∀ᵐ s ∂N, (y s, z' s) ∈ M) → ∀ᵐ z ∂Q, (l z.1, z.2) ∈ M := fun M hM h => by
    have h1 := (ae_map_iff hyz.aemeasurable hM).2 h
    rw [← hQ2] at h1
    exact (ae_map_iff hlz.aemeasurable hM).1 h1
  have mev : ∀ {X : Type} [MeasurableSpace X] {f : ℕ → X → Bool}, (∀ j, Measurable (f j)) →
      MeasurableSet {p | ∀ᶠ j in atTop, f j p = true} := by
    intro X _ f hf
    simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      hf j (measurableSet_singleton true)
  refine ⟨r, hr, Q, hQ, hQ1, hQ0, fun j => ?_, ?_, ?_, ?_⟩
  · have h1 := congrArg (Measure.map fun p : Bits × (ℕ → A × Bits) => p.2 j) hQ2
    have hp : Measurable fun p : Bits × (ℕ → A × Bits) => p.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    rw [Measure.map_map hp hlz, Measure.map_map hp hyz] at h1
    let ψ : ((T × B) × Bits) × A → A × Bits := fun p => (p.2, evn (odd p.1.2))
    have hψ : Measurable ψ := measurable_snd.prodMk
      (measurable_evn.comp (measurable_odd.comp measurable_fst.snd))
    have h2 := congrArg (Measure.map ψ) (hlaw j)
    rw [Measure.map_map hψ (((hm j).1.prodMk (hm j).2.1).prodMk (hm j).2.2),
      Measure.map_map hψ (((hg (r j)).prodMk (hx (r j))).prodMk (ha (r j)))] at h2
    refine (h1.trans h2).trans (congrArg (fun f => P.map f) ?_)
    ext1 ω
    simp [ψ, x]
  · have hM : MeasurableSet {p : Bits × (ℕ → A × Bits) | ∀ n, ∀ᶠ j in atTop,
        decide ((p.2 j).2 n = odd (odd p.1) n) = true} := by
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun n => mev fun j => ?_
      have f1 : Measurable fun p : Bits × (ℕ → A × Bits) => ((p.2 j).2 n, odd (odd p.1) n) :=
        ((measurable_pi_apply n).comp ((measurable_pi_apply j).comp measurable_snd).snd).prodMk
          ((measurable_pi_apply n).comp (measurable_odd.comp (measurable_odd.comp measurable_fst)))
      exact (measurable_of_countable fun u : Bool × Bool => decide (u.1 = u.2)).comp f1
    have h1 := move _ hM (by
      filter_upwards [hsl] with s hs n
      have h2 := hs.lim (2 * (2 * n + 1) + 1)
      filter_upwards [h2] with j hj
      have e : l' j s (2 * (2 * n + 1) + 1) = evn (odd (x' j s)) n := by
        change odd (odd (l' j s)) n = _
        simp [l']
      rw [decide_eq_true_iff]
      exact e.symm.trans hj)
    filter_upwards [h1] with z hz n
    filter_upwards [hz n] with j hj
    rw [decide_eq_true_iff] at hj
    simpa [l] using hj
  · have hM : MeasurableSet {p : Bits × (ℕ → A × Bits) | ∀ n, ∃ c : Bool, ∀ᶠ j in atTop,
        decide (v (r j) (p.2 j).1 n = c) = true} := by
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun n => ?_
      rw [ofPred_exists]
      refine MeasurableSet.iUnion fun c => mev fun j => ?_
      exact (measurable_of_countable fun u : Bool => decide (u = c)).comp
        ((measurable_pi_apply n).comp ((hv _).comp
          ((measurable_pi_apply j).comp measurable_snd).fst))
    have h1 := move _ hM (by
      filter_upwards [hset, hread] with s hs h2 n
      obtain ⟨c, hc⟩ := hs.2.odd.odd n
      refine ⟨c, hc.mono fun j hj => ?_⟩
      rw [decide_eq_true_iff]
      exact (congrFun (h2 j).2 n).trans hj)
    filter_upwards [h1] with z hz n
    obtain ⟨c, hc⟩ := hz n
    exact ⟨c, hc.mono fun j hj => by simpa using hj⟩
  · have htb : Measurable fun z : Ω × (ℕ → A × Bits) => (t z.1, fun j => b (z.2 j).1) :=
      (ht.comp measurable_fst).prodMk (measurable_pi_iff.2 fun j =>
        hb.comp ((measurable_pi_apply j).comp measurable_snd).fst)
    have hall : Measurable fun z : Ω × (ℕ → A × Bits) =>
        ((t z.1, fun j => b (z.2 j).1), e z.1) := htb.prodMk (he.comp measurable_fst)
    have : IsProbabilityMeasure (Q.map fun z => (t z.1, fun j => b (z.2 j).1)) :=
      (Measure.isProbabilityMeasure_map_iff htb.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (Q.map fun z => ((t z.1, fun j => b (z.2 j).1), e z.1)) :=
      (Measure.isProbabilityMeasure_map_iff hall.aemeasurable).2 inferInstance
    refine ext_prod_words hcE fun D hD w₀ => ?_
    have hW : MeasurableSet (cE ⁻¹' {x | pre w₀.length x = w₀}) :=
      hcE.measurable (measurableSet_word w₀)
    let Θ : T × (ℕ → B) → Bits × (ℕ → B) := Prod.map θ id
    have hΘ : MeasurableEmbedding Θ := hθ.prodMap MeasurableEmbedding.id
    let D' := Θ '' D
    have hD' : MeasurableSet D' := hΘ.measurableSet_image.2 hD
    obtain ⟨h, hh, hhθ⟩ := hθ.exists_measurable_extend
      ((measurable_pi_apply w₀).comp (measurable_mass_kernel κ)) (fun _ => ⟨0⟩)
    have hhθ' : ∀ u, h (θ u) = mass (κ u) w₀ := fun u => congrFun hhθ u
    -- one event and one function, read from (l, stages)
    let V : Set (Bits × (ℕ → A × Bits)) := {p | (evn p.1, fun j => b (p.2 j).1) ∈ D'}
    have hV : MeasurableSet V := ((measurable_evn.comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun j => hb.comp ((measurable_pi_apply j).comp measurable_snd).fst)) hD'
    let W : Set (Bits × (ℕ → A × Bits)) := {p | pre w₀.length (evn (odd p.1)) = w₀}
    have hW' : MeasurableSet W :=
      (measurable_evn.comp (measurable_odd.comp measurable_fst)) (measurableSet_word w₀)
    let H : Bits × (ℕ → A × Bits) → ℝ≥0∞ := fun p => ENNReal.ofReal (h (evn p.1))
    have hH : Measurable H := (hh.comp (measurable_evn.comp measurable_fst)).ennreal_ofReal
    have inD : ∀ z : Ω × (ℕ → A × Bits), (l z.1, z.2) ∈ V ↔ (t z.1, fun j => b (z.2 j).1) ∈ D := by
      intro z
      have : (evn (l z.1), fun j => b (z.2 j).1) = Θ (t z.1, fun j => b (z.2 j).1) := by
        simp [l, Θ]
      change (evn (l z.1), fun j => b (z.2 j).1) ∈ Θ '' D ↔ _
      rw [this, hΘ.injective.mem_set_image]
    have hran : ∀ᵐ s ∂N, lim (fun j => θ (g' j s).1) ∈ range θ := by
      have hR : MeasurableSet {x : Bits | evn x ∈ range θ} := measurable_evn hθ.measurableSet_range
      have h1 := (ae_map_iff hl.aemeasurable hR).2
        (Eventually.of_forall fun ω => ⟨t ω, by simp [l]⟩ : ∀ᵐ ω ∂P, _)
      rw [← hylaw] at h1
      filter_upwards [(ae_map_iff hy.aemeasurable hR).1 h1] with s hs
      have : evn (y s) = lim fun j => θ (g' j s).1 := by
        have e : ∀ j, evn (l' j s) = θ (g' j s).1 := fun j => by simp [l']
        simp only [← e]; rfl
      rw [← this]; exact hs
    have key : N {s | (y s, z' s) ∈ V ∧ (y s, z' s) ∈ W} = ∫⁻ s in {s | (y s, z' s) ∈ V}, H (y s, z' s) ∂N := by
      have e1 : ∀ s, evn (y s) = lim fun j => θ (g' j s).1 := fun s => by
        have e : ∀ j, evn (l' j s) = θ (g' j s).1 := fun j => by simp [l']
        simp only [← e]; rfl
      have e2 : ∀ s, evn (odd (y s)) = lim fun j => evn (x' j s) := fun s => by
        have e : ∀ j, evn (odd (l' j s)) = evn (x' j s) := fun j => by simp [l']
        simp only [← e]; rfl
      have hln := limit_neutral (fun j => (hm j).1) (fun j => (hm j).2.1) hθm (κ := κ)
        (fun u => by simp [θ]) hset hran w₀ (fun D₁ hD₁ j => ?_) hhθ' hD'
      · have e3 : ({s | (y s, z' s) ∈ V} : Set S) =ᵐ[N]
            {s | (lim fun j => θ (g' j s).1, fun j => (g' j s).2) ∈ D'} := by
          filter_upwards [hread] with s hs
          have : (fun j => b (a' j s)) = fun j => (g' j s).2 := funext fun j => (hs j).1
          change ((evn (y s), fun j => b (a' j s)) ∈ D') = _
          rw [e1, this]
        have e4 : ({s | (y s, z' s) ∈ V ∧ (y s, z' s) ∈ W} : Set S) =ᵐ[N]
            {s | (lim fun j => θ (g' j s).1, fun j => (g' j s).2) ∈ D' ∧
              pre w₀.length (lim fun j => evn (x' j s)) = w₀} := by
          filter_upwards [e3] with s hs
          have h5 : ((y s, z' s) ∈ W) = (pre w₀.length (lim fun j => evn (x' j s)) = w₀) := by
            change (pre w₀.length (evn (odd (y s))) = w₀) = _
            rw [e2]
          exact congrArg₂ And hs h5
        rw [measure_congr e4, hln, setLIntegral_congr e3]
        refine lintegral_congr fun s => ?_
        simp only [H, e1]
      · refine (hcond D₁ hD₁ j _ (measurable_evn (measurableSet_word w₀))).trans ?_
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        have h6 := condDistrib_neutral ht he (hb.comp (ha (r j)))
          (neutral_stage ht he (fun j => hb.comp (ha j)) hq (r j)) (hx (r j)) hcE.measurable
          (fun ω => by simp [x])
        have hgl : N.map (g' j) = P.map fun ω => (t ω, b (a (r j) ω)) := by
          have h7 := congrArg (Measure.map fun p : ((T × B) × Bits) × A => p.1.1) (hlaw j)
          rwa [Measure.map_map measurable_fst.fst (((hm j).1.prodMk (hm j).2.1).prodMk (hm j).2.2),
            Measure.map_map measurable_fst.fst
              (((hg (r j)).prodMk (hx (r j))).prodMk (ha (r j)))] at h7
        have h6' : ∀ᵐ u ∂N.map (g' j), ∀ F, MeasurableSet F →
            condDistrib (x (r j)) (fun ω => (t ω, b (a (r j) ω))) P u (evn ⁻¹' F) =
              q u.1 (cE ⁻¹' F) := by rw [hgl]; exact h6
        filter_upwards [ae_of_ae_map (hm j).1.aemeasurable h6'] with s hs
        rw [hs _ (measurableSet_word w₀)]
        exact (Kernel.map_apply' q hcE.measurable _ (measurableSet_word w₀)).symm
    have lhs : Q.map (fun z => ((t z.1, fun j => b (z.2 j).1), e z.1))
        (D ×ˢ (cE ⁻¹' {x | pre w₀.length x = w₀})) = N {s | (y s, z' s) ∈ V ∧ (y s, z' s) ∈ W} := by
      rw [Measure.map_apply hall (hD.prod hW)]
      have h1 := congrArg (fun μ => μ (V ∩ W)) hQ2
      simp only [Measure.map_apply hlz (hV.inter hW'), Measure.map_apply hyz (hV.inter hW')] at h1
      refine Eq.trans (congrArg Q ?_) h1
      ext z
      simp only [mem_preimage, mem_prod, mem_inter_iff, inD]
      refine and_congr_right fun _ => ?_
      change pre w₀.length (cE (e z.1)) = w₀ ↔ pre w₀.length (evn (odd (l z.1))) = w₀
      simp [l]
    rw [lhs, key, Measure.compProd_apply_prod hD hW,
      setLIntegral_map hD (((q.comap Prod.fst measurable_fst).measurable_coe hW)) htb]
    have h1 : ∫⁻ p in V, H p ∂N.map (fun s => (y s, z' s)) =
        ∫⁻ s in {s | (y s, z' s) ∈ V}, H (y s, z' s) ∂N := setLIntegral_map hV hH hyz
    have h2 : ∫⁻ p in V, H p ∂Q.map (fun z => (l z.1, z.2)) =
        ∫⁻ z in {z | (l z.1, z.2) ∈ V}, H (l z.1, z.2) ∂Q := setLIntegral_map hV hH hlz
    rw [← h1, ← hQ2, h2]
    have h3 : {z : Ω × (ℕ → A × Bits) | (l z.1, z.2) ∈ V} =
        (fun z => (t z.1, fun j => b (z.2 j).1)) ⁻¹' D := by ext z; exact inD z
    rw [h3]
    refine lintegral_congr fun z => ?_
    have h4 : evn (l z.1) = θ (t z.1) := by simp [l]
    simp only [H, h4, hhθ']
    exact (ofReal_measureReal (μ := κ (t z.1))).trans
      (Kernel.map_apply' q hcE.measurable _ (measurableSet_word w₀))

#print axioms neutral_coupling
end CriticalFK.P1382
