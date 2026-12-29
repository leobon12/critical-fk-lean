import CriticalFK.P1192Frames
import CriticalFK.P1192Mapping
import CriticalFK.P1192Entries
import CriticalFK.P1192World
import CriticalFK.P564Tapes

/-! P1192: from the convergence of every entry and of the labels of the pools to the limit law of the
scaled header, which has regular values. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BoundedContinuousFunction ENNReal
namespace CriticalFK.P1192
open I01 P564

theorem read_fresh (c : FiniteChartCode) (b : Option (Fin c.blocks)) (i : ℕ) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (h : (cutRead c b i x P m).1.1 = true) (k : ℕ) :
    (cutRead c b i x P m).1.2.2.1 k = .inl () := by
  simp only [cutRead, signedMode] at h ⊢
  cases hd : cutEntry c x P m b i with
  | none => rfl
  | some d =>
    simp only [hd, Option.map_some, Option.getD_some, callerMode] at h ⊢
    split_ifs at h ⊢
    rfl

section
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ)
  (s : ChartScales)

/-- The labels of the living pools have the limit law ρ along all keys. -/
structure PoolLaw (ρ : Measure World) : Prop where
  prob : IsProbabilityMeasure ρ
  good : ∀ a, PoolLives p c bound s a → ∀ᵐ w ∂ρ, Function.Injective (w.1 a) ∧
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ k, w.1 a k ∈ Ioo u v
  free : ∀ a, PoolLives p c bound s a → ∀ k, (a,k+1) ∉ c.key.marks → ∀ u, ρ {w | w.1 a k = u} = 0
  limit : ∀ κ, AlongKeys p c bound s κ → ∀ f : World →ᵇ ℝ, Tendsto (fun j =>
    ∫ z, f (World.only {a | PoolLives p c bound s a} (world c (p.finite j z.1) (p.scale j) z.2))
      ∂givenKey p c bound j (κ j)) atTop (𝓝 (∫ w, f w ∂ρ))

variable {p c bound s}

theorem given_probability (hfin : ∀ j, IsFiniteMeasure (finiteChartMeasure p c bound j))
    {κ : ℕ → RawChartKey c} (hκ : AlongKeys p c bound s κ) :
    ∃ N, ∀ j ≥ N, IsProbabilityMeasure (givenKey p c bound j (κ j)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hκ.1
  refine ⟨N,fun j hj => ?_⟩
  have := hfin j
  exact ProbabilityTheory.cond_isProbabilityMeasure (hN j hj).1

theorem sample_world (hp : ∀ j, Measurable (p.finite j)) (hcb : ChartCutBorel) (j : ℕ) :
    Measurable fun z : Ω × MosaicMarks => world c (p.finite j z.1) (p.scale j) z.2 :=
  (world_measurable hcb c (p.scale j)).comp (((hp j).comp measurable_fst).prodMk measurable_snd)

/-- A label which stays away from u does not hit u in the limit. -/
theorem avoid_of_margin (hfin : ∀ j, IsFiniteMeasure (finiteChartMeasure p c bound j))
    (hp : ∀ j, Measurable (p.finite j)) (hcb : ChartCutBorel) {ρ : Measure World} (hρ : PoolLaw p c bound s ρ)
    {κ : ℕ → RawChartKey c} (hκ : AlongKeys p c bound s κ) {a : S12.Address}
    (ha : PoolLives p c bound s a) {k : ℕ} {u ε : ℝ} (hε : 0 < ε)
    (h : Surely p c bound s fun j z => ε ≤ |poolLabel (p.finite j z.1) a k - u|) :
    ∀ᵐ w ∂ρ, w.1 a k ≠ u := by
  have := hρ.prob
  let f0 : World → ℝ := fun w => max 0 (1 - |w.1 a k - u| / ε)
  have hc : Continuous f0 := by
    have : Continuous fun w : World => w.1 a k :=
      (continuous_apply k).comp ((continuous_apply a).comp continuous_fst)
    fun_prop
  have h0 : ∀ w, 0 ≤ f0 w := fun w => le_max_left _ _
  have h1 : ∀ w, f0 w ≤ 1 := fun w => max_le zero_le_one (by
    have : 0 ≤ |w.1 a k - u| / ε := by positivity
    linarith)
  let f : World →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f0 hc 1 fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 w)]; exact h1 w
  let A := {a | PoolLives p c bound s a}
  let S : ℕ → Set (Ω × MosaicMarks) := fun j => {z | ¬ ε ≤ |poolLabel (p.finite j z.1) a k - u|}
  have hW := sample_world hp hcb (c := c)
  have hS : ∀ j, MeasurableSet (S j) := fun j => by
    have hm : Measurable fun z : Ω × MosaicMarks => |poolLabel (p.finite j z.1) a k - u| := by
      have := (measurable_pi_apply k).comp ((measurable_pi_apply a).comp (measurable_fst.comp (hW j)))
      exact continuous_abs.measurable.comp (this.sub_const u)
    exact (measurableSet_le measurable_const hm).compl
  obtain ⟨N,hN⟩ := given_probability hfin hκ
  have hle : ∀ᶠ j in atTop, ∫ z, f (World.only A (world c (p.finite j z.1) (p.scale j) z.2)) ∂givenKey p c bound j (κ j) ≤
      (givenKey p c bound j (κ j)).real (S j) := by
    filter_upwards [eventually_ge_atTop N] with j hj
    have := hN j hj
    rw [← integral_indicator_one (hS j)]
    refine integral_mono_of_nonneg (.of_forall fun z => h0 _)
      ((integrable_const (1:ℝ)).indicator (hS j)) (.of_forall fun z => ?_)
    have e : (World.only A (world c (p.finite j z.1) (p.scale j) z.2)).1 a k = poolLabel (p.finite j z.1) a k := by
      have haA : a ∈ A := ha
      simp only [World.only, haA, ite_true]; rfl
    change max 0 (1 - |(World.only A (world c (p.finite j z.1) (p.scale j) z.2)).1 a k - u| / ε) ≤ _
    rw [e]
    by_cases hz : z ∈ S j
    · rw [indicator_of_mem hz]
      have : 0 ≤ |poolLabel (p.finite j z.1) a k - u| / ε := by positivity
      exact max_le zero_le_one (by simp only [Pi.one_apply]; linarith)
    · rw [indicator_of_notMem hz]
      have h2 : ε ≤ |poolLabel (p.finite j z.1) a k - u| := not_not.1 hz
      exact max_le le_rfl (sub_nonpos.2 ((one_le_div hε).2 h2))
  have hz : Tendsto (fun j => (givenKey p c bound j (κ j)).real (S j)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h κ hκ)
  have hi : ∫ w, f w ∂ρ ≤ 0 := le_of_tendsto_of_tendsto (hρ.limit κ hκ f) hz hle
  have hi0 : ∫ w, f w ∂ρ = 0 := le_antisymm hi (integral_nonneg h0)
  have := (integral_eq_zero_iff_of_nonneg h0 (f.integrable ρ)).1 hi0
  filter_upwards [this] with w hw hu
  have h2 : f0 w = 0 := hw
  simp [f0, hu] at h2

/-- **Assembly.** -/
theorem fixed_of_frames (hfin : ∀ j, IsFiniteMeasure (finiteChartMeasure p c bound j))
    (hp : ∀ j, Measurable (p.finite j)) (hcb : ChartCutBorel) (hH : ∀ j, Measurable (headerAt p c j))
    {G₀ : Option (Fin c.blocks) → ℕ → EntryFrame} (hG₀ : ∀ b i, GoodEntry p c bound s (G₀ b i))
    (hL₀ : ∀ b i, EntryLimit p c bound s (cutRead c b i) (G₀ b i))
    {ρ : Measure World} (hρ : PoolLaw p c bound s ρ)
    {κ₀ : ℕ → RawChartKey c} (h0 : AlongKeys p c bound s κ₀) :
    ∃ q : Measure ScaledHeader, IsProbabilityMeasure q ∧ (∀ᵐ h ∂q, RegularHeader h) ∧
      ∀ a, AlongKeys p c bound s a → FixedLimit p c bound a q := by
  obtain ⟨_,_,_⟩ := good_scaled
  have := hρ.prob
  let G : Option (Fin c.blocks) → ℕ → EntryFrame := fun b i => (G₀ b i).withCoin (b.map Fin.val,i)
  have hG : ∀ b i, GoodEntry p c bound s (G b i) := hG₀
  have hL : ∀ b i, EntryLimit p c bound s (cutRead c b i) (G b i) := fun b i ε hε K κ hκ =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL₀ b i ε hε K κ hκ)
      (fun _ => zero_le) fun j => measure_mono fun z hz hz' => hz (near_withCoin _ hz')
  have hF := limitHeader_measurable c.blocks G
  have harc : ∀ b i, (G b i).present = true → (G b i).fresh = false → (G b i).Arc :=
    fun b i a1 a2 => ((hG b i a1).2 a2).1
  have hae : ∀ᵐ w ∂ρ, ∀ b i, Avoids (G b i) w ∧ Fills (G b i) w := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun i => ?_
    by_cases q : (G b i).present = true ∧ (G b i).fresh = false
    swap
    · exact .of_forall fun w => ⟨fun a1 a2 => absurd ⟨a1,a2⟩ q,fun a1 a2 => absurd ⟨a1,a2⟩ q⟩
    obtain ⟨-,hlive,hmar⟩ := (hG b i q.1).2 q.2
    have hk : ∀ᵐ w ∂ρ, ∀ k, w.1 (G b i).pool k ≠ (G b i).lo ∧ w.1 (G b i).pool k ≠ (G b i).hi := by
      refine ae_all_iff.2 fun k => ?_
      by_cases hm : ((G b i).pool,k+1) ∈ c.key.marks
      · obtain ⟨ε,hε,h⟩ := hmar k hm
        have mono : ∀ A : ℕ → Ω × MosaicMarks → Prop, (∀ j z,
            (ε ≤ |poolLabel (p.finite j z.1) (G b i).pool k - (G b i).lo| ∧
              ε ≤ |poolLabel (p.finite j z.1) (G b i).pool k - (G b i).hi|) → A j z) →
            Surely p c bound s A := fun A hA κ hκ =>
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h κ hκ) (fun _ => zero_le)
            fun j => measure_mono fun z hz hz' => hz (hA j z hz')
        exact (avoid_of_margin hfin hp hcb hρ h0 hlive hε (mono _ fun j z h => h.1)).and
          (avoid_of_margin hfin hp hcb hρ h0 hlive hε (mono _ fun j z h => h.2))
      · exact (measure_eq_zero_iff_ae_notMem.1 (hρ.free _ hlive k hm _)).and
          (measure_eq_zero_iff_ae_notMem.1 (hρ.free _ hlive k hm _))
    filter_upwards [hk, hρ.good _ hlive] with w w1 w2
    exact ⟨fun _ _ => ⟨w1,w2.1⟩,fun _ _ => w2.2⟩
  refine ⟨ρ.map (limitHeader c.blocks G),
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance,?_,fun a ha f => ?_⟩
  · refine (ae_map_iff hF.aemeasurable regularHeader_measurable).2 ?_
    filter_upwards [hae] with w hw i
    exact frame_regular (fun h => ⟨(hG none i h).1,fun h' => harc none i h h'⟩) (hw none i).1 (hw none i).2
  obtain ⟨N,hN⟩ := given_probability hfin ha
  let A := {a | PoolLives p c bound s a}
  let E : (Option (Fin c.blocks) × ℕ) × ℕ → ℕ → Set (Ω × MosaicMarks) := fun e j =>
    {z | ¬ EntryNear (1 / ((e.2:ℝ) + 1)) e.2 (p.scale j) (world c (p.finite j z.1) (p.scale j) z.2)
      (cutRead c e.1.1 e.1.2 (p.finite j z.1) (p.scale j) z.2) (G e.1.1 e.1.2)}
  have hE : ∀ e, Tendsto (fun j => givenKey p c bound (j+N) (a (j+N)) (E e (j+N))) atTop (𝓝 0) :=
    fun e => (tendsto_add_atTop_iff_nat N).2 (hL e.1.1 e.1.2 _ (by positivity) e.2 a ha)
  refine (tendsto_add_atTop_iff_nat N).1 (law_of_readings
    (ν := fun j => givenKey p c bound (j+N) (a (j+N))) (fun j => hN _ (Nat.le_add_left _ _))
    (W := fun j z => World.only A (world c (p.finite (j+N) z.1) (p.scale (j+N)) z.2))
    (fun j => (only_measurable A).comp (sample_world hp hcb _))
    hρ.prob (fun f => (tendsto_add_atTop_iff_nat N).2 (hρ.limit a ha f))
    (H := fun j z => fixedScale (p.scale (j+N)) (headerAt p c (j+N) z))
    (fun j => (fixedScale_measurable _).comp (hH _)) hF ?_
    (E := fun n j => ⋃ e ∈ (Encodable.decode n : Option ((Option (Fin c.blocks) × ℕ) × ℕ)), E e (j+N))
    (fun n => ?_) ?_ f)
  · filter_upwards [hae] with w hw
    have key := fun b i => frame_tendsto (l := 𝓝 w) (W := id) (harc b i) (hw b i).1 tendsto_id
    refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun b =>
      tendsto_pi_nhds.2 fun i => ?_) (tendsto_pi_nhds.2 fun i => (key none i).1)) tendsto_const_nhds)
      (tendsto_pi_nhds.2 fun i => (key none i).2)
    by_cases h : b < c.blocks
    · simp only [h, dite_true]; exact (key _ i).1
    · simp only [h, dite_false]; exact tendsto_const_nhds
  · cases Encodable.decode (α := (Option (Fin c.blocks) × ℕ) × ℕ) n with
    | none => simp
    | some e => simpa using hE e
  · filter_upwards [hae] with w hw l l1 l2 l3
    have near : ∀ b i (n : ℕ), ∀ᶠ e in l, EntryNear (1 / ((n:ℝ) + 1)) n (p.scale (e.1+N))
        (world c (p.finite (e.1+N) e.2.1) (p.scale (e.1+N)) e.2.2)
        (cutRead c b i (p.finite (e.1+N) e.2.1) (p.scale (e.1+N)) e.2.2) (G b i) := fun b i n => by
      filter_upwards [l3 (Encodable.encode (((b,i),n) : (Option (Fin c.blocks) × ℕ) × ℕ))] with e he
      by_contra hc
      refine he (mem_iUnion₂.2 ⟨((b,i),n),?_,hc⟩)
      rw [Encodable.encodek]; rfl
    have key := fun b i => entry_tendsto (l := l) (harc b i) (hw b i).1 l2
      (V := fun e => world c (p.finite (e.1+N) e.2.1) (p.scale (e.1+N)) e.2.2) (fun x => rfl)
      (fun a1 a2 x => by
        funext k
        have hl : (G b i).pool ∈ A := ((hG b i a1).2 a2).2.1
        simp only [World.only, hl, ite_true])
      (e := fun e => cutRead c b i (p.finite (e.1+N) e.2.1) (p.scale (e.1+N)) e.2.2)
      (P := fun e => p.scale (e.1+N))
      (fun x => by
        cases b with
        | none => rfl
        | some b =>
          change _ = (if h : b.val < c.blocks then _ else false)
          rw [dite_eq_left b.isLt]
          rfl) (fun x => orderOf_read _ _ _) (fun x hx k => read_fresh c b i _ _ _ hx k) (near b i)
    refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun b =>
      tendsto_pi_nhds.2 fun i => ?_) (tendsto_pi_nhds.2 fun i => (key none i).1))
        (tendsto_pi_nhds.2 fun i => (key none i).2.1)) (tendsto_pi_nhds.2 fun i => (key none i).2.2)
    by_cases h : b < c.blocks
    · simp only [limitHeader, h, dite_true]
      refine (key (some ⟨b,h⟩) i).1.congr fun e => ?_
      simp only [fixedScale, headerAt, finiteRest, outsideOf, h, dite_true]
      rfl
    · simp only [limitHeader, h, dite_false]
      refine tendsto_const_nhds.congr fun e => ?_
      simp only [fixedScale, headerAt, finiteRest, outsideOf, h, dite_false]

/-- Without any key sequence there is nothing to prove. -/
theorem fixed_of_empty (h : ¬ ∃ κ, AlongKeys p c bound s κ) :
    ∃ q : Measure ScaledHeader, IsProbabilityMeasure q ∧ (∀ᵐ h ∂q, RegularHeader h) ∧
      ∀ a, AlongKeys p c bound s a → FixedLimit p c bound a q := by
  refine ⟨Measure.dirac (limitHeader c.blocks (fun _ _ => noFrame) (fun _ _ => 0,fun _ => false)),inferInstance,
    ?_,fun a ha => absurd ⟨a,ha⟩ h⟩
  exact (ae_dirac_iff regularHeader_measurable).2 (noFrame_regular _ _)

end
#print axioms fixed_of_frames
#print axioms fixed_of_empty
end CriticalFK.P1192
