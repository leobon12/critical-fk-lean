import CriticalFK.P1300Weak

/-! P1300, general part: masses of atoms near a point of the macroscopic space. Two families of
masses which have limits relative to ONE weight have a quotient with a limit, and this gives
closeness in total variation. No positivity or finiteness of the weights is needed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal BigOperators
namespace CriticalFK.P1300

variable {K M : Type} [TopologicalSpace M]

/-- Near every point of U the mass is ρ(macro) times the weight, up to a vanishing factor,
for all keys which are allowed. -/
def AtomLimit (ok : ℕ → K → Prop) (π : ℕ → K → M) (m w : ℕ → K → ℝ) (ρ : M → ℝ) (U : Set M) :
    Prop :=
  ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, ∀ k, ok j k → π j k ∈ V → |m j k - ρ (π j k) * w j k| ≤ η j * w j k

variable {ok : ℕ → K → Prop} {π : ℕ → K → M} {m m' w w' : ℕ → K → ℝ} {ρ ρ' : M → ℝ}
  {U U' : Set M}

theorem AtomLimit.mono (h : AtomLimit ok π m w ρ U) (hU : U' ⊆ U) : AtomLimit ok π m w ρ U' :=
  fun s hs => h s (hU hs)

/-- A continuous function is bounded near a point of an open set. -/
theorem bound_near (hU : IsOpen U) (hρ : ContinuousOn ρ U) {s : M} (hs : s ∈ U) :
    ∃ V, IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧ ∀ t ∈ V, |ρ t| ≤ |ρ s| + 1 := by
  have h : {t | |ρ t| < |ρ s| + 1} ∩ U ∈ 𝓝 s := inter_mem
    ((hρ.continuousAt (hU.mem_nhds hs)).abs (Iio_mem_nhds (lt_add_one _))) (hU.mem_nhds hs)
  obtain ⟨V, hV, hVo, hsV⟩ := mem_nhds_iff.1 h
  exact ⟨V, hVo, hsV, fun t ht => (hV ht).2, fun t ht => (hV ht).1.le⟩

theorem AtomLimit.mul (h : AtomLimit ok π m w ρ U) (h' : AtomLimit ok π m' w' ρ' U)
    (hU : IsOpen U) (hρ : ContinuousOn ρ U) (hρ' : ContinuousOn ρ' U)
    (hw : ∀ j k, 0 ≤ w j k) (hw' : ∀ j k, 0 ≤ w' j k) :
    AtomLimit ok π (fun j k => m j k * m' j k) (fun j k => w j k * w' j k)
      (fun s => ρ s * ρ' s) U := by
  intro s hs
  obtain ⟨V, hV, hsV, η, hη, hc⟩ := h s hs
  obtain ⟨V', hV', hsV', η', hη', hc'⟩ := h' s hs
  obtain ⟨W, hW, hsW, -, hb⟩ := bound_near hU hρ hs
  obtain ⟨W', hWo', hsW', -, hb'⟩ := bound_near hU hρ' hs
  refine ⟨V ∩ V' ∩ (W ∩ W'), (hV.inter hV').inter (hW.inter hWo'), ⟨⟨hsV, hsV'⟩, hsW, hsW'⟩,
    fun j => η j * (|ρ' s| + 1 + η' j) + (|ρ s| + 1) * η' j, ?_, ?_⟩
  · simpa using (hη.mul (tendsto_const_nhds.add hη')).add (tendsto_const_nhds.mul hη')
  filter_upwards [hc, hc'] with j h1 h2 k hk hp
  have a1 := h1 k hk hp.1.1
  have a2 := h2 k hk hp.1.2
  have b1 := hb _ hp.2.1
  have b2 := hb' _ hp.2.2
  have w1 := hw j k
  have w2 := hw' j k
  set r := ρ (π j k)
  set r' := ρ' (π j k)
  have c2 : |m' j k| ≤ (|ρ' s| + 1 + η' j) * w' j k := by
    calc |m' j k| = |(m' j k - r' * w' j k) + r' * w' j k| := by ring_nf
      _ ≤ |m' j k - r' * w' j k| + |r' * w' j k| := abs_add_le _ _
      _ ≤ η' j * w' j k + (|ρ' s| + 1) * w' j k := by
          rw [abs_mul, abs_of_nonneg w2]
          exact add_le_add a2 (mul_le_mul_of_nonneg_right b2 w2)
      _ = _ := by ring
  calc |m j k * m' j k - r * r' * (w j k * w' j k)|
      = |(m j k - r * w j k) * m' j k + r * w j k * (m' j k - r' * w' j k)| := by ring_nf
    _ ≤ |m j k - r * w j k| * |m' j k| + |r| * w j k * |m' j k - r' * w' j k| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg w1]
    _ ≤ (η j * w j k) * ((|ρ' s| + 1 + η' j) * w' j k) +
          (|ρ s| + 1) * w j k * (η' j * w' j k) := by
        refine add_le_add (mul_le_mul a1 c2 (abs_nonneg _) ((abs_nonneg _).trans a1)) ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right b1 w1) a2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem AtomLimit.prod {ι : Type} (I : Finset ι) {m w : ι → ℕ → K → ℝ} {ρ : ι → M → ℝ}
    (hU : IsOpen U) (h : ∀ i, AtomLimit ok π (m i) (w i) (ρ i) U)
    (hρ : ∀ i, ContinuousOn (ρ i) U) (hw : ∀ i j k, 0 ≤ w i j k) :
    AtomLimit ok π (fun j k => ∏ i ∈ I, m i j k) (fun j k => ∏ i ∈ I, w i j k)
      (fun s => ∏ i ∈ I, ρ i s) U := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro s _
    exact ⟨univ, isOpen_univ, mem_univ _, fun _ => 0, tendsto_const_nhds, by simp⟩
  | insert a I ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih hU (hρ a) (continuousOn_finsetProd _ fun i _ => hρ i) (hw a)
      fun j k => Finset.prod_nonneg fun i _ => hw i j k

/-- Atoms to sets: on a set of atoms where the two masses agree up to ε r{k}. -/
theorem sum_close [MeasurableSpace K] [Countable K] [MeasurableSingletonClass K]
    (κ r : Measure K) [IsFiniteMeasure κ] [IsFiniteMeasure r] {G : K → ℝ} {C ε : ℝ} (S : Set K)
    (hG : ∀ k ∈ S, |G k| ≤ C) (h : ∀ k ∈ S, |κ.real {k} - G k * r.real {k}| ≤ ε * r.real {k}) :
    |κ.real S - ∫ k in S, G k ∂r| ≤ ε * r.real S := by
  have hS : S.Countable := S.to_countable
  have hG' : IntegrableOn G S r := by
    refine Integrable.mono' (integrable_const C) (measurable_of_countable G).aestronglyMeasurable ?_
    exact (ae_restrict_iff' hS.measurableSet).2 (.of_forall fun k hk => hG k hk)
  have e : ∀ μ : Measure K, IsFiniteMeasure μ → μ.real S = ∑' k : S, μ.real {k.1} ∧
      Summable fun k : S => μ.real {k.1} := by
    intro μ _
    have h4 : HasSum (fun k : S => μ {k.1}) (μ S) := by
      have := measure_iUnion (μ := μ) (f := fun k : S => {k.1})
        (fun a b hab => by simpa [Subtype.ext_iff] using hab) fun _ => measurableSet_singleton _
      rw [iUnion_of_singleton_coe] at this
      rw [this]; exact ENNReal.summable.hasSum
    have hn : ∑' k : S, μ {k.1} ≠ ∞ := by rw [h4.tsum_eq]; exact measure_ne_top _ _
    refine ⟨?_, (ENNReal.hasSum_toReal hn).summable⟩
    rw [measureReal_def, ← h4.tsum_eq]
    exact ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hn)
  obtain ⟨e1, s1⟩ := e κ inferInstance
  obtain ⟨e2, s2⟩ := e r inferInstance
  have e3 : ∫ k in S, G k ∂r = ∑' k : S, G k.1 * r.real {k.1} := by
    rw [setIntegral_countable _ hS hG']
    exact tsum_congr fun k => by rw [smul_eq_mul, mul_comm]
  have s4 : Summable fun k : S => κ.real {k.1} - G k.1 * r.real {k.1} :=
    Summable.of_norm_bounded (s2.mul_left ε) fun k => h k.1 k.2
  have s3 : Summable fun k : S => G k.1 * r.real {k.1} := by simpa using s1.sub s4
  rw [e1, e2, e3, ← s1.tsum_sub s3, ← tsum_mul_left, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (s2.mul_left ε).hasSum fun k => h k.1 k.2

end CriticalFK.P1300
