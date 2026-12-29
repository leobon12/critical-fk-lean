import CriticalFK.P53Transfer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01

def PairIntegrable {U : Window} (P : Measure (Fld U)) (φ : C(ℂ, ℝ)) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ h ∂P,
    Integrable (fun z => φ z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) ∧
    Integrable (fun z => φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
      ε ^ 2 * Real.exp (2 * quantumCircle h z ε))

theorem local_tested (hE : E2_1) (hSH : U2_1_SHZero) {U V : Window}
    {P : Measure (Fld U)} [IsProbabilityMeasure P] (HAC : LocalAC U P)
    {ρ : Test V} (H : PinnedAC P V ρ) (hV : Bornology.IsBounded (points V))
    (hne : (points V).Nonempty) (φ : C(ℂ, ℝ)) (hφ : TestIn V φ) :
    TestedLimits P id φ ∧ PairIntegrable P φ := by
  have ht := pinnedAC_tested hE hSH H hV hne φ hφ
  have hr : ∀ᵐ h ∂P, critPair φ (restrictField V h) = critPair φ h := by
    filter_upwards [localAC_criticalChaos_restrict hE HAC H.1] with h hh
    dsimp only [critPair]
    rw [hh, MoT.S03A2.integral_restrict_tsupport hφ.2]
  have hp := pair_restrict H.1 φ hφ
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply ht.near.congr' _ hr
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 2 by norm_num)),
      self_mem_nhdsWithin] with γ hg hγ
    filter_upwards [localAC_areaGood HAC ⟨hg, hγ⟩] with h hh
    dsimp only [nearPair, id_eq]
    rw [normalizedChaos_restrict H.1 hh, MoT.S03A2.integral_restrict_tsupport hφ.2]
  · exact ht.derivative.congr' (hp.mono fun ε he => ae_of_all _ fun h => (he h).2) hr
  · exact ht.sh.congr' (hp.mono fun ε he => ae_of_all _ fun h => by
      dsimp only [shPair, id_eq]
      rw [(he h).1]) (hr.mono fun _ he => congrArg (Real.sqrt (2 / Real.pi) * ·) he)
  · exact ht.zero.congr' (hp.mono fun ε he => ae_of_all _ fun h => (he h).1) EventuallyEq.rfl
  · filter_upwards [P42.eventually_fit hφ.1 hφ.2, self_mem_nhdsWithin] with ε he hp
    filter_upwards [pinnedAC_circleGood H hV hne] with h hh
    have hi := circleGood_pair_integrable hh φ hφ hp
      (fun z hz => (Metric.closedBall_subset_closedBall
        (by linarith [show 0 < ε from hp] : ε ≤ 2 * ε)).trans (he z hz))
    have ha : (fun z => φ z * ε ^ 2 * Real.exp (2 * quantumCircle (restrictField V h) z ε)) =
        (fun z => φ z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) := by
      funext z
      by_cases hz : z ∈ tsupport φ
      · rw [MoT.S03A2.qc_window H.1 h hp (he z hz)]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    have hd : (fun z => φ z * (2 * Real.log (1 / ε) - quantumCircle (restrictField V h) z ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle (restrictField V h) z ε)) =
        (fun z => φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) := by
      funext z
      by_cases hz : z ∈ tsupport φ
      · rw [MoT.S03A2.qc_window H.1 h hp (he z hz)]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    rwa [ha, hd] at hi

theorem tendstoInMeasure_finsetSum {Ω ι κ : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    (s : Finset κ) {f : κ → ι → Ω → ℝ} {F : κ → Ω → ℝ}
    (hm : ∀ k ∈ s, ∀ i, AEMeasurable (f k i) P)
    (H : ∀ k ∈ s, TendstoInMeasure P (f k) l (F k)) :
    TendstoInMeasure P (fun i ω => ∑ k ∈ s, f k i ω) l (fun ω => ∑ k ∈ s, F k ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInMeasure_constant (l := l) (measurable_const (a := (0 : ℝ))).aemeasurable
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hms : ∀ j ∈ s, ∀ i, AEMeasurable (f j i) P :=
      fun j hj => hm j (Finset.mem_insert_of_mem hj)
    have Hs : ∀ j ∈ s, TendstoInMeasure P (f j) l (F j) :=
      fun j hj => H j (Finset.mem_insert_of_mem hj)
    have HI := ih hms Hs
    exact tendstoInMeasure_binop (f := f k) (g := fun i ω => ∑ j ∈ s, f j i ω)
      (F := F k) (G := fun ω => ∑ j ∈ s, F j ω) (hm k (Finset.mem_insert_self k s))
      (fun i => by
        convert Finset.aemeasurable_sum s (fun j hj => hms j hj i) using 1
        ext ω
        exact (Finset.sum_apply ω s (fun j => f j i)).symm)
      (H k (Finset.mem_insert_self k s)) HI
      (b := fun p => p.1 + p.2) (continuous_fst.add continuous_snd)

theorem bounded_patches {U : Window} {P : Measure (Fld U)} (H : LocalAC U P) :
    ∀ x ∈ points U, ∃ (V : Window) (ρ : Test V), x ∈ points V ∧
      Bornology.IsBounded (points V) ∧ PinnedAC P V ρ := by
  intro x hx
  obtain ⟨W, ρ, hxW, hW, -⟩ := (P40.D2_1_of U P).mp H x hx
  let V := W ⊓ diskWindow x 1
  have hxV : x ∈ points V := ⟨hxW, Metric.mem_ball_self zero_lt_one⟩
  exact ⟨V, unitTest V, hxV, Metric.isBounded_ball.subset inter_subset_right,
    P54.pinnedAC_mono hW inf_le_left _ (Lib.N25_2Pin.mass_unitTest ⟨x, hxV⟩)⟩

theorem sum_tested {ι : Type} [Fintype ι] {U : Window} {P : Measure (Fld U)}
    [IsProbabilityMeasure P] (φ : C(ℂ, ℝ)) (ψ : ι → C(ℂ, ℝ))
    (hψ : ∀ i, TestIn U (ψ i)) (hs : ∀ z, φ z = ∑ i, ψ i z)
    (H : ∀ i, TestedLimits P id (ψ i) ∧ PairIntegrable P (ψ i)) :
    TestedLimits P id φ ∧ PairIntegrable P φ := by
  have hint (μ : Measure ℂ) (hμ : LocalMeasure U μ) :
      (∫ z, φ z ∂μ) = ∑ i, ∫ z, ψ i z ∂μ := by
    rw [← integral_finsetSum _ fun i _ => MoT.S03A2.integrable_cc
      (ψ i).continuous (hψ i).1 Subset.rfl (hμ.2 _ (hψ i).1 (hψ i).2)]
    exact integral_congr_ae (ae_of_all _ hs)
  have hcrit (h : Fld U) : critPair φ h = ∑ i, critPair (ψ i) h :=
    hint _ (criticalChaos_localMeasure h)
  have hnear : ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∀ h : Fld U,
      nearPair φ γ h = ∑ i, nearPair (ψ i) γ h := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ h
    exact hint _ (normalizedChaos_localMeasure hγ h)
  have hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ h ∂P, ∀ i,
      Integrable (fun z => ψ i z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) ∧
      Integrable (fun z => ψ i z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) := by
    have hi := Filter.eventually_all.mpr (fun i => (H i).2)
    filter_upwards [hi] with ε he
    exact ae_all_iff.mpr he
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ h ∂P,
      additivePair h ε φ = ∑ i, additivePair h ε (ψ i) ∧
      derivativePair h ε φ = ∑ i, derivativePair h ε (ψ i) := by
    filter_upwards [hi] with ε he
    filter_upwards [he] with h hh
    constructor
    · dsimp only [additivePair]
      rw [← integral_finsetSum _ fun i _ => (hh i).1]
      apply integral_congr_ae (ae_of_all _ _)
      intro z
      rw [hs]
      simp only [Finset.sum_mul]
    · dsimp only [derivativePair]
      rw [← integral_finsetSum _ fun i _ => (hh i).2]
      apply integral_congr_ae (ae_of_all _ _)
      intro z
      rw [hs]
      simp only [Finset.sum_mul]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have ht := tendstoInMeasure_finsetSum Finset.univ
      (fun i _ γ => (measurable_nearPair (ψ i) (hψ i) γ).aemeasurable (μ := P))
      (fun i _ => (H i).1.near)
    exact ht.congr' (hnear.mono fun γ hγ => ae_of_all _ fun h => (hγ h).symm)
      (ae_of_all _ fun h => (hcrit h).symm)
  · have ht := tendstoInMeasure_finsetSum Finset.univ
      (fun i _ ε => (measurable_derivativePair U ε (ψ i)).aemeasurable (μ := P))
      (fun i _ => (H i).1.derivative)
    exact ht.congr' (hp.mono fun ε he => he.mono fun h hh => hh.2.symm)
      (ae_of_all _ fun h => (hcrit h).symm)
  · have ht := tendstoInMeasure_finsetSum Finset.univ
      (fun i _ ε => (measurable_shPair U (ψ i) ε).aemeasurable (μ := P))
      (fun i _ => (H i).1.sh)
    apply ht.congr'
    · filter_upwards [hp] with ε he
      filter_upwards [he] with h hh
      simp only [shPair, id_eq, hh.1, Finset.mul_sum]
    · exact ae_of_all _ fun h => by simp only [id_eq, hcrit, Finset.mul_sum]
  · have ht := tendstoInMeasure_finsetSum Finset.univ
      (fun i _ ε => (measurable_additivePair U ε (ψ i)).aemeasurable (μ := P))
      (fun i _ => (H i).1.zero)
    simp only [Finset.sum_const_zero] at ht
    exact ht.congr' (hp.mono fun ε he => he.mono fun h hh => hh.1.symm) EventuallyEq.rfl
  · filter_upwards [hi] with ε he
    filter_upwards [he] with h hh
    constructor
    · have ht := integrable_finsetSum Finset.univ (fun i _ => (hh i).1)
      simpa only [← Finset.sum_mul, ← hs] using ht
    · have ht := integrable_finsetSum Finset.univ (fun i _ => (hh i).2)
      simpa only [← Finset.sum_mul, ← hs] using ht

theorem localAC_tested (hE : E2_1) (hSH : U2_1_SHZero) {U : Window}
    {P : Measure (Fld U)} [IsProbabilityMeasure P] (H : LocalAC U P)
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) : TestedLimits P id φ ∧ PairIntegrable P φ := by
  choose V ρ hxV hb hpin using fun x : points U => bounded_patches H x x.2
  have hcover : tsupport φ ⊆ ⋃ x : points U, points (V x) :=
    fun z hz => mem_iUnion.mpr ⟨⟨z, hφ.2 hz⟩, hxV _⟩
  obtain ⟨t, ht⟩ := hφ.1.elim_finite_subcover _ (fun x => (V x).isOpen) hcover
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have ht' : tsupport φ ⊆ ⋃ i : Fin (Fintype.card t), points (V (e i)) := by
    intro z hz
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp (ht hz)
    refine mem_iUnion.mpr ⟨e.symm ⟨i, hi⟩, ?_⟩
    rw [e.apply_symm_apply]
    exact hz
  obtain ⟨χ, hχs, hχ1, -, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i : Fin (Fintype.card t) => (V (e i)).isOpen) hφ.1 ht'
  let ψ : Fin (Fintype.card t) → C(ℂ, ℝ) := fun i => χ i * φ
  have hs (i : Fin (Fintype.card t)) : TestIn (V (e i)) (ψ i) :=
    ⟨hφ.1.mul_left, tsupport_mul_subset_left.trans (hχs i)⟩
  apply sum_tested φ ψ (fun i => ⟨(hs i).1, (hs i).2.trans (hpin (e i)).1⟩) _
    (fun i => local_tested hE hSH H (hpin (e i)) (hb (e i)) ⟨(e i).1.1, hxV (e i)⟩ _ (hs i))
  intro z
  by_cases hz : z ∈ tsupport φ
  · have hc := hχ1 hz
    simp only [Finset.sum_apply, Pi.one_apply] at hc
    change φ z = ∑ i, χ i z * φ z
    rw [← Finset.sum_mul, hc, one_mul]
  · simp [ψ, image_eq_zero_of_notMem_tsupport hz]

theorem localAC_criticalLimits (hE : E2_1) (hSH : U2_1_SHZero) {U : Window}
    {P : Measure (Fld U)} [IsProbabilityMeasure P] (H : LocalAC U P) : CriticalLimits U P := by
  refine ⟨measurable_criticalChaos U, localAC_goodChaos hE H, ?_, ?_, ?_⟩
  · intro φ hφ
    exact ⟨fun γ => (measurable_nearPair φ hφ γ).aemeasurable,
      (measurable_critPair φ hφ).aemeasurable, (localAC_tested hE hSH H φ hφ).1.near⟩
  · intro φ hφ
    exact ⟨fun ε _ => (measurable_derivativePair U ε φ).aemeasurable,
      (localAC_tested hE hSH H φ hφ).2.mono fun ε he => he.mono fun h hh => hh.2,
      (localAC_tested hE hSH H φ hφ).1.derivative⟩
  · intro φ hφ
    exact ⟨(localAC_tested hE hSH H φ hφ).1.sh, (localAC_tested hE hSH H φ hφ).1.zero⟩

end CriticalFK.P53
