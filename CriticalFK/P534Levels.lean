import CriticalFK.P534Freed
import CriticalFK.P1600Late

/-! P534: **the weight passes through a recoupling**, if the recoupling follows the level sets of the weight. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open I01 hiding stageRead
open P1382 P1600
open SimpleFunc (ennrealRatEmbed eapprox)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The level sets of `g` at the limit sphere. -/
def levelEvents (x : RawSurfaceData Ω) (g : S09.SphereMarked → ℝ≥0∞) : Events Ω :=
  ⟨fun _ _ => univ, fun c => {ω | ennrealRatEmbed c ≤ g (x.sphere ω)}, fun j => j⟩

theorem levelEvents_valid {x : RawSurfaceData Ω} (hx : Measurable x.sphere) {g : S09.SphereMarked → ℝ≥0∞} (hg : Measurable g) :
    (levelEvents x g).Valid x :=
  fun _ => ⟨fun _ => MeasurableSet.univ, measurableSet_le measurable_const (hg.comp hx),
    Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => mem_univ _⟩

/-- The approximation of `g` by its first `N` levels, read from bits. -/
def levelRead (φ : ℕ → ℕ) (N : ℕ) (b : Bits) : ℝ≥0∞ := (Finset.range N).sup fun k => if b (φ k) = true then ennrealRatEmbed k else 0

theorem levelRead_measurable (φ : ℕ → ℕ) (N : ℕ) : Measurable (levelRead φ N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    have e : levelRead φ (N + 1) = fun b => (if b (φ N) = true then ennrealRatEmbed N else 0) ⊔ levelRead φ N b := by
      funext b; simp only [levelRead, Finset.range_add_one, Finset.sup_insert]
    rw [e]
    exact (Measurable.ite ((measurable_pi_apply (φ N)) (measurableSet_singleton true)) measurable_const measurable_const).sup ih

theorem levelRead_top (φ : ℕ → ℕ) (N : ℕ) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ b, levelRead φ N b ≤ M := by
  refine ⟨(Finset.range N).sup ennrealRatEmbed, ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun k _ => ENNReal.coe_lt_top).ne, fun b => ?_⟩
  exact Finset.sup_mono_fun fun k _ => by split_ifs <;> simp

theorem levelRead_eq {φ : ℕ → ℕ} {N : ℕ} {g : S09.SphereMarked → ℝ≥0∞} (hg : Measurable g) (z : S09.SphereMarked) {b : Bits}
    (hb : ∀ k < N, b (φ k) = decide (ennrealRatEmbed k ≤ g z)) : levelRead φ N b = eapprox g N z := by
  unfold levelRead eapprox
  rw [SimpleFunc.approx_apply _ hg]
  refine Finset.sup_congr rfl fun k hk => ?_
  rw [hb k (Finset.mem_range.1 hk)]
  simp

theorem levels_near {m : Measure S09.SphereMarked} {g : S09.SphereMarked → ℝ≥0∞} (hg : Measurable g) (hm : ∫⁻ z, g z ∂m ≠ ⊤)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) : ∃ N, ∫⁻ z, (g z - eapprox g N z) ∂m ≤ δ := by
  have hle : ∀ N z, eapprox g N z ≤ g z := fun N z => by
    conv_rhs => rw [← SimpleFunc.iSup_eapprox_apply hg z]
    exact le_iSup (fun n => (eapprox g n : S09.SphereMarked → ℝ≥0∞) z) N
  have h1 : ∀ N, ∫⁻ z, eapprox g N z ∂m ≠ ⊤ := fun N => ne_top_of_le_ne_top hm (lintegral_mono (hle N))
  have h2 : ∫⁻ z, g z ∂m = ⨆ N, ∫⁻ z, eapprox g N z ∂m := by
    rw [← lintegral_iSup (fun N => (eapprox g N).measurable) fun i j hij z => SimpleFunc.monotone_eapprox g hij z]
    exact lintegral_congr fun z => (SimpleFunc.iSup_eapprox_apply hg z).symm
  obtain ⟨N, hN⟩ : ∃ N, ∫⁻ z, g z ∂m - δ ≤ ∫⁻ z, eapprox g N z ∂m := by
    by_cases h0 : ∫⁻ z, g z ∂m = 0
    · exact ⟨0, by simp [h0]⟩
    · have h3 := ENNReal.sub_lt_self hm h0 hδ
      obtain ⟨N, hN⟩ := lt_iSup_iff.1 (lt_of_lt_of_eq h3 h2)
      exact ⟨N, hN.le⟩
  refine ⟨N, ?_⟩
  rw [lintegral_sub (eapprox g N).measurable (h1 N) (ae_of_all _ (hle N))]
  exact tsub_le_iff_tsub_le.1 hN

/-- **The weight of a late recoupling.** -/
theorem freed_late {n : ℕ → ℕ} {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {e : Events Ω} {r : ℕ → ℕ} {g : S09.SphereMarked → ℝ≥0∞}
    (h : FollowsLate x e y r) (hx : Measurable x.sphere) {φ : ℕ → ℕ} (hφ : ∀ c, e.limit (φ c) = (levelEvents x g).limit c)
    (hc : ∀ c, ∀ᶠ j in atTop, φ c ≤ e.count j) (hg : Freed id n x g) : Freed id (n ∘ r) y g := by
  obtain ⟨hr, hp, -, π, Z, N₀, ⟨hπ, -, -⟩, hmap, hbase, hZ, hread, hbits, -⟩ := h
  have hmg := hg.measurable
  have hys : y.sphere = x.sphere ∘ π := funext fun ω => (hbase ω).2.1
  have hlaw : y.primary.law.map y.sphere = x.primary.law.map x.sphere := by rw [hys, ← Measure.map_map hx hπ, hmap]
  have hS : IsProbabilityMeasure S09.sphereSamplingLaw :=
    P191.sampling_probability (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure ST3.LoopCollection)
  have hfin : ∫⁻ z, g z ∂x.primary.law.map x.sphere ≠ ⊤ := by
    have h1 := congrArg (fun m => m univ) hg.sphere
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, measure_univ] at h1
    rw [h1]; exact ENNReal.one_ne_top
  refine ⟨hmg, hg.free, hg.colour, by rw [hlaw]; exact hg.proper, by rw [hlaw]; exact hg.sphere, fun ε hε => ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  let δ := ENNReal.ofReal (ε / 3)
  have hδ : δ ≠ 0 := (ENNReal.ofReal_pos.2 hε3).ne'
  obtain ⟨N, hN⟩ := levels_near hmg hfin hδ
  have hle : ∀ z, eapprox g N z ≤ g z := fun z => by
    conv_rhs => rw [← SimpleFunc.iSup_eapprox_apply hmg z]
    exact le_iSup (fun n => (eapprox g n : S09.SphereMarked → ℝ≥0∞) z) N
  obtain ⟨M, hM, hMb⟩ := levelRead_top φ N
  have hsmall : ∀ᶠ j : ℕ in atTop, M * (2⁻¹ : ℝ≥0∞) ^ j ≤ δ := by
    have h1 : Tendsto (fun j : ℕ => M * (2⁻¹ : ℝ≥0∞) ^ j) atTop (𝓝 (M * 0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)) (Or.inr hM)
    rw [mul_zero] at h1
    exact h1.eventually_le_const (pos_iff_ne_zero.2 hδ)
  have hcnt : ∀ᶠ j in atTop, ∀ k < N, φ k ≤ e.count j := by
    have := (eventually_all_finset (l := atTop) (p := fun k j => φ k ≤ e.count j) (Finset.range N)).2 fun k _ => hc k
    exact this.mono fun j hj k hk => hj k (Finset.mem_range.2 hk)
  filter_upwards [hr.tendsto_atTop.eventually (hg.finite (ε / 3) hε3), hsmall, hcnt, eventually_ge_atTop N₀] with j j1 j2 j3 j4 f hf1 hf2
  let F : PalmSample → ℝ≥0∞ := f ∘ dropFlag
  have hF : Measurable F := hf1.comp dropFlag_measurable
  have hF1 : ∀ s, F s ≤ 1 := fun s => hf2 _
  obtain ⟨z1, z2, z3, z4⟩ := hZ j
  let B : Set Ω' := {ω | ∃ c ≤ e.count j, (Z j ω).2 c ≠ decide (π ω ∈ e.limit c)}
  have hB : y.primary.law B ≤ (2⁻¹ : ℝ≥0∞) ^ j := hbits j j4
  have hbit : ∀ ω : Ω, levelRead φ N (fun c => decide (ω ∈ e.limit c)) = eapprox g N (x.sphere ω) := fun ω =>
    levelRead_eq hmg _ fun k _ => by rw [hφ]; exact decide_eq_decide.2 Iff.rfl
  -- pointwise
  have p1 : ∀ᵐ ω ∂y.primary.law, g (y.sphere ω) * F (y.primary.finite j ω) ≤
      levelRead φ N (Z j ω).2 * F (Z j ω).1.1 + B.indicator (fun _ => M) ω + (g (y.sphere ω) - eapprox g N (y.sphere ω)) := by
    filter_upwards [hread] with ω hω
    have e1 : y.sphere ω = x.sphere (π ω) := congrFun hys ω
    have q1 : eapprox g N (y.sphere ω) * F (y.primary.finite j ω) ≤ levelRead φ N (Z j ω).2 * F (Z j ω).1.1 + B.indicator (fun _ => M) ω := by
      by_cases hω' : ω ∈ B
      · rw [indicator_of_mem hω', e1, ← hbit]
        exact ((mul_le_of_le_one_right' (hF1 _)).trans (hMb _)).trans le_add_self
      · rw [(hω j).1, e1]
        refine le_trans (le_of_eq ?_) le_self_add
        congr 1
        refine (levelRead_eq hmg _ fun k hk => ?_).symm
        have h1 : (Z j ω).2 (φ k) = decide (π ω ∈ e.limit (φ k)) := by_contra fun h => hω' ⟨φ k, j3 k hk, h⟩
        rw [h1, hφ]; exact decide_eq_decide.2 Iff.rfl
    calc g (y.sphere ω) * F (y.primary.finite j ω)
        = (eapprox g N (y.sphere ω) + (g (y.sphere ω) - eapprox g N (y.sphere ω))) * F (y.primary.finite j ω) := by
          rw [add_tsub_cancel_of_le (hle _)]
      _ ≤ _ := by
          rw [add_mul]
          exact add_le_add q1 (mul_le_of_le_one_right' (hF1 _))
  have m1 : Measurable fun p : RawStage × Bits => levelRead φ N p.2 * F p.1.1 :=
    ((levelRead_measurable φ N).comp measurable_snd).mul (hF.comp measurable_fst.fst)
  have m2 : Measurable fun z => g z - eapprox g N z := hmg.sub (eapprox g N).measurable
  have mys : Measurable y.sphere := by rw [hys]; exact hx.comp hπ
  have k1 : ∫⁻ ω, levelRead φ N (Z j ω).2 * F (Z j ω).1.1 ∂y.primary.law ≤ ∫⁻ s, f ⟨n (r j), s⟩ ∂finiteLaw (n (r j)) + δ := by
    have h1 : ∫⁻ ω, levelRead φ N (Z j ω).2 * F (Z j ω).1.1 ∂y.primary.law =
        ∫⁻ ω, levelRead φ N (stageRead x e (r j) ω).2 * F (stageRead x e (r j) ω).1.1 ∂x.primary.law := by
      rw [← lintegral_map m1 z2, z4, lintegral_map m1 z3]
    rw [h1]
    refine le_trans (lintegral_mono fun ω => ?_) (j1 f hf1 hf2)
    exact mul_le_mul' ((hbit ω).le.trans (hle _)) le_rfl
  have k2 : ∫⁻ ω, B.indicator (fun _ => M) ω ∂y.primary.law ≤ δ :=
    ((lintegral_indicator_const_le _ _).trans (mul_le_mul' le_rfl hB)).trans j2
  have k3 : ∫⁻ ω, (g (y.sphere ω) - eapprox g N (y.sphere ω)) ∂y.primary.law ≤ δ := by
    rw [← lintegral_map (f := fun z => g z - eapprox g N z) m2 mys, hlaw]; exact hN
  refine (lintegral_mono_ae p1).trans ?_
  have m3 : Measurable fun ω => g (y.sphere ω) - eapprox g N (y.sphere ω) := m2.comp mys
  have m4 : Measurable fun ω => levelRead φ N (Z j ω).2 * F (Z j ω).1.1 := m1.comp z2
  rw [lintegral_add_right _ m3, lintegral_add_left m4]
  refine (add_le_add (add_le_add k1 k2) k3).trans (le_of_eq ?_)
  rw [add_assoc, add_assoc, ← ENNReal.ofReal_add hε3.le (by positivity), ← ENNReal.ofReal_add hε3.le (by positivity)]
  congr 2; ring

end CriticalFK.P534
