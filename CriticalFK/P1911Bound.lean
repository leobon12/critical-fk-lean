import CriticalFK.P1911Finite
import CriticalFK.P1919Frame
import CriticalFK.P593Limit
import CriticalFK.H23Plan

/-! P1911: **from a lower bound for the finite answers to the clause `finite`** (`bound_of`): the mean of the weight over a fresh frame is asymptotically at most the answer of
the finite maps, and for the answers the inequality is exact. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open I01 P1704

theorem mean_bare (F : PalmSample → ℝ≥0∞) (z : PalmSample) : meanMarks F z = meanMarks F (P593.bareOf (forgetMarks z)) := rfl

theorem mean_le {F : PalmSample → ℝ≥0∞} (h : ∀ z, F z ≤ 1) (z : PalmSample) : meanMarks F z ≤ 1 := by
  unfold meanMarks
  refine (lintegral_mono fun m => h _).trans ?_
  rw [lintegral_one, measure_univ]

/-- The part of the first function which is not covered by the second one goes to 0. -/
theorem gap_tendsto {a : ℝ≥0∞} {r : ℕ → ℝ≥0∞} (ha : a ≠ ⊤) (h : a ≤ liminf r atTop) : Tendsto (fun j => a - r j) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne a 0 with h0 | h0
  · exact Eventually.of_forall fun j => by simp [h0]
  · have h1 : a - ε < liminf r atTop := (ENNReal.sub_lt_self ha h0 hε.ne').trans_le h
    filter_upwards [eventually_lt_of_lt_liminf h1] with j hj
    rw [tsub_le_iff_left]
    exact tsub_le_iff_right.1 hj.le

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {x : RawSurfaceData Ω}

/-- Area of one side of the marked loop. -/
def sideOf (z : S09.SphereMarked) (b : Bool) : ℝ≥0∞ := (z.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain z.2.1 b)

/-- **The clause `finite`** from the lower bound. -/
theorem bound_of [IsProbabilityMeasure x.primary.law] (hs : Measurable x.sphere)
    (hfin : ∀ j, Measurable (x.primary.finite j) ∧ x.primary.law.map (x.primary.finite j) = exactPalmLaw (n j) (x.primary.scale j))
    (hfr : H23.FreshFrame x) {g : S09.SphereMarked → ℝ≥0∞} (hg : Measurable g)
    (h1 : ∫⁻ ω, g (x.sphere ω) ∂x.primary.law ≠ ⊤) (hpos : ∀ᵐ ω ∂x.primary.law, ∀ b, sideOf (x.sphere ω) b ≠ 0)
    (hms : ∀ b, Measurable fun z => sideOf z b)
    (hlow : ∀ᵐ ω ∂x.primary.law, ∀ δ : ℝ≥0∞, δ ≠ 0 → (∀ b, δ < sideOf (x.sphere ω) b) →
      H23.reframed g (x.sphere ω) ≤ liminf (fun j => normal (n j) (x.primary.scale j) * reply (x.primary.scale j) δ (x.primary.finite j ω)) atTop) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ f : (Σ k : ℕ, FiniteSample k) → ℝ≥0∞, Measurable f → (∀ s, f s ≤ 1) →
      ∫⁻ ω, g (x.sphere ω) * meanMarks (f ∘ P534.dropFlag) (x.primary.finite j ω) ∂x.primary.law ≤
        ∫⁻ s, f ⟨n j, s⟩ ∂finiteLaw (n j) + ENNReal.ofReal ε := by
  intro ε hε
  set μ := x.primary.law with hμ
  let G : Ω → ℝ≥0∞ := fun ω => H23.reframed g (x.sphere ω)
  have mG : Measurable G := (P1919.reframed_measurable hg).comp hs
  have iG : ∫⁻ ω, G ω ∂μ ≠ ⊤ := by
    have := hfr (fun _ => 1) g measurable_const hg
    simp only [one_mul] at this
    exact this ▸ h1
  -- the large sides
  let A : ℕ → Set Ω := fun m => {ω | ∀ b, ((m : ℝ≥0∞) + 1)⁻¹ < sideOf (x.sphere ω) b}
  have mA : ∀ m, MeasurableSet (A m) := fun m => by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun b => measurableSet_lt measurable_const ((hms b).comp hs)
  have hA : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∈ A m := by
    filter_upwards [hpos] with ω hω
    have h2 : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
      exact this.congr fun m => by simp
    have h3 : ∀ b, ∀ᶠ m : ℕ in atTop, ((m : ℝ≥0∞) + 1)⁻¹ < sideOf (x.sphere ω) b := fun b => h2.eventually (gt_mem_nhds (pos_iff_ne_zero.2 (hω b)))
    filter_upwards [h3 false, h3 true] with m h4 h5 b
    cases b <;> assumption
  have hsmall : Tendsto (fun m => ∫⁻ ω, (A m)ᶜ.indicator G ω ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := fun m => (A m)ᶜ.indicator G) (f := fun _ => 0) G
      (fun m => mG.indicator (mA m).compl) (fun m => ae_of_all _ fun ω => indicator_le_self _ _ _) iG
      (hA.mono fun ω h => tendsto_const_nhds.congr' (h.mono fun m hm => (indicator_of_notMem (notMem_compl_iff.2 hm) _).symm))
    simpa using this
  have he : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  obtain ⟨m, hm⟩ := (hsmall.eventually (gt_mem_nhds he)).exists
  let δ : ℝ≥0∞ := ((m : ℝ≥0∞) + 1)⁻¹
  have hδ : δ ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
  let R : ℕ → Ω → ℝ≥0∞ := fun j ω => normal (n j) (x.primary.scale j) * reply (x.primary.scale j) δ (x.primary.finite j ω)
  have mR : ∀ j, Measurable (R j) := fun j => ((reply_measurable _ δ).comp (hfin j).1).const_mul _
  have hD : Tendsto (fun j => ∫⁻ ω, ((A m).indicator G ω - R j ω) ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := fun j ω => (A m).indicator G ω - R j ω) (f := fun _ => 0) G
      (fun j => (mG.indicator (mA m)).sub (mR j)) (fun j => ae_of_all _ fun ω => tsub_le_self.trans (indicator_le_self _ _ _)) iG (by
        filter_upwards [hlow, ae_lt_top mG iG] with ω h2 h3
        by_cases hω : ω ∈ A m
        · simp only [indicator_of_mem hω]
          exact gap_tendsto h3.ne (h2 δ hδ hω)
        · simp only [indicator_of_notMem hω, zero_tsub]
          exact tendsto_const_nhds)
    simpa using this
  filter_upwards [hD.eventually (gt_mem_nhds he)] with j hj f hf hf1
  let F : PalmSample → ℝ≥0∞ := meanMarks (f ∘ P534.dropFlag)
  have mF : Measurable F := meanMarks_measurable (hf.comp P534.dropFlag_measurable)
  have F1 : ∀ z, F z ≤ 1 := mean_le fun z => hf1 _
  have mF' : Measurable fun v : S12.PrimaryInput × (ℕ → UnmarkedSample) => F (P593.bareOf (v.2 j)) :=
    mF.comp (P593.bareOf_measurable.comp ((measurable_pi_apply j).comp measurable_snd))
  have e1 : ∫⁻ ω, g (x.sphere ω) * F (x.primary.finite j ω) ∂μ = ∫⁻ ω, F (x.primary.finite j ω) * G ω ∂μ := by
    have h2 := hfr (fun v => F (P593.bareOf (v.2 j))) g mF' hg
    refine Eq.trans (lintegral_congr fun ω => ?_) h2
    rw [mul_comm]; rfl
  have e2 : ∫⁻ ω, R j ω * F (x.primary.finite j ω) ∂μ ≤ ∫⁻ s, f ⟨n j, s⟩ ∂finiteLaw (n j) := by
    have h2 := reply_le (n j) (x.primary.scale j) δ hf
    have m1 : Measurable fun z => normal (n j) (x.primary.scale j) * reply (x.primary.scale j) δ z * F z := ((reply_measurable _ δ).const_mul _).mul mF
    rw [← (hfin j).2, lintegral_map m1 (hfin j).1] at h2
    exact h2
  have m2 : Measurable fun ω => (A m)ᶜ.indicator G ω := mG.indicator (mA m).compl
  have m3 : Measurable fun ω => (A m).indicator G ω - R j ω := (mG.indicator (mA m)).sub (mR j)
  change ∫⁻ ω, g (x.sphere ω) * F (x.primary.finite j ω) ∂μ ≤ _
  calc ∫⁻ ω, g (x.sphere ω) * F (x.primary.finite j ω) ∂μ = ∫⁻ ω, F (x.primary.finite j ω) * G ω ∂μ := e1
    _ ≤ ∫⁻ ω, ((A m)ᶜ.indicator G ω + ((A m).indicator G ω - R j ω)) + R j ω * F (x.primary.finite j ω) ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ A m
        · rw [indicator_of_notMem (notMem_compl_iff.2 hω), indicator_of_mem hω, zero_add]
          calc F (x.primary.finite j ω) * G ω ≤ F (x.primary.finite j ω) * ((G ω - R j ω) + R j ω) := by gcongr; exact le_tsub_add
            _ = F (x.primary.finite j ω) * (G ω - R j ω) + R j ω * F (x.primary.finite j ω) := by ring
            _ ≤ _ := by gcongr; exact mul_le_of_le_one_left' (F1 _)
        · rw [indicator_of_mem (show ω ∈ (A m)ᶜ from hω)]
          exact (mul_le_of_le_one_left' (F1 _)).trans (le_self_add.trans le_self_add)
    _ = (∫⁻ ω, (A m)ᶜ.indicator G ω ∂μ + ∫⁻ ω, ((A m).indicator G ω - R j ω) ∂μ) + ∫⁻ ω, R j ω * F (x.primary.finite j ω) ∂μ := by
        have m4 : Measurable fun ω => (A m)ᶜ.indicator G ω + ((A m).indicator G ω - R j ω) := m2.add m3
        rw [lintegral_add_left m4, lintegral_add_left m2]
    _ ≤ (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) + ∫⁻ s, f ⟨n j, s⟩ ∂finiteLaw (n j) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves, add_comm]

end CriticalFK.P1911
