import CriticalFK.P661Data
import CriticalFK.P660Good
import CriticalFK.P660Resample

/-! P661: at almost every sample of the fan the numbers are inside `(0,1)`, different and dense, and all nodes are regular. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- **Every node of a fan is a typical sample of the tree**: a null set of `T` is not met. -/
def FanNodes : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → ∀ a, Φ.law.map (fun z => Φ.node z a) ≪ T.law

theorem seed_singleton (x : ℝ) : I01.seedLaw {x} = 0 :=
  le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) zero_le

theorem marks_law {Φ : FanSpace T Z} (h : IsFan Φ) : Φ.law.map Φ.marks = P660.marksLaw := by
  have h1 := congrArg (Measure.map Prod.snd) h.2.2.2.2.2.2.1
  have hu : IsProbabilityMeasure unitLaw := by
    rw [← h.1.2.2.2.2.2.1]; exact (Measure.isProbabilityMeasure_map_iff h.1.2.1.aemeasurable).2 h.1.1
  have hq : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h.1.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1
  rw [Measure.map_map measurable_snd hq, Measure.map_snd_prod, measure_univ, one_smul] at h1
  exact h1

theorem ae_marks {Φ : FanSpace T Z} (h : IsFan Φ) {S : Set (List ℕ → ℕ → ℝ)} (hS : MeasurableSet S) (h0 : P660.marksLaw S = 0) :
    ∀ᵐ z ∂Φ.law, Φ.marks z ∉ S := by
  rw [← marks_law h, Measure.map_apply h.2.2.2.2.2.1 hS] at h0
  exact measure_eq_zero_iff_ae_notMem.1 h0

theorem entry_measurable (b : List ℕ) (i : ℕ) : Measurable fun m : List ℕ → ℕ → ℝ => m b i :=
  (measurable_pi_apply i).comp (measurable_pi_apply b)

theorem marks_good {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, GoodMarks Φ z := by
  have h1 : ∀ b i, ∀ᵐ z ∂Φ.law, Φ.marks z b i ∈ Ioo (0 : ℝ) 1 := fun b i => by
    have hS : MeasurableSet {m : List ℕ → ℕ → ℝ | m b i ∉ Ioo (0 : ℝ) 1} := (entry_measurable b i) measurableSet_Ioo.compl
    refine (ae_marks h hS (P660.marks_null (b, i) hS fun m => ?_)).mono fun z hz => not_not.1 hz
    have e : {x : ℝ | P660.put m (b, i) x ∈ {m : List ℕ → ℕ → ℝ | m b i ∉ Ioo (0 : ℝ) 1}} = (Ioo 0 1)ᶜ := by
      ext x
      change P660.put m (b, i) x b i ∉ _ ↔ _
      rw [show P660.put m (b, i) x b i = x from P660.put_same m (b, i) x]; rfl
    rw [e, seed_open' measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  have h2 : ∀ b i j, i ≠ j → ∀ᵐ z ∂Φ.law, Φ.marks z b i ≠ Φ.marks z b j := fun b i j hij => by
    have hS : MeasurableSet {m : List ℕ → ℕ → ℝ | m b i = m b j} := measurableSet_eq_fun (entry_measurable b i) (entry_measurable b j)
    refine (ae_marks h hS (P660.marks_null (b, i) hS fun m => ?_)).mono fun z hz => hz
    refine measure_mono_null (t := {m b j}) (fun x hx => ?_) (seed_singleton _)
    have h3 : P660.put m (b, i) x b i = P660.put m (b, i) x b j := hx
    rw [show P660.put m (b, i) x b i = x from P660.put_same m (b, i) x,
      P660.put_ne m x (e := (b, i)) (fun e => hij (Prod.ext_iff.1 e).2.symm)] at h3
    exact h3
  filter_upwards [ae_all_iff.2 fun b => ae_all_iff.2 (h1 b), ae_all_iff.2 fun b => ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    ae_imp_of_ne (h2 b i j)] with z a1 a2
  exact ⟨a1, fun b i j hij => by_contra fun hn => a2 b i j hn hij⟩
where
  seed_open' {B : Set ℝ} (hB : MeasurableSet B) : I01.seedLaw B = volume (B ∩ Ioo 0 1) := by
    unfold I01.seedLaw
    rw [← Measure.restrict_apply hB, Measure.restrict_congr_set Ioo_ae_eq_Ico]
  ae_imp_of_ne {i j : ℕ} {p : Z → Prop} {μ : Measure Z} (h : i ≠ j → ∀ᵐ z ∂μ, p z) : ∀ᵐ z ∂μ, i ≠ j → p z := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun z hn => absurd hij hn
    · exact (h hij).mono fun z hz _ => hz

theorem seed_gap {u v : ℝ} (h0 : 0 ≤ u) (h1 : u < v) (h2 : v ≤ 1) : I01.seedLaw (Ioo u v)ᶜ < 1 := by
  have hs : I01.seedLaw (Ioo u v) = ENNReal.ofReal (v - u) := by
    unfold I01.seedLaw
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (show Ioo u v ⊆ Ico 0 1 from fun x hx => ⟨h0.trans hx.1.le, hx.2.trans_le h2⟩), Real.volume_Ioo]
  rw [prob_compl_eq_one_sub measurableSet_Ioo, hs]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 (sub_pos.2 h1)).ne'

/-- Each list meets each interval. -/
theorem marks_dense {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ z ∂Φ.law, ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, Φ.marks z b (n + 1) ∈ Ioo u v := by
  have key : ∀ (b : List ℕ) (p q : ℚ), ∀ᵐ z ∂Φ.law, (0 : ℝ) ≤ p → (p : ℝ) < q → (q : ℝ) ≤ 1 → ∃ n, Φ.marks z b (n + 1) ∈ Ioo (p : ℝ) q := by
    intro b p q
    by_cases hpq : (0 : ℝ) ≤ p ∧ (p : ℝ) < q ∧ (q : ℝ) ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hpq
      let S : Set (ℕ → ℝ) := {f | ∀ n, f (n + 1) ∉ Ioo (p : ℝ) q}
      have hS : MeasurableSet S := by
        have : S = ⋂ n, (fun f : ℕ → ℝ => f (n + 1)) ⁻¹' (Ioo (p : ℝ) q)ᶜ := by ext f; simp [S]
        rw [this]; exact .iInter fun n => measurable_pi_apply _ measurableSet_Ioo.compl
      have h4 : Measure.infinitePi (fun _ : ℕ => I01.seedLaw) S = 0 := by
        have h5 : ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => I01.seedLaw) S ≤ I01.seedLaw (Ioo (p : ℝ) q)ᶜ ^ N := fun N => by
          refine (measure_mono (t := Set.pi ((Finset.range N).image Nat.succ : Finset ℕ) fun _ => (Ioo (p : ℝ) q)ᶜ) fun f hf i hi => ?_).trans ?_
          · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
            exact hf n
          · rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_Ioo.compl, Finset.prod_const,
              Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]
        exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (seed_gap h1 h2 h3)) h5) zero_le
      have h6 : P660.marksLaw ((fun m : List ℕ → ℕ → ℝ => m b) ⁻¹' S) = 0 := by
        have h7 := Measure.infinitePi_map_eval (fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw) b
        rw [← h7, Measure.map_apply (measurable_pi_apply b) hS] at h4
        exact h4
      refine (ae_marks h (measurable_pi_apply b hS) h6).mono fun z hz _ _ _ => ?_
      by_contra hn
      exact hz fun n hm => hn ⟨n, hm⟩
    · exact Eventually.of_forall fun z a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hpq
  filter_upwards [ae_all_iff.2 fun b => ae_all_iff.2 fun p => ae_all_iff.2 (key b p)] with z hz b u v h1 h2 h3
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
  obtain ⟨n, hn1, hn2⟩ := hz b p q (h1.trans hp1.le) hq1 (hq2.le.trans h3)
  exact ⟨n, hp1.trans hn1, hn2.trans hq2⟩

/-- **Almost every sample of the fan is good.** -/
theorem side_good [StandardBorelSpace Ω] [StandardBorelSpace Z] (hn : FanNodes) {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ z ∂Φ.law, GoodSide Φ z ∧ ∀ a, P660.GoodStep T (Φ.node z a) := by
  have h1 : ∀ᵐ z ∂Φ.law, ∀ a, P660.GoodStep T (Φ.node z a) := ae_all_iff.2 fun a =>
    ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((hn Ω Z T Φ h a).ae_le (P660.goodStep_ae h.1))
  filter_upwards [h1, marks_good h, marks_dense h] with z a1 a2 a3
  exact ⟨⟨a2, a3, fun a => (a1 a).1.2.2.1.1, fun a => (a1 a).1.2.2.2.2.2.2.2.1⟩, a1⟩

end CriticalFK.P661
