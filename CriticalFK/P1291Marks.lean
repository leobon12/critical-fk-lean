import CriticalFK.P1291Law
import CriticalFK.P1311Marks

/-! P1291: the times drawn by the marks are almost surely no jump times of the limit nodes, and different marks
draw different times. -/
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1291
open S08 I01 P1153 P1311

theorem jump_free {w : S12.SidePath} {t : ℝ≥0} (h : ContinuousAt (fun t => w t) t) : G w t = 0 := by
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
  have h1 : ContinuousAt (tot w) t := h0.continuousAt.comp h
  rcases eq_or_ne t 0 with rfl | ht
  · exact G_zero w
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    unfold G
    rw [leftLim_eq_of_tendsto (h1.tendsto.mono_left nhdsWithin_le_nhds), sub_self]

theorem jump_times (w : S12.SidePath) : {t | G w t ≠ 0}.Countable :=
  (jumps_countable w).mono fun _ ht hc => ht (jump_free hc)

/-- The time of one mark avoids every countable set. -/
theorem mark_avoids {lo hi : ℚ} (h : lo < hi) (k : ℕ) {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ m ∂mosaicMarkLaw, mosaicTime m (.mark lo hi k) ∉ S := by
  have h' : (lo : ℝ) < hi := by exact_mod_cast h
  have e1 : ∀ᵐ u ∂I01.seedLaw, lo + ((hi:ℝ) - lo) * u ∉ S := by
    refine ae_restrict_of_ae ?_
    have : ((fun u : ℝ => lo + ((hi:ℝ) - lo) * u) ⁻¹' S).Countable :=
      hS.preimage fun x y h => by
        have h3 : (hi:ℝ) - lo ≠ 0 := by linarith
        simpa [h3] using h
    exact this.ae_notMem volume
  have : IsProbabilityMeasure I01.seedLaw := P657.seed_probability
  exact Measure.quasiMeasurePreserving_fst.ae
    ((measurePreserving_eval_infinitePi (fun _ : SeedKey => I01.seedLaw) (4, [], k)).quasiMeasurePreserving.ae e1)

/-- **Different marks draw different times.** -/
theorem marks_apart {lo hi lo' hi' : ℚ} {k k' : ℕ} (h : lo < hi) (h' : lo' < hi')
    (hne : MosaicTime.mark lo hi k ≠ .mark lo' hi' k') :
    ∀ᵐ m ∂mosaicMarkLaw, mosaicTime m (.mark lo hi k) ≠ mosaicTime m (.mark lo' hi' k') := by
  have h1 : (lo : ℝ) < hi := by exact_mod_cast h
  have h2 : (lo' : ℝ) < hi' := by exact_mod_cast h'
  have hP : IsProbabilityMeasure I01.seedLaw := P657.seed_probability
  by_cases hk : k = k'
  · subst hk
    let S : Set ℝ := {u | (lo : ℝ) + ((hi:ℝ) - lo) * u = lo' + ((hi':ℝ) - lo') * u}
    have hS : S.Countable := by
      refine Set.Subsingleton.countable fun u hu v hv => ?_
      have hu : (lo : ℝ) + ((hi:ℝ) - lo) * u = lo' + ((hi':ℝ) - lo') * u := hu
      have hv : (lo : ℝ) + ((hi:ℝ) - lo) * v = lo' + ((hi':ℝ) - lo') * v := hv
      by_contra huv
      have h3 : (((hi:ℝ) - lo) - (hi' - lo')) * (u - v) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h3 | h3
      · have h4 : (lo : ℝ) = lo' := by
          have : ((hi:ℝ) - lo) = hi' - lo' := by linarith
          rw [this] at hu; linarith
        have h5 : (hi : ℝ) = hi' := by linarith
        rw [Rat.cast_inj] at h4 h5
        subst h4; subst h5; exact hne rfl
      · exact huv (sub_eq_zero.1 h3)
    have e1 : ∀ᵐ u ∂I01.seedLaw, u ∉ S := ae_restrict_of_ae (hS.ae_notMem volume)
    exact Measure.quasiMeasurePreserving_fst.ae
      ((measurePreserving_eval_infinitePi (fun _ : SeedKey => I01.seedLaw) (4, [], k)).quasiMeasurePreserving.ae e1)
  · have hij : ((4, [], k) : SeedKey) ≠ (4, [], k') := fun h => hk (by simpa using h)
    let B : Set (ℝ × ℝ) := {q | (lo : ℝ) + ((hi:ℝ) - lo) * q.1 = lo' + ((hi':ℝ) - lo') * q.2}
    have hB : MeasurableSet B := measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have h0 : (I01.seedLaw.prod I01.seedLaw) B = 0 := by
      refine (Measure.measure_prod_null hB).2 (Eventually.of_forall fun x => ?_)
      have hc : (Prod.mk x ⁻¹' B).Countable := by
        refine Set.Subsingleton.countable fun u hu v hv => ?_
        have hu : (lo : ℝ) + ((hi:ℝ) - lo) * x = lo' + ((hi':ℝ) - lo') * u := hu
        have hv : (lo : ℝ) + ((hi:ℝ) - lo) * x = lo' + ((hi':ℝ) - lo') * v := hv
        have h3 : (hi' : ℝ) - lo' ≠ 0 := by linarith
        exact mul_left_cancel₀ h3 (by linarith)
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hc.measure_zero volume).le) zero_le
    have h4 : ∀ᵐ q ∂(seedsLaw.map fun u : Seeds => (u (4, [], k), u (4, [], k'))), q ∉ B := by
      have := Measure.infinitePi_map_eval_prod (P := fun _ : SeedKey => I01.seedLaw) hij
      rw [show seedsLaw.map (fun u : Seeds => (u (4, [], k), u (4, [], k'))) = _ from this]
      exact measure_eq_zero_iff_ae_notMem.1 h0
    exact Measure.quasiMeasurePreserving_fst.ae (ae_of_ae_map (by fun_prop) h4)

/-- **Almost every pair of a sample and its marks is neutral.** -/
theorem neutral_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Neutral p z.1 z.2 := by
  have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have sM : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have pP : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.1.2.2.1.2.1
  have h1 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ (a : S12.Address) (lo hi : ℚ) (k : ℕ), lo < hi →
      Sum.elim (fun _ => (0 : ℝ)) (fun v => G (path v) (Real.toNNReal (mosaicTime z.2 (.mark lo hi k))))
        ((p.limit z.1).tree a) = 0 := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun k => ?_
    by_cases hlt : lo < hi
    swap
    · exact Eventually.of_forall fun z h => absurd h hlt
    refine Filter.Eventually.mono (P662.ae_prod_of_ae_ae (p := fun z : Ω × MosaicMarks =>
      Sum.elim (fun _ => (0 : ℝ)) (fun v => G (path v) (Real.toNNReal (mosaicTime z.2 (.mark lo hi k))))
        ((p.limit z.1).tree a) = 0) (MeasurableSet.nullMeasurableSet ?_) ?_) fun z hz _ => hz
    · have ht : Measurable fun m : MosaicMarks => Real.toNNReal (mosaicTime m (.mark lo hi k)) := by
        unfold mosaicTime; fun_prop
      have h2 : Measurable fun z : Ω × MosaicMarks =>
          (((p.limit z.1).tree : S12.PrimaryInput), Real.toNNReal (mosaicTime z.2 (.mark lo hi k))) :=
        (mp.comp measurable_fst).prodMk (ht.comp measurable_snd)
      exact ((node_jump_measurable a).comp h2) (measurableSet_singleton (0 : ℝ))
    · refine Eventually.of_forall fun ω => ?_
      cases hv : (p.limit ω).tree a with
      | inl u =>
          refine Eventually.of_forall fun m => ?_
          change Sum.elim _ _ ((p.limit ω).tree a) = _
          rw [hv]; rfl
      | inr v =>
        filter_upwards [mark_avoids hlt k ((jump_times (path v)).image ((↑) : ℝ≥0 → ℝ))] with m hm
        change Sum.elim _ _ ((p.limit ω).tree a) = _
        rw [hv]
        by_contra h
        have h' : G (path v) (Real.toNNReal (mosaicTime m (.mark lo hi k))) ≠ 0 := h
        by_cases h0 : 0 ≤ mosaicTime m (.mark lo hi k)
        · exact hm ⟨_, h', Real.coe_toNNReal _ h0⟩
        · rw [Real.toNNReal_of_nonpos (not_le.1 h0).le] at h'
          exact h' (G_zero _)
  have h2 : ∀ᵐ m ∂mosaicMarkLaw, ∀ (lo hi : ℚ) (k : ℕ) (lo' hi' : ℚ) (k' : ℕ), lo < hi → lo' < hi' →
      mosaicTime m (.mark lo hi k) = mosaicTime m (.mark lo' hi' k') →
        MosaicTime.mark lo hi k = .mark lo' hi' k' := by
    refine ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun k => ae_all_iff.2 fun lo' =>
      ae_all_iff.2 fun hi' => ae_all_iff.2 fun k' => ?_
    by_cases h : lo < hi ∧ lo' < hi' ∧ MosaicTime.mark lo hi k ≠ .mark lo' hi' k'
    · exact (marks_apart h.1 h.2.1 h.2.2).mono fun m hm _ _ he => absurd he hm
    · refine Eventually.of_forall fun m a1 a2 _ => ?_
      by_contra a3
      exact h ⟨a1, a2, a3⟩
  filter_upwards [h1, Measure.quasiMeasurePreserving_snd.ae h2] with z h1 h2
  refine ⟨fun a v hv lo hi k σ hlt hσ => ?_, h2⟩
  have h3 := h1 a lo hi k hlt
  rw [hv, ← hσ, Real.toNNReal_coe] at h3
  exact h3

end CriticalFK.P1291
