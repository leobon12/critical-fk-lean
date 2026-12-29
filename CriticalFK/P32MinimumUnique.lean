import CriticalFK.P32MinimumCode

/-! Independent minima on either side of a deterministic cut cannot tie. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRecords
open MoT.Lev MoT.S32L1B RecordPath CauchyRegularity
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma independent_ne {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hi : IndepFun A B P) (hb : ∀ a, ∀ᵐ ω ∂P, B ω ≠ a) :
    ∀ᵐ ω ∂P, A ω ≠ B ω := by
  have hh : ∀ᵐ z ∂(P.map A).prod (P.map B), z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    exact .of_forall fun a => ((ae_map_iff hB.aemeasurable
      (measurableSet_singleton a).compl).2 (hb a)).mono fun b h => (show b ≠ a from h).symm
  rw [← hi.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable] at hh
  exact ae_of_ae_map (hA.prodMk hB).aemeasurable hh

lemma cut_minima_ne (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hpoint : ∀ a : ℝ, a ≠ 0 → ∀ᵐ ω ∂P, ∀ t, X t ω ≠ a)
    {q T : ℝ≥0} (hq : q < T) :
    ∀ᵐ ω ∂P, minimumCode q (path X ω) - X q ω ≠
      minimumCode (T - q) (fun t => X (q + t) ω - X q ω) := by
  let 𝓕 := augFilt X P
  have h𝓕 := F04.Markov.natural_increment_filtration hX hm
  let A : Ω → ℝ := fun ω => minimumCode q (path X ω) - X q ω
  let Z : Ω → ℝ≥0 → ℝ := fun ω t => X (q + t) ω - X q ω
  let B : Ω → ℝ := fun ω => minimumCode (T - q) (Z ω)
  have hmA : Measurable[𝓕 q] A := (minimumCode_adapted h𝓕.adapted q).sub (h𝓕.adapted q)
  have hmZ : Measurable Z := Measurable.of_eval fun t => (hm _).sub (hm _)
  have hmB : Measurable B := (measurable_minimumCode _).comp hmZ
  have hi : IndepFun A B P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro U V hU hV
    exact (Indep_iff _ _ P).1 (h𝓕.indep q) _ _ (hmA hU)
      ⟨_, measurable_minimumCode _ hV, rfl⟩
  apply independent_ne (hmA.mono (𝓕.le q) le_rfl) hmB hi
  intro a
  exact ((F04.Markov.ident_after hX q).comp (measurable_minimumCode (T - q))).symm.ae_mem_snd
    (measurableSet_singleton a).compl (minimumCode_diffuse hX hm hLaw hpoint (tsub_pos_of_lt hq) a)

lemma unique_minimum (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hpoint : ∀ a : ℝ, a ≠ 0 → ∀ᵐ ω ∂P, ∀ t, X t ω ≠ a) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      (∀ r ≤ T, X s ω ≤ X r ω) → (∀ r ≤ T, X t ω ≤ X r ω) → s = t := by
  have hh : ∀ n : ℕ, ∀ᵐ ω ∂P,
      let q := TopologicalSpace.denseSeq ℝ≥0 n
      q < T → minimumCode q (path X ω) - X q ω ≠
        minimumCode (T - q) (fun r => X (q + r) ω - X q ω) := by
    intro n
    by_cases hq : TopologicalSpace.denseSeq ℝ≥0 n < T
    · exact (cut_minima_ne hX hm hLaw hpoint hq).mono fun ω h _ => h
    · exact .of_forall fun ω h => (hq h).elim
  filter_upwards [hX.cadlag, ae_all_iff.2 hh] with ω hx hh
  suffices hlt : ∀ s t : ℝ≥0, s < t → t ≤ T →
      (∀ r ≤ T, X s ω ≤ X r ω) → (∀ r ≤ T, X t ω ≤ X r ω) → False by
    intro s t hs ht hms hmt
    exact le_antisymm (le_of_not_gt fun h => hlt t s h hs hmt hms)
      (le_of_not_gt fun h => hlt s t h ht hms hmt)
  intro s t hst ht hms hmt
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 hst)
  let q := TopologicalSpace.denseSeq ℝ≥0 n
  have hsq : s < q := hn.1
  have hqt : q < t := hn.2
  have hqT : q < T := hqt.trans_le ht
  have hA : minimumCode q (path X ω) = X s ω :=
    minimumCode_eq_of_min hx hsq.le (fun r hr => hms r (hr.trans hqT.le))
  have hB : minimumCode (T - q) (fun r => X (q + r) ω - X q ω) = X t ω - X q ω := by
    have he : q + (t - q) = t := add_tsub_cancel_of_le hqt.le
    rw [← he]
    apply minimumCode_eq_of_min (cadlag_after hx q) (tsub_le_tsub_right ht q)
    intro r hr
    rw [he]
    exact sub_le_sub_right (hmt (q + r) ((add_le_add le_rfl hr).trans_eq
      (add_tsub_cancel_of_le hqT.le))) _
  exact hh n hqT (by rw [hA, hB, le_antisymm (hms t ht) (hmt s (hsq.le.trans hqT.le))])

#print axioms unique_minimum
end CriticalFK.P32.CauchyRecords
