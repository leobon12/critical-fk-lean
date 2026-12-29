import CriticalFK.P1910Lim
import CriticalFK.P1910Soft
import CriticalFK.P534Plan

/-! P1910: **sources are fresh in the limit of exact maps** (`P534.Gap5`). At size n the seed of a new disk at the address `a` is uniform and independent
of the past of `a` (`ev_exact`); this passes to the limit where the source coordinate is not 0 (`soft`); and a fresh caller with a boundary has a source
which is not 0 (`zero_null`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1910
open I01

/-- A set whose points lie in almost all sets of a sequence is not larger than the bound of the sequence. -/
theorem late_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Ω} {G : ℕ → Set Ω} {b : ℝ≥0∞} (hb : ∀ j, μ (G j) ≤ b)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → ∀ᶠ j in atTop, ω ∈ G j) : μ S ≤ b := by
  have h1 : μ S ≤ μ (⋃ N, ⋂ j ≥ N, G j) := measure_mono_ae (h.mono fun ω hω hS => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω hS)
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩)
  have hm : Monotone fun N => ⋂ j ≥ N, G j := fun N M hNM => biInter_subset_biInter_left fun j hj => le_trans hNM hj
  refine h1.trans ?_
  rw [hm.measure_iUnion]
  exact iSup_le fun N => (measure_mono (biInter_subset_of_mem (show N ∈ {j | j ≥ N} from le_refl N))).trans (hb N)

theorem seed_zero : seedLaw {0} = 0 := by
  unfold seedLaw
  exact measure_mono_null (fun _ h => h) (Measure.restrict_apply_le _ _ |>.trans (by simp) |>.antisymm zero_le)

section
variable {Ω : Type} [MeasurableSpace Ω] {x : PrimaryData Ω} {n : ℕ → ℕ}

/-- One finite stage, seen on the sample space of the extraction. -/
theorem stage_free (hx : ∀ j, Measurable (x.finite j) ∧ x.law.map (x.finite j) = exactPalmLaw (n j) (x.scale j)) (a : S12.Address) (j : ℕ)
    (C : Set Past) (V : Set ℝ) (hC : MeasurableSet C) (hV : MeasurableSet V) :
    x.law ((x.finite j ⁻¹' Ev (x.scale j) a univ univ) ∩ (fun ω => finPast (x.scale j) a (x.finite j ω)) ⁻¹' C ∩
        (fun ω => srcOf (finitePrimary (x.finite j ω) (x.scale j) (pairAreaUnit (x.scale j)) a)) ⁻¹' V) =
      x.law ((x.finite j ⁻¹' Ev (x.scale j) a univ univ) ∩ (fun ω => finPast (x.scale j) a (x.finite j ω)) ⁻¹' C) * seedLaw V := by
  have e : ∀ W : Set ℝ, (x.finite j ⁻¹' Ev (x.scale j) a univ univ) ∩ (fun ω => finPast (x.scale j) a (x.finite j ω)) ⁻¹' C ∩
        (fun ω => srcOf (finitePrimary (x.finite j ω) (x.scale j) (pairAreaUnit (x.scale j)) a)) ⁻¹' W = x.finite j ⁻¹' Ev (x.scale j) a C W := by
    intro W
    ext ω
    constructor
    · rintro ⟨⟨⟨-, K, h1, -⟩, h2⟩, h3⟩
      rw [mem_preimage, src_born h1] at h3
      exact ⟨h2, K, h1, h3⟩
    · rintro ⟨h2, K, h1, h3⟩
      exact ⟨⟨⟨mem_univ _, K, h1, mem_univ _⟩, h2⟩, by rw [mem_preimage, src_born h1]; exact h3⟩
  have e' := e univ
  rw [preimage_univ, inter_univ] at e'
  rw [e V, e', ← Measure.map_apply (hx j).1 (ev_measurable _ _ hC hV), ← Measure.map_apply (hx j).1 (ev_measurable _ _ hC .univ), (hx j).2]
  exact ev_exact _ _ _ _ hC hV

/-- The good samples: all nodes converge. -/
def Lim (x : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ a, Tendsto (fun j => finitePrimary (x.finite j ω) (x.scale j) (pairAreaUnit (x.scale j)) a) atTop (𝓝 ((x.limit ω).tree a))

/-- A positive caller with a boundary has a source which is not 0. -/
theorem zero_null (hP : Tendsto x.scale atTop atTop)
    (hx : ∀ j, Measurable (x.finite j) ∧ x.law.map (x.finite j) = exactPalmLaw (n j) (x.scale j)) (hl : ∀ᵐ ω ∂x.law, Lim x ω) (a : S12.Address) :
    x.law {ω | (x.limit ω).positive a = true ∧ 0 < (x.limit ω).perimeter a ∧ srcOf ((x.limit ω).tree a) = 0} = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  obtain ⟨δ, -, h0, h1⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  rw [zero_add]
  refine le_trans (late_le (G := fun j => x.finite j ⁻¹' {z | ¬ P560.SeedGap z a δ}) (b := ENNReal.ofReal δ) (fun j => ?_) ?_) h1.le
  · rw [← Measure.map_apply (hx j).1 (P1692.bad_measurable a δ), (hx j).2]
    exact P1692.bad_exact _ _ _ _
  · filter_upwards [hl] with ω hω hS
    exact seed_small hP hω hS.1 hS.2.1 hS.2.2 (ENNReal.ofReal_pos.1 h0)

/-- **Sources are fresh in the limit.** -/
theorem source_clause (hp : IsProbabilityMeasure x.law) (hP : Tendsto x.scale atTop atTop)
    (hx : ∀ j, Measurable (x.finite j) ∧ x.law.map (x.finite j) = exactPalmLaw (n j) (x.scale j))
    (hT : Measurable fun ω => (x.limit ω).tree) (hlab : PrimaryLabels x)
    (hinh : ∀ ω a, (x.limit ω).inherited a = P661.inheritedOf ((x.limit ω).tree a)) : P534.SourceClause x := by
  intro a S hS hf B hB
  obtain ⟨C0, hC0, rfl⟩ := hS
  obtain ⟨i1, i2⟩ := past_space
  have ip : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have hl : ∀ᵐ ω ∂x.law, Lim x ω := hlab.mono fun ω h a => (h a).2.2.2
  let w' : Ω → Past := limPast x a
  let s' : Ω → ℝ := fun ω => srcOf ((x.limit ω).tree a)
  have hw' : Measurable w' := limPast_measurable hT a
  have hs' : Measurable s' := srcOf_measurable.comp ((measurable_pi_apply a).comp hT)
  have key := fun (C : Set Past) (V : Set ℝ) (hC : MeasurableSet C) (hV : MeasurableSet V) =>
    soft (μ := x.law) (κ := seedLaw) seed_zero (E := fun j => x.finite j ⁻¹' Ev (x.scale j) a univ univ)
      (w := fun j ω => finPast (x.scale j) a (x.finite j ω))
      (s := fun j ω => srcOf (finitePrimary (x.finite j ω) (x.scale j) (pairAreaUnit (x.scale j)) a))
      (fun j => (finPast_measurable _ a).comp (hx j).1)
      (fun j => srcOf_measurable.comp ((measurable_pi_apply a).comp ((P1468.finite_measurable (x.scale j)).comp (hx j).1)))
      (fun j => (hx j).1 (ev_measurable _ a .univ .univ))
      (fun j ω hω => src_off (fun ⟨K, hK⟩ => hω ⟨mem_univ _, K, hK, mem_univ _⟩) _ _)
      (stage_free hx a) hw' hs' (hl.mono fun ω h => ⟨past_lim hP h a, src_lim h a⟩) hC hV
  -- the past with no inherited rim
  let g : Past → (ℕ → Unit ⊕ S12.PrimaryNode) × ℝ × Bool × Option (ℝ × ℝ) := fun t => (t.1, t.2.1, t.2.2, none)
  have hg : Measurable g := measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const))
  have hread : ∀ ω, (x.limit ω).inherited a = none → P599.pastRead x a ω = g (w' ω) := fun ω h => by
    unfold P599.pastRead
    rw [h]; rfl
  have hnone : ∀ ω, s' ω ≠ 0 → (x.limit ω).inherited a = none := fun ω h => by
    rw [hinh]
    change srcOf _ ≠ 0 at h
    cases ht : (x.limit ω).tree a with
    | inl u => rfl
    | inr v => rw [ht] at h; exact ite_eq_right h
  have hpos : ∀ᵐ ω ∂x.law, P599.pastRead x a ω ∈ C0 → s' ω ≠ 0 := by
    have hz := measure_eq_zero_iff_ae_notMem.1 (zero_null hP hx hl a)
    filter_upwards [hl, hz] with ω h1 h2 hS hs
    obtain ⟨h3, h4⟩ := hf ω hS
    obtain ⟨v, hv⟩ : ∃ v, (x.limit ω).tree a = .inr v := by
      cases ht : (x.limit ω).tree a with
      | inr v => exact ⟨v, rfl⟩
      | inl u => rw [P1641.perimeter_eq, ht] at h4; exact absurd h4 (lt_irrefl _)
    rcases h3 with rfl | h3 | h3
    · exact h2 ⟨root_positive h1 hv, h4, hs⟩
    · exact h2 ⟨h3, h4, hs⟩
    · have h5 : (x.limit ω).inherited a = some ⟨0, 1⟩ := by
        change srcOf _ = 0 at hs
        rw [hv] at hs
        rw [hinh, hv]; exact ite_eq_left hs
      have h6 : S11.inheritedTargets id ((x.limit ω).inherited a) = ∅ := h3
      rw [h5] at h6
      have : (1 / 2 : ℝ) ∈ S11.inheritedTargets id (some (⟨0, 1⟩ : S11.TargetInterval ℝ)) := by
        change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
        norm_num
      rw [h6] at this; exact this
  have e1 : (P599.pastRead x a ⁻¹' C0 : Set Ω) =ᵐ[x.law] (w' ⁻¹' (g ⁻¹' C0) ∩ {ω | s' ω ≠ 0} : Set Ω) := by
    filter_upwards [hpos] with ω h
    refine propext ⟨fun h1 => ⟨?_, h h1⟩, fun h1 => ?_⟩
    · have := hread ω (hnone ω (h h1))
      change g (w' ω) ∈ C0
      rw [← this]; exact h1
    · change P599.pastRead x a ω ∈ C0
      rw [hread ω (hnone ω h1.2)]; exact h1.1
  have e2 : (P599.pastRead x a ⁻¹' C0 ∩ {ω | ∃ u ∈ B, (x.limit ω).source a = some u} : Set Ω) =ᵐ[x.law]
      (w' ⁻¹' (g ⁻¹' C0) ∩ {ω | s' ω ≠ 0} ∩ s' ⁻¹' B : Set Ω) := by
    filter_upwards [e1, hlab] with ω h h1
    have h' : (P599.pastRead x a ω ∈ C0) = (ω ∈ (w' ⁻¹' (g ⁻¹' C0) ∩ {ω | s' ω ≠ 0} : Set Ω)) := h
    change (P599.pastRead x a ω ∈ C0 ∧ ∃ u ∈ B, (x.limit ω).source a = some u) = (ω ∈ (w' ⁻¹' (g ⁻¹' C0) ∩ {ω | s' ω ≠ 0} : Set Ω) ∧ s' ω ∈ B)
    rw [← h']
    refine propext (and_congr_right fun hS => ?_)
    obtain ⟨h3, h4⟩ := hf ω hS
    have h5 : (x.limit ω).source a = some ((x.limit ω).sources (Encodable.encode a)) := by
      have h6 : (x.limit ω).fresh a := h3
      unfold PrimaryLimit.source S12.sourceFraction
      rw [ite_eq_left h6, ite_eq_left h4]
    have h7 : s' ω = (x.limit ω).sources (Encodable.encode a) := by
      change srcOf _ = _
      cases ht : (x.limit ω).tree a with
      | inl u => rw [P1641.perimeter_eq, ht] at h4; exact absurd h4 (lt_irrefl _)
      | inr v => exact ((h1 a).2.2.1 v ht).2 h3 h4
    rw [h5, h7]
    simp
  change x.law (P599.pastRead x a ⁻¹' C0 ∩ {ω | ∃ u ∈ B, (x.limit ω).source a = some u}) = x.law (P599.pastRead x a ⁻¹' C0) * _
  rw [measure_congr e2, measure_congr e1, key _ _ (hg hC0) hB, P661.seed_open hB]

end

/-- **Gap 5 of P534.** -/
theorem Gap5_of : CriticalFK.P534.Gap5 := by
  intro Ω _ x n hp hn hsc hx hT hlab hinh
  refine source_clause hp ?_ hx hT hlab hinh
  rw [hsc]
  exact P534.unitScale_tendsto.comp hn

end CriticalFK.P1910
#print axioms CriticalFK.P1910.Gap5_of
