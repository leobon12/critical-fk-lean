import CriticalFK.P373Internal
import CriticalFK.P522Plan

/-! P1412: the graph of the protected arclength geodesics is Borel on one full-measure set.
The internal distance is replaced by the countable infimum `P373.chains`, which is Borel for
every sample; the arclength identity is tested at rational times clamped to `[0,L]`. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1412

variable {O : Window}

/-- Clamp a time to `[0,L]`. -/
def clamp (L s : ℝ) : ℝ := max 0 (min s L)

theorem clamp_mem {L : ℝ} (hL : 0 ≤ L) (s : ℝ) : clamp L s ∈ Icc 0 L :=
  ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩

theorem clamp_eq {L s : ℝ} (hs : s ∈ Icc 0 L) : clamp L s = s := by
  rw [clamp, min_eq_left hs.2, max_eq_right hs.1]

theorem continuous_clamp (L : ℝ) : Continuous (clamp L) := by
  unfold clamp; fun_prop

/-- Rational tests determine the arclength identity at all clamped times. -/
theorem all_times {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d) {W : Set O}
    (hW : IsOpen W) (α : C(ℝ,O)) (hα : ∀ t, α t ∈ W) (c : ℝ → ℝ) (hc : Continuous c)
    (h : ∀ a b : ℚ, P02.internalDistance d W (α a) (α b) = ENNReal.ofReal |c a - c b|)
    (s t : ℝ) : P02.internalDistance d W (α s) (α t) = ENNReal.ofReal |c s - c t| := by
  have near : ∀ u : ℝ, Tendsto (fun r : ℝ => d (α u, α r)) (𝓝 u) (𝓝 0) ∧
      ∀ᶠ r : ℝ in 𝓝 u, P02.internalDistance d W (α u) (α r) = d (α u, α r) ∧
        P02.internalDistance d W (α r) (α u) = d (α u, α r) := by
    intro u
    constructor
    · have hcont : Continuous fun r : ℝ => d (α u, α r) := d.continuous.comp (by fun_prop)
      have := hcont.tendsto u
      rwa [hd.metric.1] at this
    · obtain ⟨N, hN, -, hloc⟩ := P02.internalDistance_locally_eq d hd W hW (α u) (hα u)
      filter_upwards [α.continuous.continuousAt.preimage_mem_nhds hN] with r hr
      exact ⟨hloc _ (mem_of_mem_nhds hN) _ hr,
        (hloc _ hr _ (mem_of_mem_nhds hN)).trans (hd.metric.2.2.1 _ _)⟩
  let l : Filter (ℚ × ℚ) := comap (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) (𝓝 (s, t))
  have hdense : DenseRange fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have : l.NeBot := comap_neBot fun U hU => by
    obtain ⟨p, hp⟩ := hdense.exists_mem_open isOpen_interior
      ⟨(s, t), mem_interior_iff_mem_nhds.2 hU⟩
    exact ⟨p, interior_subset hp⟩
  have hl : Tendsto (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) l (𝓝 (s, t)) := tendsto_comap
  have h1 : Tendsto (fun p : ℚ × ℚ => (p.1 : ℝ)) l (𝓝 s) := (continuous_fst.tendsto _).comp hl
  have h2 : Tendsto (fun p : ℚ × ℚ => (p.2 : ℝ)) l (𝓝 t) := (continuous_snd.tendsto _).comp hl
  have hg : Tendsto (fun p : ℚ × ℚ => ENNReal.ofReal |c p.1 - c p.2|) l
      (𝓝 (ENNReal.ofReal |c s - c t|)) :=
    ENNReal.tendsto_ofReal
      ((((hc.tendsto s).comp h1).sub ((hc.tendsto t).comp h2)).abs)
  have e1 := (near s).1.comp h1
  have e2 := (near t).1.comp h2
  have hs := h1.eventually (near s).2
  have ht := h2.eventually (near t).2
  apply le_antisymm
  · have hlim := (e1.add hg).add e2
    rw [zero_add, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [hs, ht] with p hp hq
    have a := P46.internalDistance_triangle d hd W (α s) (α p.2) (α t)
    have b := P46.internalDistance_triangle d hd W (α s) (α p.1) (α p.2)
    rw [hp.1, h] at b
    rw [hq.2] at a
    exact a.trans (add_le_add b le_rfl)
  · have hlim := (e1.add (tendsto_const_nhds
      (x := P02.internalDistance d W (α s) (α t)))).add e2
    rw [zero_add, add_zero] at hlim
    refine le_of_tendsto_of_tendsto hg hlim ?_
    filter_upwards [hs, ht] with p hp hq
    have a := P46.internalDistance_triangle d hd W (α p.1) (α t) (α p.2)
    have b := P46.internalDistance_triangle d hd W (α p.1) (α s) (α t)
    rw [hp.2] at b
    rw [hq.1, h] at a
    exact a.trans (add_le_add b le_rfl)

/-- The countable tests; `I` stands for the internal distance. -/
def Tests (I : O → O → ℝ≥0∞) (K : Set O) (p q : O) (γ : C(ℝ,O)) : Prop :=
  range γ ⊆ K ∧ (∀ t ≤ 0, γ t = p) ∧ (∀ r : ℚ, γ (max (I p q).toReal r) = q) ∧
  (∀ a b : ℚ, I (γ (clamp (I p q).toReal a)) (γ (clamp (I p q).toReal b)) =
    ENNReal.ofReal |clamp (I p q).toReal a - clamp (I p q).toReal b|) ∧
  I p q ≠ ∞

theorem tests_iff {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d)
    (v : S18.Witness O) (hv : v.Safe) (γ : C(ℝ,O)) :
    Tests (P02.internalDistance d v.W) v.K v.p₀ v.p₁ γ ↔ P522.ProtectedArc v d γ := by
  have hKW : v.K ⊆ v.W := hv.2.2.2.2.2.1.trans (subset_closure.trans hv.2.2.2.1)
  unfold Tests P522.ProtectedArc S18.ArcGeodesic S18.Witness.length
  set L := (P02.internalDistance d v.W v.p₀ v.p₁).toReal with hLdef
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  constructor
  · rintro ⟨hK, h0, h1, h2, h3⟩
    have hend : ∀ t, L ≤ t → γ t = v.p₁ := by
      have : (fun t : ℝ => γ (max L t)) = fun _ => v.p₁ :=
        Rat.denseRange_cast.equalizer (by fun_prop) continuous_const (funext h1)
      intro t ht
      simpa [max_eq_right ht] using congrFun this t
    refine ⟨⟨hL, h0 0 le_rfl, hend L le_rfl, hK.trans hKW, h0, hend, ?_,
      (ENNReal.ofReal_toReal h3).symm⟩, hK⟩
    intro s hs t ht
    have := all_times hd hv.2.1 (γ.comp ⟨clamp L, continuous_clamp L⟩)
      (fun t => hKW (hK (mem_range_self _))) (clamp L) (continuous_clamp L) h2 s t
    simpa [clamp_eq hs, clamp_eq ht] using this
  · rintro ⟨⟨-, -, -, -, h0, h1, h2, h3⟩, hK⟩
    exact ⟨hK, h0, fun r => h1 _ (le_max_left _ _),
      fun a b => h2 _ (clamp_mem hL _) _ (clamp_mem hL _), h3 ▸ ENNReal.ofReal_ne_top⟩

theorem Gap5_of : P522.Gap5 := by
  intro Ω _ _ O μ _ d v hd hl hv
  unfold P522.BorelArcGraph
  let : MeasurableSpace C(ℝ,O) := borel _
  have : BorelSpace C(ℝ,O) := ⟨rfl⟩
  have : Nonempty O := ⟨v.p₀⟩
  let q := TopologicalSpace.denseSeq O
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq O
  let I : Ω → O → O → ℝ≥0∞ := fun ω => P373.chains v.W q (d ω)
  refine ⟨{z | Tests (I z.1) v.K v.p₀ v.p₁ z.2}, ?_, ?_⟩
  · have hL : Measurable fun z : Ω × C(ℝ,O) => (I z.1 v.p₀ v.p₁).toReal :=
      (P373.measurable_chains v.W q (hd.comp measurable_fst) measurable_const
        measurable_const).ennreal_toReal
    have hev : ∀ {τ : Ω × C(ℝ,O) → ℝ}, Measurable τ →
        Measurable fun z : Ω × C(ℝ,O) => z.2 (τ z) := by
      intro τ hτ
      have hc : Continuous fun p : C(ℝ,O) × ℝ => p.1 p.2 := by fun_prop
      exact hc.measurable.comp (measurable_snd.prodMk hτ)
    have hcl : ∀ a : ℚ, Measurable fun z : Ω × C(ℝ,O) =>
        clamp (I z.1 v.p₀ v.p₁).toReal a := fun a =>
      measurable_const.max (measurable_const.min hL)
    have m1 : MeasurableSet {γ : C(ℝ,O) | range γ ⊆ v.K} := by
      have : {γ : C(ℝ,O) | range γ ⊆ v.K} = ⋂ t : ℝ, {γ | γ t ∈ v.K} := by
        ext γ; simp [range_subset_iff]
      rw [this]
      exact (isClosed_iInter fun t => hv.2.2.2.2.1.isClosed.preimage
        (continuous_eval_const t)).measurableSet
    have m2 : MeasurableSet {γ : C(ℝ,O) | ∀ t ≤ (0 : ℝ), γ t = v.p₀} := by
      simp only [ofPred_forall]
      exact (isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq (continuous_eval_const t) continuous_const).measurableSet
    refine (measurable_snd m1).inter ((measurable_snd m2).inter
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
    · change MeasurableSet {z : Ω × C(ℝ,O) | ∀ r : ℚ, _}
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun r =>
        measurableSet_eq_fun (hev (hL.max measurable_const)) measurable_const
    · change MeasurableSet {z : Ω × C(ℝ,O) | ∀ a b : ℚ, _}
      simp only [ofPred_forall]
      refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
      refine measurableSet_eq_fun (P373.measurable_chains v.W q (hd.comp measurable_fst)
        (hev (hcl a)) (hev (hcl b))) ?_
      exact (measurable_norm.comp ((hcl a).sub (hcl b))).ennreal_ofReal
    · exact (measurableSet_eq_fun (P373.measurable_chains v.W q (hd.comp measurable_fst)
        measurable_const measurable_const) measurable_const).compl
  · filter_upwards [hl] with ω hω
    intro γ
    have hI : I ω = P02.internalDistance (d ω) v.W := by
      funext x y
      exact (P373.internal_eq_chains hω hv.2.1 hq x y).symm
    change Tests (I ω) v.K v.p₀ v.p₁ γ ↔ _
    rw [hI]
    exact tests_iff hω v hv γ

end CriticalFK.P1412
