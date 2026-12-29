import CriticalFK.P1394Read
import CriticalFK.P575Plan
import CriticalFK.P576Facts
import CriticalFK.P576Far
import CriticalFK.P580Local

/-! P1394: Gap6 of the plan P575. Almost every point of the joint limit is a limit of actual readings with
good rings; behind a protected aperture these show a prescription at the target itself, and the first
prescription near the target is available if nothing near it was consumed before. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1394
open I01 F14 S20 P580

/-- As `P576.exists_sample_filter`, with exceptional events of vanishing probability. -/
theorem exists_filter {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {P : ℕ → Measure Ω} {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) {ν : Measure X}
    (h : S03.WeakLimit (fun n => (P n).map (f n)) ν) (hν : IsProbabilityMeasure ν)
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (P n)) {G : ℕ → Set Ω}
    (hG : Tendsto (fun n => P n (G n)ᶜ) atTop (𝓝 0)) :
    ∀ᵐ w ∂ν, ∃ L : Filter (ℕ × Ω), L.NeBot ∧ Tendsto Prod.fst L atTop ∧
      Tendsto (fun q => f q.1 q.2) L (𝓝 w) ∧ ∀ᶠ q in L, q.2 ∈ G q.1 := by
  filter_upwards [Measure.support_mem_ae (μ := ν)] with w hw
  refine ⟨(comap Prod.fst atTop ⊓ comap (fun q => f q.1 q.2) (𝓝 w)) ⊓ 𝓟 {q | q.2 ∈ G q.1},
    ?_, tendsto_comap.mono_left (inf_le_left.trans inf_le_left),
    tendsto_comap.mono_left (inf_le_left.trans inf_le_right),
    mem_inf_of_right (mem_principal_self _)⟩
  rw [inf_principal_neBot_iff]
  intro S hS
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_inf_iff_superset.mp hS
  obtain ⟨A',hA',hAA⟩ := mem_comap.mp hA
  obtain ⟨B',hB',hBB⟩ := mem_comap.mp hB
  obtain ⟨O,hOB,hO,hwO⟩ := mem_nhds_iff.mp hB'
  have hpos : 0 < ν O := Measure.mem_support_iff_forall w |>.mp hw O (hO.mem_nhds hwO)
  obtain ⟨δ,hδ0,hδ⟩ := exists_between hpos
  have hpm : ∀ᶠ n in atTop, IsProbabilityMeasure ((P n).map (f n)) := hp.mono fun n hn =>
    (Measure.isProbabilityMeasure_map_iff (hf n).aemeasurable).2 hn
  have hlim := hδ.trans_le (P576.weak_open_le h hν hpm hO)
  obtain ⟨n,h1,h2,h3⟩ := ((eventually_lt_of_lt_liminf hlim).and
    ((hG.eventually (gt_mem_nhds hδ0)).and hA')).exists
  rw [Measure.map_apply (hf n) hO.measurableSet] at h1
  obtain ⟨x,hx,hxG⟩ : ∃ x ∈ f n ⁻¹' O, x ∈ G n := by
    by_contra hc
    push Not at hc
    exact absurd (measure_mono (μ := P n) (show f n ⁻¹' O ⊆ (G n)ᶜ from hc)) (not_le.2 (h2.trans h1))
  exact ⟨(n,x),hAB ⟨hAA h3,hBB (hOB hx)⟩,hxG⟩

variable {c : ScaleParameters} {buffers : S19.Buffers} {s : ℕ → LargeParameters} {interval φ : ℕ → ℕ}
  {ν : Measure (PassageArray c.moment)}

/-- Late samples with good rings near almost every point. -/
theorem ae_samples (hs : AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    (hν : IsPassageExtraction c buffers s interval φ ν) (a : Fin c.moment) {D : ℝ} (hD : 0 < D) :
    ∀ᵐ w ∂ν, ∃ L : Filter (ℕ × P576.Sample c), L.NeBot ∧
      Tendsto (fun q => (passageReading c (s (φ q.1)) q.2 0 a)) L (𝓝 (w 0 a)) ∧
      ∀ᶠ q in L, 1 ≤ levelTime c (s (φ q.1)) q.2.2 ∧ 1 ≤ levelPerimeter c (s (φ q.1)) q.2.2 ∧
        q.2.1.1.main.1 = (s (φ q.1)).p ∧ q.2 ∉ BadRing c s D 1 (φ q.1) := by
  have hl := P574.liftFacts c buffers s interval hs hf
  have hG : Tendsto (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) (φ n)
      (P576.Deep c buffers s interval (φ n) ∩ (BadRing c s D 1 (φ n))ᶜ)ᶜ) atTop (𝓝 0) := by
    have h1 := (ring_null (buffers := buffers) (interval := interval) hs hf hD one_pos).comp
      hν.1.tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hν.1.tendsto_atTop.eventually (P576.deep_null hs hf)] with n hn
    rw [compl_inter, compl_compl]
    exact (measure_union_le _ _).trans (by rw [hn, zero_add]; rfl)
  filter_upwards [exists_filter (fun n => measurable_of_countable _) hν.2.2 hν.2.1
    (hν.1.tendsto_atTop.eventually (P574.typical_prob hs hl)) hG] with w ⟨L,h1,h2,h3,h4⟩
  have hc : Continuous fun w : PassageArray c.moment => w 0 a := by fun_prop
  refine ⟨L,h1,(hc.tendsto w).comp h3,?_⟩
  have h5 := (hν.1.tendsto_atTop.comp h2).eventually (levelTime_large hs 1)
  have h6 := (hν.1.tendsto_atTop.comp h2).eventually (perimeter_bounds hs one_pos)
  filter_upwards [h4, h5, h6] with q h4 h5 h6
  exact ⟨h5 _ h4.1.1,(h6 _ h4.1.1).1,h4.1.2.1,h4.2⟩

theorem continuous_kind {d : ℕ} : Continuous (ApertureReading.kind (d := d)) := P576.continuous_kind
theorem continuous_margin {d : ℕ} (K : ℕ) : Continuous fun g : ApertureReading d => g.margin K :=
  (continuous_apply K).comp (continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (P574.apertureHomeo d).continuous)))
theorem continuous_offset : Continuous HelperReading.offset :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp
    P574.helper_inducing.continuous

/-- The aperture reading of a late sample. -/
abbrev sampleAperture (c : ScaleParameters) (s : ℕ → LargeParameters) (φ : ℕ → ℕ) (a : Fin c.moment)
    (i : Fin 2) (b : Bool) (q : ℕ × P576.Sample c) : ApertureReading c.moment :=
  apertureReading q.2.1.1 q.2.1.2 (levelTime c (s (φ q.1)) q.2.2) (levelPerimeter c (s (φ q.1)) q.2.2) a i b

section Point
variable {x : BaseReading c.moment} {L : Filter (ℕ × P576.Sample c)} {a : Fin c.moment} {M : ℕ}
  (hL : Tendsto (fun q => (passageReading c (s (φ q.1)) q.2 0 a)) L (𝓝 x))
  (hq : ∀ᶠ q in L, 1 ≤ levelTime c (s (φ q.1)) q.2.2 ∧ 1 ≤ levelPerimeter c (s (φ q.1)) q.2.2 ∧
        q.2.1.1.main.1 = (s (φ q.1)).p ∧ q.2 ∉ BadRing c s (2*M+3) 1 (φ q.1))
  {i : Fin 2} {b : Bool} (hk : (x.aperture i b).kind ≠ .initialWall)
  (hcr : (x.aperture i b).crossing = ∞) (hm : ⨆ K, (x.aperture i b).margin K = ∞)
include hL

theorem tendsto_sample : Tendsto (sampleAperture c s φ a i b) L (𝓝 (x.aperture i b)) := by
  refine (((continuous_aperture i b).tendsto x).comp hL).congr fun q => ?_
  simp only [Function.comp, P576.reading_main]

include hq hk hcr hm

theorem late_disk : ∀ᶠ q in L, 1 ≤ levelPerimeter c (s (φ q.1)) q.2.2 ∧
    let A := readAperture q.2.1.1 q.2.1.2 (levelTime c (s (φ q.1)) q.2.2) a i b
    ¬ (A.kind = .none ∨ A.kind = .initialWall) ∧
    ∃ y, q.2.1.1.trace.apertureSlot A.step (q.2.1.1.trace.label (q.2.1.2 a).toNat i) = some y ∧
      y < (q.2.1.1.trace.fillingAt A.step).1 ∧
      (2*M+1)*levelPerimeter c (s (φ q.1)) q.2.2 ≤ (q.2.1.1.trace.fillingAt A.step).1 := by
  have ht := tendsto_sample (i := i) (b := b) hL
  obtain ⟨K,hK⟩ := lt_iSup_iff.1 (hm ▸ ENNReal.ofReal_lt_top (r := (2*(M:ℝ)+3)+2))
  have h1 := ((continuous_margin K).tendsto _).comp ht |>.eventually (lt_mem_nhds hK)
  have h2 := (P576.continuous_crossing.tendsto _).comp ht |>.eventually
    (lt_mem_nhds (hcr ▸ ENNReal.ofReal_lt_top (r := (K:ℝ)+3)))
  have h3 := (continuous_kind.tendsto _).comp ht |>.eventually
    ((isOpen_discrete ({.initialWall}ᶜ : Set TransferKind)).mem_nhds hk)
  filter_upwards [h1, h2, h3, hq] with q h1 h2 h3 ⟨h4,h5,h6,h7⟩
  have h := protected_disk h4 h5 (D := 2*(M:ℝ)+3) (by 
    have := Nat.cast_nonneg (α := ℝ) M
    linarith)
    h3 h1 h2 (fun u side runs hx hu => ring_good h6 h7 hx hu)
  refine ⟨h5,h.1,?_⟩
  obtain ⟨y,g1,g2,g3⟩ := h.2
  exact ⟨y,g1,g2,le_trans (le_of_eq (by ring)) g3⟩

/-- The prescription for the target itself is at distance zero. -/
theorem own_zero [L.NeBot] (hi : 2*a.val + i.val < 2*c.moment) :
    ((x.aperture i b).helper ⟨2*a.val + i.val,hi⟩).seedDistance = 0 := by
  have ht := (((continuous_helper ⟨2*a.val + i.val,hi⟩).tendsto _).comp (tendsto_sample (i := i) (b := b) hL))
  refine tendsto_nhds_unique ((cont_seed.tendsto _).comp ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [late_disk hL hq hk hcr hm] with q hq
  obtain ⟨-,h1,y,h2,h3,-⟩ := hq
  symm
  change (helperReading q.2.1.1 q.2.1.2 _ _ a i b (2*a.val + i.val)).seedDistance = 0
  rw [seed_read h1 h2]
  unfold seedDist
  rw [own_seed, h2]
  have : cyclicSeparation (q.2.1.1.trace.fillingAt (readAperture q.2.1.1 q.2.1.2
      (levelTime c (s (φ q.1)) q.2.2) a i b).step).1 (y:ℝ) y = 0 := by
    unfold cyclicSeparation; simp
  simp [this]

/-- The first prescription near the target, if nothing near the target was consumed before. -/
theorem near_ready [L.NeBot] (hM : 2 ≤ M) (j : Fin (2*c.moment))
    (hj : ((x.aperture i b).helper j).seedDistance = 0)
    (hc : ∀ k < j, ((x.aperture i b).helper k).consumption = ∞) :
    ((x.aperture i b).helper j).available = true ∧
    ((M:ℕ):ℝ≥0∞) ≤ ((x.aperture i b).helper j).perimeter ∧
    ((-(1/(M:ℝ)) : ℝ) : EReal) ≤ ((x.aperture i b).helper j).offset ∧
    ((x.aperture i b).helper j).offset ≤ ((1/(M:ℝ) : ℝ) : EReal) := by
  have ht := fun k => ((continuous_helper k).tendsto _).comp (tendsto_sample (i := i) (b := b) hL)
  have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h1 := ((cont_seed.tendsto _).comp (ht j)).eventually
    (gt_mem_nhds (hj ▸ ENNReal.ofReal_pos.2 (show (0:ℝ) < 1/M by positivity)))
  have h2 : ∀ᶠ q in L, ∀ k : Fin (2*c.moment), k < j →
      ENNReal.ofReal (2*M) < ((sampleAperture c s φ a i b q).helper k).consumption := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k < j
    · exact (((cont_consumption.tendsto _).comp (ht k)).eventually
        (lt_mem_nhds (hc k hk ▸ ENNReal.ofReal_lt_top))).mono fun q h _ => h
    · exact Eventually.of_forall fun q h => absurd h hk
  have key : ∀ᶠ q in L, ((sampleAperture c s φ a i b q).helper j).available = true ∧
      ((M:ℕ):ℝ≥0∞) ≤ ((sampleAperture c s φ a i b q).helper j).perimeter ∧
      ∃ v : ℝ, |v| ≤ 1/M ∧ ((sampleAperture c s φ a i b q).helper j).offset = (v : EReal) := by
    filter_upwards [h1, h2, late_disk hL hq hk hcr hm] with q h1 h2 ⟨h3,h4,y,h5,h6,h7⟩
    exact helper_ready h3 hM ((div_le_one hM0).2 (by exact_mod_cast (by omega : 1 ≤ M))) h4 h5 h6 h7 h1
      (fun k hk => h2 ⟨k,hk.trans j.isLt⟩ hk)
  refine ⟨(isClosed_discrete ({true} : Set Bool)).mem_of_tendsto ((cont_available.tendsto _).comp (ht j))
      (key.mono fun q h => h.1),
    ge_of_tendsto ((cont_perimeter.tendsto _).comp (ht j)) (key.mono fun q h => h.2.1),
    ge_of_tendsto ((continuous_offset.tendsto _).comp (ht j)) (key.mono fun q h => ?_),
    le_of_tendsto ((continuous_offset.tendsto _).comp (ht j)) (key.mono fun q h => ?_)⟩
  · obtain ⟨v,hv,h⟩ := h.2.2
    exact (EReal.coe_le_coe_iff.2 (abs_le.1 hv).1).trans_eq h.symm
  · obtain ⟨v,hv,h⟩ := h.2.2
    exact (h : _ = _).le.trans (EReal.coe_le_coe_iff.2 (abs_le.1 hv).2)

end Point

theorem near_some {d : ℕ} {g : ApertureReading d} (h : ∃ k, (g.helper k).seedDistance = 0) :
    ∃ j, nearHelper g = some j ∧ (g.helper j).seedDistance = 0 := by
  obtain ⟨k,hk⟩ := h
  have hex : ∃ k : ℕ, ∃ hk : k < 2*d, (g.helper ⟨k,hk⟩).seedDistance = 0 := ⟨k,k.isLt,hk⟩
  unfold nearHelper
  rw [dite_eq_left hex]
  exact ⟨_,rfl,(Nat.find_spec hex).choose_spec⟩

theorem no_interference {d : ℕ} {g : ApertureReading d} {j : Fin (2*d)} (hj : nearHelper g = some j)
    (h : interferingHelper g = none) : ∀ k < j, (g.helper k).consumption ≠ 0 := by
  intro k hk h0
  have hex : ∃ k : ℕ, ∃ hk : k < 2*d, (g.helper ⟨k,hk⟩).consumption = 0 ∧
      ∃ j, nearHelper g = some j ∧ k < j.val := ⟨k,k.isLt,h0,j,hj,hk⟩
  unfold interferingHelper at h
  rw [dite_eq_left hex] at h
  exact absurd h (by simp)

theorem Gap6_of : CriticalFK.P575.Gap6 := by
  intro _ _ _ _ _ c buffers s interval hb hs hf φ ν hν a
  have hl := P574.liftFacts c buffers s interval hs hf
  have hall : ∀ᵐ w ∂ν, ∀ M : ℕ, ∃ L : Filter (ℕ × P576.Sample c), L.NeBot ∧
      Tendsto (fun q => (passageReading c (s (φ q.1)) q.2 0 a)) L (𝓝 (w 0 a)) ∧
      ∀ᶠ q in L, 1 ≤ levelTime c (s (φ q.1)) q.2.2 ∧ 1 ≤ levelPerimeter c (s (φ q.1)) q.2.2 ∧
        q.2.1.1.main.1 = (s (φ q.1)).p ∧ q.2 ∉ BadRing c s (2*M+3) 1 (φ q.1) :=
    ae_all_iff.2 fun M => ae_samples hs hf hν a (by positivity)
  filter_upwards [hall, P576.aperture_far hb hs hl hf hν a] with w hw hfar ⟨hpos,hprot,hwall⟩ hdich
  obtain ⟨hcr,-⟩ := hfar hpos
  have hm : ⨆ K, (P575.selected (w 0 a)).margin K = ∞ := hprot
  have hwall' : (P575.selected (w 0 a)).kind ≠ .initialWall := hwall
  unfold P575.selected at hcr hm hwall' hdich ⊢
  dsimp only at hcr hm hwall' hdich ⊢
  obtain ⟨j,hj,hj0⟩ := near_some (g := (w 0 a).aperture (positiveHalf (w 0 a).main).coordinate
    (!(positiveHalf (w 0 a).main).forward)) (by
      obtain ⟨L,h1,h2,h3⟩ := hw 2
      exact ⟨⟨2*a.val + (positiveHalf (w 0 a).main).coordinate.val, by omega⟩,
        own_zero h2 h3 hwall' hcr hm _⟩)
  refine ⟨j,hj,fun hnone => ?_⟩
  have hc := no_interference hj hnone
  set g := ((w 0 a).aperture (positiveHalf (w 0 a).main).coordinate
    (!(positiveHalf (w 0 a).main).forward)).helper j with hg
  have key : ∀ M : ℕ, 2 ≤ M → g.available = true ∧ ((M:ℕ):ℝ≥0∞) ≤ g.perimeter ∧
      ((-(1/(M:ℝ)) : ℝ) : EReal) ≤ g.offset ∧ g.offset ≤ ((1/(M:ℝ) : ℝ) : EReal) := by
    intro M hM
    obtain ⟨L,h1,h2,h3⟩ := hw M
    exact near_ready h2 h3 hwall' hcr hm hM j hj0 fun k hk => ((hdich k).2).resolve_left (hc k hk)
  refine ⟨(key 2 le_rfl).1,?_,?_⟩
  · set v := g.offset with hv
    obtain ⟨-,-,h1,h2⟩ := key 2 le_rfl
    have hr : ((v.toReal : ℝ) : EReal) = v := EReal.coe_toReal
      (ne_of_lt (h2.trans_lt (EReal.coe_lt_top _))) (ne_of_gt ((EReal.bot_lt_coe _).trans_le h1))
    have hb : ∀ M : ℕ, 2 ≤ M → |v.toReal| ≤ 1/(M:ℝ) := by
      intro M hM
      obtain ⟨-,-,h1,h2⟩ := key M hM
      rw [← hr] at h1 h2
      exact abs_le.2 ⟨EReal.coe_le_coe_iff.1 h1,EReal.coe_le_coe_iff.1 h2⟩
    refine abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))
    exact ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat 1) (eventually_atTop.2 ⟨2,hb⟩)
  · by_contra hne
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hne
    refine absurd (hn.trans_le ((Nat.cast_le.2 (le_max_left n 2)).trans (key _ (le_max_right n 2)).2.1)) ?_
    exact lt_irrefl _

end CriticalFK.P1394
