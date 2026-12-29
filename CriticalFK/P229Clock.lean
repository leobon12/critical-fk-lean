import CriticalFK.P229RawClock
import CriticalFK.P162Adapters
import CriticalFK.P31JumpAlgebra
import CriticalFK.S11DefsBirths

/-! P229: transfer of the small-jump clock to the corner law by its surviving
prefixes, and the readout with finitely many jumps removed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P229
open S11

/-- The path stopped at `q`, as a càdlàg path. -/
def stopCadlag (q : ℝ≥0) (w : F04.CadlagPath) : F04.CadlagPath :=
  ⟨F04.stoppedPrefix q w.val, P162.cadlag_stop w.2 q⟩

def shiftCadlag (z : ℝ × ℝ) (w : F04.CadlagPath) : F04.CadlagPath :=
  ⟨F04.translatedPath z w, IsCadlag.const.add w.2⟩

lemma measurable_stopCadlag (q : ℝ≥0) : Measurable (stopCadlag q) :=
  ((F04.measurable_stoppedPrefix q).comp measurable_subtype_coe).subtype_mk

lemma measurable_shiftCadlag (z : ℝ × ℝ) : Measurable (shiftCadlag z) :=
  (F04.measurable_translatedPath z).subtype_mk

/-- Local absolute continuity in the form needed here: an almost sure property of the
stopped translated raw path holds for the corner path stopped before its lifetime.
No measurability of the property is needed. -/
theorem corner_of_raw {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (q : ℝ≥0)
    {Φ : F04.CadlagPath → Prop}
    (h : ∀ᵐ w ∂S07.rawCauchyLaw, Φ (stopCadlag q (shiftCadlag z w))) :
    ∀ᵐ v ∂S07.cornerLaw z, (q : ℝ≥0∞) < v.1 → Φ (stopCadlag q v.2) := by
  have hQ := cornerLaw_spec hz
  have := hQ.1
  have := P164.rawCauchyLaw_spec.1
  have hs : MeasurableSet {v : S07.CornerPath | (q : ℝ≥0∞) < v.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hm1 : Measurable (fun v : S07.CornerPath => stopCadlag q v.2) :=
    (measurable_stopCadlag q).comp measurable_snd
  have hm2 : Measurable (fun w : F04.CadlagPath => stopCadlag q (shiftCadlag z w)) :=
    (measurable_stopCadlag q).comp (measurable_shiftCadlag z)
  have hmap : ((S07.cornerLaw z).restrict {v | (q : ℝ≥0∞) < v.1}).map
      (fun v => stopCadlag q v.2) =
      (S07.rawCauchyLaw.withDensity (F04.survivingDensity z q)).map
        (fun w => stopCadlag q (shiftCadlag z w)) := by
    apply Measure.ext
    intro A hA
    change MeasurableSet[MeasurableSpace.comap (fun w : F04.CadlagPath => w.val) inferInstance] A at hA
    obtain ⟨B, hB, rfl⟩ := hA
    have h1 := congrArg (fun μ : Measure F04.CoordinatePath => μ B) (hQ.2.2.2 q)
    have h1 := (Measure.map_apply (measurable_subtype_coe.comp hm1) hB).symm.trans
      (h1.trans (Measure.map_apply (measurable_subtype_coe.comp hm2) hB))
    rw [Measure.map_apply hm1 (measurable_subtype_coe hB),
      Measure.map_apply hm2 (measurable_subtype_coe hB)]
    exact h1
  have h2 : ∀ᵐ y ∂S07.rawCauchyLaw.map (fun w => stopCadlag q (shiftCadlag z w)), Φ y :=
    ThickPoints.Ha.ae_map_of_ae hm2 h
  have h3 : ∀ᵐ y ∂(S07.rawCauchyLaw.withDensity (F04.survivingDensity z q)).map
      (fun w => stopCadlag q (shiftCadlag z w)), Φ y :=
    ((withDensity_absolutelyContinuous _ _).map hm2).ae_le h2
  rw [← hmap] at h3
  exact (ae_restrict_iff' hs).mp (ae_of_ae_map hm1.aemeasurable h3)

lemma leftLim_stop {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {q u : ℝ≥0} (hu : u ≤ q) :
    Function.leftLim (fun s => f (min s q)) u = Function.leftLim f u := by
  rcases eq_or_ne (𝓝[<] u) ⊥ with h | h
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h, min_eq_left hu]
  · have : (𝓝[<] u).NeBot := ⟨h⟩
    refine leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim u).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [min_eq_left (le_of_lt (lt_of_lt_of_le hs hu))]

lemma jump_stop {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {q u : ℝ≥0} (hu : u ≤ q) :
    MoT.Lev.jump (fun s => f (min s q)) u = MoT.Lev.jump f u := by
  unfold MoT.Lev.jump
  rw [leftLim_stop hf hu]
  dsimp only
  rw [min_eq_left hu]

lemma jump_shift (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (c : ℝ) (u : ℝ≥0) :
    MoT.Lev.jump (fun s => c + f s) u = MoT.Lev.jump f u := by
  rw [P31.jump_add (f := fun _ => c) IsCadlag.const hf, P31.jump_continuous continuous_const,
    zero_add]

lemma sideClock_congr {f g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (h : ∀ u ≤ T, MoT.Lev.jump f u = MoT.Lev.jump g u) (hf : SideClock f T) : SideClock g T := by
  refine hf.congr (Eventually.of_forall fun δ t ht => ?_)
  have : bigJumps f δ t = bigJumps g δ t := by
    ext u
    refine and_congr_right fun hu => ?_
    rw [h u (hu.2.trans ht)]
  dsimp only
  rw [this]

/-- The clock holds for the corner path on every compact surviving interval. -/
theorem corner_clock {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂S07.cornerLaw z, ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ a,
      SideClock (S07.sidePath v a) T := by
  have key : ∀ q : ℚ≥0, ∀ᵐ v ∂S07.cornerLaw z, ((q : ℝ≥0) : ℝ≥0∞) < v.1 →
      ∀ a, SideClock (fun t => S07.coordinate a ((stopCadlag (q : ℝ≥0) v.2).val t)) q := by
    intro q
    refine corner_of_raw hz q (Φ := fun y => ∀ a,
      SideClock (fun t => S07.coordinate a (y.val t)) q) ?_
    filter_upwards [raw_clock] with w hw a
    refine sideClock_congr (fun u hu => ?_) (hw a q)
    have h1 := jump_stop (P164.coord_cadlag a (shiftCadlag z w)) hu
    have h2 := jump_shift _ (P164.coord_cadlag a w) (S07.coordinate a z) u
    refine h2.symm.trans (Eq.trans ?_ h1.symm)
    congr 1
    funext s
    exact (P164.coordinate_add a z (w.val s)).symm
  filter_upwards [ae_all_iff.mpr key] with v hv T hT a
  obtain ⟨t', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hT
  obtain ⟨q, hq1, hq2⟩ := P164.rat_between (ENNReal.coe_lt_coe.mp h1)
  have h3 := hv q ((ENNReal.coe_lt_coe.mpr hq2).trans h2) a
  exact (sideClock_congr (fun u hu => jump_stop (P164.coord_cadlag a v.2) hu) h3).mono
    (Iic_subset_Iic.mpr hq1.le)

/-! Deterministic readout. -/

variable {v : S07.CornerPath} {T : ℝ≥0}

lemma finite_bigJumps {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) :
    (bigJumps f δ t).Finite :=
  (MoT.Pf.S27_F1.finite_jumps hf hδ t).subset fun _ hu =>
    ⟨hu.1.2, hu.2.trans_le (le_abs_self _)⟩

/-- The count on a segment, up to the number of removed jumps. -/
lemma count_segment (hT : (T : ℝ≥0∞) < v.1) (a : S07.Side) {δ : ℝ} (hδ : 0 < δ)
    (F : Finset (ℝ≥0 × S07.Side)) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    |positiveJumpCount v a s t δ F - (((bigJumps (S07.sidePath v a) δ t).ncard : ℝ) -
      (bigJumps (S07.sidePath v a) δ s).ncard)| ≤ F.card := by
  have hcad : IsCadlag (S07.sidePath v a) := P164.coord_cadlag a v.2
  set A := bigJumps (S07.sidePath v a) δ t with hA
  set B := bigJumps (S07.sidePath v a) δ s with hB
  set C := {u : ℝ≥0 | u ∈ Ioc s t ∧ (u : ℝ≥0∞) < v.1 ∧
    δ < S07.sideJump v a u ∧ (u, a) ∉ F} with hC
  have fA : A.Finite := finite_bigJumps hcad hδ t
  have hBA : B ⊆ A := fun u hu => ⟨⟨hu.1.1, hu.1.2.trans hst⟩, hu.2⟩
  have h1 : ((A \ B).ncard : ℝ) = A.ncard - B.ncard := by
    rw [ncard_sdiff hBA (fA.subset hBA), Nat.cast_sub (ncard_le_ncard hBA fA)]
  have hCA : C ⊆ A \ B := fun u hu =>
    ⟨⟨⟨(zero_le (a := s)).trans_lt hu.1.1, hu.1.2⟩, hu.2.2.1⟩, fun h => absurd h.1.2 hu.1.1.not_ge⟩
  have hAC : A \ B ⊆ C ∪ (F.image Prod.fst : Finset ℝ≥0) := by
    rintro u ⟨hu, hub⟩
    have hsu : s < u := by
      by_contra h; exact hub ⟨⟨hu.1.1, not_lt.mp h⟩, hu.2⟩
    by_cases hF : (u, a) ∈ F
    · exact .inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hF, rfl⟩))
    · exact .inl ⟨⟨hsu, hu.1.2⟩,
        (ENNReal.coe_le_coe.mpr (hu.1.2.trans ht)).trans_lt hT, hu.2, hF⟩
  have fD : (A \ B).Finite := fA.subset sdiff_subset
  have h2 : (C.ncard : ℝ) ≤ (A \ B).ncard := by exact_mod_cast ncard_le_ncard hCA fD
  have h3 : ((A \ B).ncard : ℝ) ≤ C.ncard + F.card := by
    have h4 := ncard_le_ncard hAC ((fD.subset hCA).union (Finset.finite_toSet _))
    have h5 := ncard_union_le C ((F.image Prod.fst : Finset ℝ≥0) : Set ℝ≥0)
    rw [ncard_coe_finset] at h5
    exact_mod_cast h4.trans (h5.trans (Nat.add_le_add_left Finset.card_image_le _))
  change |(C.ncard : ℝ) - _| ≤ _
  rw [← h1, abs_le]
  constructor <;> linarith

theorem uniformClock_of (hT : (T : ℝ≥0∞) < v.1)
    (h : ∀ a, SideClock (S07.sidePath v a) T) : UniformClock v T := by
  intro F η hη
  have h1 : ∀ a, ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ t ≤ T,
      |2 * ε * ((bigJumps (S07.sidePath v a) ε t).ncard : ℝ) - t| < η / 4 := by
    intro a
    have := Metric.tendstoUniformlyOn_iff.mp (h a) (η / 4) (by positivity)
    obtain ⟨δ, hδ, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp this
    refine ⟨δ, hδ, fun ε hε t ht => ?_⟩
    have := hs hε t ht
    rwa [dist_comm, Real.dist_eq] at this
  obtain ⟨δ₁, hδ₁, k1⟩ := h1 .left
  obtain ⟨δ₂, hδ₂, k2⟩ := h1 .right
  have hM : (0 : ℝ) < 4 * (F.card + 1) := by positivity
  refine ⟨min (min δ₁ δ₂) (η / (4 * (F.card + 1))),
    lt_min (lt_min hδ₁ hδ₂) (by positivity), fun ε hε s hs t ht => ?_⟩
  have hε0 := hε.1
  have hε1 : ε < δ₁ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε < δ₂ := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεF : ε * (4 * (F.card + 1)) < η :=
    (lt_div_iff₀ hM).mp (hε.2.trans_le (min_le_right _ _))
  have hside : ∀ a, |2 * ε * positiveJumpCount v a s t ε F - (t - s : ℝ≥0)| < η := by
    intro a
    have hc := count_segment hT a hε0 F ht.1 ht.2
    have hk : ∀ r ≤ T, |2 * ε * ((bigJumps (S07.sidePath v a) ε r).ncard : ℝ) - r| < η / 4 := by
      cases a
      · exact k1 ε ⟨hε0, hε1⟩
      · exact k2 ε ⟨hε0, hε2⟩
    have ht' := abs_lt.mp (hk t ht.2)
    have hs' := abs_lt.mp (hk s hs.2)
    have hc' := abs_le.mp hc
    have hb1 := mul_le_mul_of_nonneg_left hc'.1 (by positivity : (0 : ℝ) ≤ 2 * ε)
    have hb2 := mul_le_mul_of_nonneg_left hc'.2 (by positivity : (0 : ℝ) ≤ 2 * ε)
    rw [NNReal.coe_sub ht.1, abs_lt]
    constructor <;> nlinarith
  refine ⟨hside, ?_⟩
  have hl := abs_lt.mp (hside .left)
  have hr := abs_lt.mp (hside .right)
  unfold bothPositiveCount
  rw [abs_lt]
  constructor <;> linarith

theorem elapsedClock_of {s t : ℝ≥0} (hst : s ≤ t) (h : UniformClock v t)
    (F : Finset (ℝ≥0 × S07.Side)) : elapsedClock v s t F = (t : ℝ) - s := by
  apply Tendsto.limUnder_eq
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hd⟩ := h F η hη
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ∈ Ioo 0 δ := by
    refine ⟨by positivity, lt_of_le_of_lt ?_ hN⟩
    gcongr
  have := (hd _ h1 s ⟨zero_le, hst⟩ t ⟨hst, le_rfl⟩).2
  rwa [NNReal.coe_sub hst] at this

/-- What both clock statements say of one path. -/
def ClockReadout (v : S07.CornerPath) : Prop :=
  (∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → UniformClock v T) ∧
    ∀ (F : Finset (ℝ≥0 × S07.Side)) (s t : ℝ≥0), s ≤ t → (t : ℝ≥0∞) < v.1 →
      elapsedClock v s t F = (t : ℝ) - s

theorem corner_readout {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂S07.cornerLaw z, ClockReadout v := by
  filter_upwards [corner_clock hz] with v hv
  have h1 : ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → UniformClock v T := fun T hT =>
    uniformClock_of hT (hv T hT)
  exact ⟨h1, fun F s t hst ht => elapsedClock_of hst (h1 t ht) F⟩

end CriticalFK.P229
