import CriticalFK.P1644Marks

/-! P2130: almost no level is a value (or a left limit) of a side of a node of the limit tree before its lifetime. For the Cauchy path this is
`P1644.avoid_level` and Fubini; it goes to the corner path by `P143.transfer`, and to the nodes as in `P1644Corner`, `P1644Law`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2130
open F04 F04.Jumps P143 S07 P1644 I01 S12

/-- The levels which a side takes before the lifetime. -/
def Hit (S : Sides) : Set ℝ := {h | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.2 ∧ ∃ i, Val (S.1 i).val t h}

def Hol (S : Sides) : Prop := ∀ᵐ h : ℝ, h ∉ Hit S

theorem meas_ex {X : Type*} [MeasurableSpace X] {W : X → Fin 2 → SP} (hW : Measurable W) {t : X → ℝ≥0} (ht : Measurable t)
    {h : X → ℝ} (hh : Measurable h) : MeasurableSet {x | ∃ i, Val (W x i).val (t x) (h x)} := by
  have e : {x | ∃ i, Val (W x i).val (t x) (h x)} = ⋃ i, {x | Val (W x i).val (t x) (h x)} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
  rw [e]
  exact .iUnion fun i => meas_Val ((measurable_pi_apply i).comp hW) ht hh

theorem hit_null (ν : Measure (Sides × ℝ)) [SFinite ν] : NullMeasurableSet {q : Sides × ℝ | q.2 ∈ Hit q.1} ν := by
  have e : {q : Sides × ℝ | q.2 ∈ Hit q.1} = {q : Sides × ℝ | ∃ t : ℝ≥0, (q, t) ∈ {x : (Sides × ℝ) × ℝ≥0 |
      (x.2 : ℝ≥0∞) < x.1.1.2 ∧ ∃ i, Val (x.1.1.1 i).val x.2 x.1.2}} := rfl
  rw [e]
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj ν ?_
  exact (measurableSet_lt measurable_snd.coe_nnreal_ennreal measurable_fst.fst.snd).inter
    (meas_ex measurable_fst.fst.fst measurable_snd measurable_fst.snd)

theorem hol_null (ν : Measure Sides) [SFinite ν] : NullMeasurableSet {S | Hol S} ν := section_null (hit_null (ν.prod volume))

theorem hol_dil {S S' : Sides} {L : ℝ} {c : ℝ≥0} (D : ∀ i, Dil L c (S.1 i).val (S'.1 i).val)
    (hl : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S'.2 → ((c * t : ℝ≥0) : ℝ≥0∞) < S.2) (h : Hol S) : Hol S' := by
  have hL := (D 0).pos
  have h1 : volume ((fun y : ℝ => L⁻¹ * y) ⁻¹' Hit S) = 0 := by
    rw [Real.volume_preimage_mul_left (inv_ne_zero hL.ne'), measure_eq_zero_iff_ae_notMem.2 h, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy
  rintro ⟨t, ht, i, hv⟩
  refine hy ⟨c * t, hl t ht, i, ?_⟩
  have := (D i).val hv
  rwa [div_eq_inv_mul] at this

/-! The raw path and the corner path. -/

/-- Levels before the time q. -/
def Low (q : ℝ≥0) (w : CadlagPath) : Set ℝ := {h | ∃ t < q, ∃ i, Val (two w i).val t h}

theorem raw_hol {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) : ∀ᵐ w ∂P, ∀ᵐ h : ℝ, ∀ t i, ¬ Val (two w i).val t h := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have := hμ.prob
  have hpp : IsProbabilityMeasure P := hP.1
  have h1 : ∀ h : ℝ, h ≠ 0 → ∀ᵐ w ∂P, ∀ t i, ¬ Val (two w i).val t h := fun h hh => by
    filter_upwards [hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (avoid_level hμ hh)),
      hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (avoid_level hμ hh))] with w a b t i
    fin_cases i
    · exact a t
    · exact b t
  have h2 : ∀ᵐ h : ℝ, ∀ᵐ w ∂P, (h, w) ∉ {q : ℝ × CadlagPath | ∃ t : ℝ≥0, ∃ i, Val (two q.2 i).val t q.1} := by
    filter_upwards [show ∀ᵐ h : ℝ, h ≠ 0 from measure_eq_zero_iff_ae_notMem.1 (by simp : volume ({0} : Set ℝ) = 0)] with h hh
    filter_upwards [h1 h hh] with w hw
    rintro ⟨t, i, hv⟩
    exact hw t i hv
  have hn : NullMeasurableSet {q : ℝ × CadlagPath | ∃ t : ℝ≥0, ∃ i, Val (two q.2 i).val t q.1} (volume.prod P) := by
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) (volume.prod P)
      (E := {p : (ℝ × CadlagPath) × ℝ≥0 | ∃ i, Val (two p.1.2 i).val p.2 p.1.1})
    exact meas_ex (measurable_two.comp measurable_fst.snd) measurable_snd measurable_fst.fst
  have h4 := ae_swap hn h2
  rw [← Measure.prod_swap] at h4
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h4)] with w hw
  filter_upwards [hw] with h hh t i hv
  exact hh ⟨t, i, hv⟩

theorem low_shift {q : ℝ≥0} {c : ℝ × ℝ} {w w' : CadlagPath} (H : ∀ r < q, w'.val r = c + w.val r) (h : ∀ᵐ y : ℝ, y ∉ Low q w') :
    ∀ᵐ y : ℝ, y ∉ Low q w := by
  have key : ∀ i : Fin 2, ∀ᵐ y : ℝ, ![c.1, c.2] i + y ∉ Low q w' := fun i =>
    measure_eq_zero_iff_ae_notMem.1 (by
      have := measure_preimage_add volume (![c.1, c.2] i) (Low q w')
      rw [measure_eq_zero_iff_ae_notMem.2 h] at this
      exact this)
  filter_upwards [ae_all_iff.2 key] with y hy
  rintro ⟨t, ht, i, hv⟩
  exact hy i ⟨t, ht, i, (sh_two H i).val (two w i).property ht hv⟩

theorem corner_hol {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ v ∂cornerLaw z, Hol (sidesOf v) := by
  obtain ⟨hP, hL⟩ := P149.L5_1_of
  obtain ⟨hQ, -, -⟩ := hL z hz
  have h1 : ∀ᵐ v ∂cornerLaw z, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : CadlagPath | ¬ ∀ᵐ y : ℝ, y ∉ Low (TopologicalSpace.denseSeq ℝ≥0 i) w} := by
    refine ae_all_iff.2 fun i => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · refine (section_null (ν := ν) (ρ := (volume : Measure ℝ)) (A := {q : CadlagPath × ℝ | q.2 ∈ Low (TopologicalSpace.denseSeq ℝ≥0 i) q.1}) ?_).compl
      apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) (ν.prod volume)
        (E := {p : (CadlagPath × ℝ) × ℝ≥0 | p.2 < TopologicalSpace.denseSeq ℝ≥0 i ∧ ∃ i, Val (two p.1.1 i).val p.2 p.1.2})
      exact (measurableSet_lt measurable_snd measurable_const).inter
        (meas_ex (measurable_two.comp measurable_fst.fst) measurable_snd measurable_fst.snd)
    · filter_upwards [raw_hol hP] with w hw
      refine not_not.2 ?_
      filter_upwards [hw] with y hy
      rintro ⟨t, -, k, hv⟩
      exact hy t k hv
    · intro w w' c H hb hb'
      exact hb (low_shift H hb')
  filter_upwards [h1] with v hv
  have h2 : ∀ᵐ y : ℝ, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 → y ∉ Low (TopologicalSpace.denseSeq ℝ≥0 i) v.2 :=
    ae_all_iff.2 fun i => by
      by_cases h : (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1
      · exact (not_not.1 (hv i h)).mono fun y hy _ => hy
      · exact .of_forall fun y h' => absurd h' h
  filter_upwards [h2] with y hy
  rintro ⟨t, ht, k, hk⟩
  obtain ⟨i, h3, h4⟩ := exists_dn ht
  exact hy i h4 ⟨t, h3, k, hk⟩

theorem split_hol : ∀ᵐ v ∂uniformSplitLaw 1, Hol (sidesOf v) := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf : IsFiniteMeasure (uniformSplitLaw 1) := by
    refine ⟨?_⟩
    rw [uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
    calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
      _ < ⊤ := by simp
  have hn : NullMeasurableSet {v | Hol (sidesOf v)} (uniformSplitLaw 1) :=
    (hol_null ((uniformSplitLaw 1).map sidesOf)).preimage ⟨measurable_sidesOf, Measure.AbsolutelyContinuous.rfl⟩
  refine ae_mix hk.aemeasurable hn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  refine corner_hol ⟨?_, ?_⟩
  · simpa using hu.1
  · simpa using hu.2

/-! Nodes. -/

def NodeHol (e : ℝ × P1160.Part) : Prop := Hol (P1644.side e.2.2.2, e.2.1)

theorem nodeHol_null (μ : Measure (ℝ × P1160.Part)) [SFinite μ] : NullMeasurableSet {e | NodeHol e} μ := by
  have m : Measurable fun e : ℝ × P1160.Part => ((P1644.side e.2.2.2, e.2.1) : Sides) := (measurable_side.comp measurable_snd.snd.snd).prodMk measurable_snd.fst
  exact (hol_null (μ.map fun e : ℝ × P1160.Part => ((P1644.side e.2.2.2, e.2.1) : Sides))).preimage ⟨m, Measure.AbsolutelyContinuous.rfl⟩

theorem hol_limPath {v : CornerPath} (hv : Hol (sidesOf v)) (hfin : v.1 ≠ ⊤) {L : ℝ} (hL : 0 < L) :
    Hol (P1644.side (P661.limPath v L), ENNReal.ofReal (L * v.1.toReal)) := by
  have hc : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  refine hol_dil (S := sidesOf v) (c := Real.toNNReal L⁻¹) (L := L) (fun i => ⟨hL, hc, fun t => ?_, (two v.2 i).property⟩) (fun t ht => ?_) hv
  · fin_cases i <;> rfl
  · change (t : ℝ≥0∞) < ENNReal.ofReal (L * v.1.toReal) at ht
    change ((Real.toNNReal L⁻¹ * t : ℝ≥0) : ℝ≥0∞) < v.1
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg] at ht
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL]
    exact ht

open S48 in
theorem fan_hol {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ q ∂pairFanLaw Φ, P1376.Typical Φ q → 0 < q.1 → ∀ (s : Bool) (a : List ℕ) (n : ℕ) (d : Bool),
      NodeHol (q.1, P1160.part (P661.nodeLim Φ n q.1 d (q.2 s) a)) := by
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have h1 : ∀ᵐ z ∂Φ.law, ∀ a, Hol (sidesOf (Φ.path z a)) := by
    have h1 := split_hol
    rw [← (P488.path_law h.1).map_eq] at h1
    exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable
      ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))
  have h2 : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, ∀ a, Hol (sidesOf (Φ.path (q.2 s) a)) := ae_all_iff.2 fun s =>
    Measure.quasiMeasurePreserving_snd.ae ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae h1)
  filter_upwards [h2] with q hq hT hr s a n d
  have hreg := (hT.pair s).1.regular a
  exact hol_limPath (hq s a) hreg.2.1.ne (mul_pos hr (P660.size_pos (hT.pair s).2.1 a []))

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- **Almost every sample**: no side of a node of the limit takes more than a null set of levels. -/
theorem hol_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P965.Extraction p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ a v, (p.limit ω).tree a = .inr v → Hol (P1644.side (P1153.path v), P1153.life v) := by
  have hQ : FanAe NodeHol := fun Ω Z _ _ T Φ h => fan_hol h
  have hN : ∀ (μ : Measure (ℝ × P1160.Part)) [SFinite μ], NullMeasurableSet {e | NodeHol e} μ := fun μ _ => nodeHol_null μ
  have key : ∀ᵐ ω ∂p.law, ∀ A, NodeHol (P1160.val (p.limit ω) A) := by
    rcases hp with hp | ⟨n, hp⟩
    · exact raw_has hQ hN h1 h3 ⟨hp, hm⟩
    · exact exact_has hQ hN h1 h3 hp
  filter_upwards [key] with ω h a v hv
  have := h a
  unfold P1160.val at this
  rwa [hv] at this

end CriticalFK.P2130
#print axioms CriticalFK.P2130.hol_ae
