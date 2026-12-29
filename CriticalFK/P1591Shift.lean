import CriticalFK.P1844Raw
import CriticalFK.P149CornerUniqueness
import CriticalFK.P149CornerLaw
import CriticalFK.P165Corner

/-! P1591, part 2: the corner path after a fixed time; paths which are dead from the lifetime on; the raw pair after a fixed time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1591
open S07 F04

theorem cadlag_after {x : ℝ≥0 → ℝ × ℝ} (hx : IsCadlag x) (q : ℝ≥0) : IsCadlag fun u => x (q + u) :=
  hx.comp_of_monotone_of_continuous (fun s t h => add_le_add le_rfl h) (by fun_prop)

/-- The path from the time `t` on. -/
def tail (t : ℝ≥0) (w : RawPath) : RawPath := ⟨fun u => w.val (t + u), cadlag_after w.2 t⟩

theorem measurable_tail (t : ℝ≥0) : Measurable (tail t) :=
  Measurable.subtype_mk (f := fun w : RawPath => fun u => w.val (t + u))
    (Measurable.of_eval fun u => (measurable_pi_apply (t + u)).comp measurable_subtype_coe)

def rest (t : ℝ≥0) (v : CornerPath) : CornerPath := (v.1 - t, tail t v.2)

theorem measurable_rest (t : ℝ≥0) : Measurable (rest t) :=
  (measurable_fst.sub_const _).prodMk ((measurable_tail t).comp measurable_snd)

theorem rest_jump {q t : ℝ≥0} (h : 0 < t) (v : CornerPath) (a : Side) : sideJump (rest q v) a t = sideJump v a (q + t) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
  have h5 : Tendsto (fun u => q + u) (𝓝[<] t) (𝓝[<] (q + t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((show Continuous fun u : ℝ≥0 => q + u by fun_prop).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (add_lt_add_iff_left q).2 hu
  have h7 : sideLeft (rest q v) a t = sideLeft v a (q + t) :=
    tendsto_nhds_unique ((P142.cadlag_side (rest q v) a).tendsto_nhdsLT_leftLim t) ((P142.cadlag_side v a).tendsto_nhdsLT_leftLim (q + t) |>.comp h5)
  unfold sideJump
  rw [h7]; rfl

/-! ### Dead from the lifetime on -/

/-- A measurable set of paths which are zero from the lifetime on. -/
def Dead : Set CornerPath := {v | ∀ q : ℚ, v.1 < ((q : ℝ).toNNReal : ℝ≥0∞) → v.2.val (q : ℝ).toNNReal = 0}

theorem Dead.meas : MeasurableSet Dead := by
  have : Dead = ⋂ q : ℚ, ({v : CornerPath | v.1 < ((q : ℝ).toNNReal : ℝ≥0∞)}ᶜ ∪ {v | v.2.val (q : ℝ).toNNReal = 0}) := by
    ext v; simp only [Dead, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]; exact forall_congr' fun q => imp_iff_not_or
  rw [this]
  refine .iInter fun q => (measurableSet_lt measurable_fst measurable_const).compl.union ?_
  exact ((measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_snd)) (measurableSet_singleton 0)

theorem Dead.zero {v : CornerPath} (h : v ∈ Dead) {t : ℝ≥0} (ht : v.1 ≤ t) : v.2.val t = 0 := by
  have h1 := (v.2.2.isRightContinuous t).tendsto
  by_contra h0
  have h2 : ∀ᶠ u in 𝓝[>] t, v.2.val u ≠ 0 := h1.eventually (isOpen_ne.mem_nhds h0)
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < b from hb)
  have hq : t < (q : ℝ).toNNReal := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (t.2.trans hq1.le)]; exact hq1
  have hq' : (q : ℝ).toNNReal < b := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (t.2.trans hq1.le)]; exact hq2
  exact hb' ⟨hq, hq'⟩ (h q (ht.trans_lt (by exact_mod_cast hq)))

theorem Dead.of {v : CornerPath} (h : ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0) : v ∈ Dead := fun _ hq => h _ hq.le

theorem Dead.rest {v : CornerPath} (h : v ∈ Dead) (t : ℝ≥0) : rest t v ∈ Dead :=
  Dead.of fun s hs => Dead.zero h (by rw [ENNReal.coe_add]; exact tsub_le_iff_left.1 hs)

/-- The event that the path lives at `r` and its beginning is in `A`. -/
def cyl (r : ℝ≥0) (A : Set RawPath) : Set CornerPath := {v | (r : ℝ≥0∞) < v.1 ∧ P145.stopPath r v.2 ∈ A}

theorem cyl_meas (r : ℝ≥0) {A : Set RawPath} (hA : MeasurableSet A) : MeasurableSet (cyl r A) :=
  (measurableSet_lt measurable_const measurable_fst).inter (((P145.measurable_stopPath r).comp measurable_snd) hA)

theorem cyl_ext {Q R : Measure CornerPath} [IsFiniteMeasure Q] (hQ : ∀ᵐ v ∂ Q, v ∈ Dead) (hR : ∀ᵐ v ∂ R, v ∈ Dead) (hu : Q univ = R univ)
    (h : ∀ r A, MeasurableSet A → Q (cyl r A) = R (cyl r A)) : Q = R := by
  have hQ' : (Q.comap (Subtype.val : Dead → CornerPath)).map Subtype.val = Q := by
    rw [(MeasurableEmbedding.subtype_coe Dead.meas).map_comap, Subtype.range_coe]; exact Measure.restrict_eq_self_of_ae_mem hQ
  have hR' : (R.comap (Subtype.val : Dead → CornerPath)).map Subtype.val = R := by
    rw [(MeasurableEmbedding.subtype_coe Dead.meas).map_comap, Subtype.range_coe]; exact Measure.restrict_eq_self_of_ae_mem hR
  have key : ∀ B, MeasurableSet B → Q B = R B → Q.comap (Subtype.val : Dead → CornerPath) (Subtype.val ⁻¹' B) = R.comap Subtype.val (Subtype.val ⁻¹' B) :=
    fun B hB he => by rw [← Measure.map_apply measurable_subtype_coe hB, ← Measure.map_apply measurable_subtype_coe hB, hQ', hR', he]
  have : IsFiniteMeasure (Q.comap (Subtype.val : Dead → CornerPath)) := ⟨by
    have := key univ .univ hu
    rw [← preimage_univ (f := (Subtype.val : Dead → CornerPath)), ← Measure.map_apply measurable_subtype_coe .univ, hQ']
    exact measure_lt_top _ _⟩
  rw [← hQ', ← hR']
  congr 1
  refine ext_of_generate_finite _ (P149.survivingCylinders_generate Dead fun v hv t => Dead.zero hv) (P149.survivingCylinders_pi Dead) ?_ (key univ .univ hu)
  rintro B ⟨r, A, hA, rfl⟩
  exact key _ (cyl_meas r hA) (h r A hA)

/-! ### The raw pair after a fixed time -/

variable {P : Measure RawPath}

theorem after_law (hP : IsRawCauchyLaw P) (q : ℝ≥0) : P.map (P1844.after q) = P := by
  have := hP.1
  let L : RawPath → ℝ≥0 → ℝ := fun w t => (w.val t).1
  let R : RawPath → ℝ≥0 → ℝ := fun w t => (w.val t).2
  have mL : Measurable L := Measurable.of_eval fun t => ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have mR : Measurable R := Measurable.of_eval fun t => ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  have mA := P1844.after_measurable q
  have eL : P.map (fun w => L (P1844.after q w)) = P.map L := (Markov.ident_after hP.2.1 q).map_eq
  have eR : P.map (fun w => R (P1844.after q w)) = P.map R := (Markov.ident_after hP.2.2.1 q).map_eq
  have hd : Measurable fun (x : ℝ≥0 → ℝ) (u : ℝ≥0) => x (q + u) - x q :=
    Measurable.of_eval fun u => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hi : IndepFun (fun w => L (P1844.after q w)) (fun w => R (P1844.after q w)) P := (hP.2.2.2.1).comp hd hd
  have e : P.map (fun w => (L (P1844.after q w), R (P1844.after q w))) = P.map fun w => (L w, R w) := by
    refine ((indepFun_iff_map_prod_eq_prod_map_map (mL.comp mA).aemeasurable (mR.comp mA).aemeasurable).1 hi).trans ?_
    change (P.map fun w => L (P1844.after q w)).prod (P.map fun w => R (P1844.after q w)) = _
    rw [eL, eR]
    exact ((indepFun_iff_map_prod_eq_prod_map_map mL.aemeasurable mR.aemeasurable).1 hP.2.2.2.1).symm
  let merge : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → CoordinatePath := fun p t => (p.1 t, p.2 t)
  have hm : Measurable merge := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_fst).prodMk ((measurable_pi_apply t).comp measurable_snd)
  have h := congrArg (Measure.map merge) e
  have m2 : Measurable fun w => (L (P1844.after q w), R (P1844.after q w)) := (mL.comp mA).prodMk (mR.comp mA)
  rw [Measure.map_map hm m2, Measure.map_map hm (mL.prodMk mR)] at h
  refine P145.measure_ext_path ?_
  rw [Measure.map_map measurable_subtype_coe mA]
  exact h

theorem split_law (hP : IsRawCauchyLaw P) (q : ℝ≥0) :
    MeasurePreserving (fun w => (P145.stopPath q w, P1844.after q w)) P ((P.map (P145.stopPath q)).prod P) := by
  have := hP.1
  have mS := P145.measurable_stopPath q
  have mA := P1844.after_measurable q
  refine ⟨mS.prodMk mA, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map mS.aemeasurable mA.aemeasurable).1 (P1844.stop_after_indep hP q), after_law hP]

/-! ### The exit time -/

theorem quadrant_open : IsOpen positiveQuadrant := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

theorem exit_lt {x : CoordinatePath} {a : ℝ≥0∞} : quadrantExit x < a ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) < a ∧ x t ∉ positiveQuadrant := by
  simp only [quadrantExit, iInf_lt_iff, Subtype.exists, exists_prop]
  exact exists_congr fun t => and_comm

theorem exit_inside {x : CoordinatePath} {t : ℝ≥0} (h : (t : ℝ≥0∞) < quadrantExit x) : x t ∈ positiveQuadrant := by
  by_contra h0
  exact h.not_ge (iInf_le_of_le ⟨t, h0⟩ le_rfl)

theorem exit_split {x : CoordinatePath} {t : ℝ≥0} (h : (t : ℝ≥0∞) < quadrantExit x) :
    quadrantExit x = t + quadrantExit fun u => x (t + u) := by
  apply le_antisymm
  · rw [← tsub_le_iff_left]
    refine le_iInf fun s => tsub_le_iff_left.2 ?_
    exact iInf_le_of_le ⟨t + s.1, s.2⟩ (by rw [ENNReal.coe_add])
  · refine le_iInf fun u => ?_
    have hu : t ≤ u.1 := by exact_mod_cast (h.trans_le (iInf_le_of_le u le_rfl)).le
    have e : t + (u.1 - t) = u.1 := add_tsub_cancel_of_le hu
    calc (t : ℝ≥0∞) + quadrantExit (fun s => x (t + s)) ≤ t + ((u.1 - t : ℝ≥0) : ℝ≥0∞) :=
          add_le_add le_rfl (iInf_le_of_le ⟨u.1 - t, by change x (t + (u.1 - t)) ∉ _; rw [e]; exact u.2⟩ le_rfl)
      _ = u.1 := by rw [← ENNReal.coe_add, e]

theorem exit_add {x : CoordinatePath} {t r : ℝ≥0} :
    ((t + r : ℝ≥0) : ℝ≥0∞) < quadrantExit x ↔ (t : ℝ≥0∞) < quadrantExit x ∧ (r : ℝ≥0∞) < quadrantExit fun u => x (t + u) := by
  constructor
  · intro h
    have h1 : (t : ℝ≥0∞) < quadrantExit x := (ENNReal.coe_le_coe.2 le_self_add).trans_lt h
    refine ⟨h1, ?_⟩
    rw [exit_split h1, ENNReal.coe_add] at h
    exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 h
  · rintro ⟨h1, h2⟩
    rw [exit_split h1, ENNReal.coe_add]
    exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).2 h2

theorem exit_stop {x y : RawPath} {t : ℝ≥0} (h : ∀ s ≤ t, x.val s = y.val s) (hx : (t : ℝ≥0∞) < quadrantExit x.val) :
    (t : ℝ≥0∞) < quadrantExit y.val := by
  have h0 := exit_inside hx
  rw [h t le_rfl] at h0
  have h1 := (y.2.isRightContinuous t).tendsto.eventually ((P1591.quadrant_open).mem_nhds h0)
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  refine (show (t : ℝ≥0∞) < b by exact_mod_cast hb).trans_le (le_iInf fun s => ?_)
  by_contra hs
  have hs' : s.1 < b := by exact_mod_cast not_le.1 hs
  rcases lt_or_ge t s.1 with h2 | h2
  · exact s.2 (hb' ⟨h2, hs'⟩)
  · exact s.2 (h s.1 h2 ▸ exit_inside ((ENNReal.coe_le_coe.2 h2).trans_lt hx))

theorem exit_aemeas {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {W : X → RawPath} (hW : Measurable W) :
    AEMeasurable (fun x => quadrantExit (W x).val) μ := by
  refine NullMeasurable.aemeasurable (measurable_of_Iio fun a => ?_)
  have he : (fun x => quadrantExit (W x).val) ⁻¹' Iio a = {x | ∃ t : ℝ≥0, (t : ℝ≥0∞) < a ∧ (W x).val t ∉ positiveQuadrant} := by
    ext x; exact exit_lt
  change NullMeasurableSet ((fun x => quadrantExit (W x).val) ⁻¹' Iio a) μ
  rw [he]
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ (E := {p : X × ℝ≥0 | (p.2 : ℝ≥0∞) < a ∧ (W p.1).val p.2 ∉ positiveQuadrant}) ?_
  exact (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd) measurable_const).inter
    ((measurable_cadlag_evaluation.comp ((hW.comp measurable_fst).prodMk measurable_snd)) measurableSet_positiveQuadrant).compl

end CriticalFK.P1591
