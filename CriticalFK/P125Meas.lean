import CriticalFK.S06DefsChains
import LQGMetric.Meas.UM
import LQGMetric.Prob.PolishContinuousMap

/-! P125. Measurability of the costs: lengths are lower semicontinuous in the pair (distance, path),
and an infimum over a Borel set of paths is universally measurable (Lusin). -/

noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P125

/-- Continuous extended distances on an open set. -/
abbrev Dst (U : Window) := C(↥U × ↥U, ℝ≥0∞)
/-- Paths in an open set. -/
abbrev PathIn (U : Window) := S06.InteriorPath (points U)

/-- The distance on all pairs; zero outside. -/
def un {U : Window} (d : Dst U) (x y : ℂ) : ℝ≥0∞ :=
  if h : x ∈ U ∧ y ∈ U then d (⟨x, h.1⟩, ⟨y, h.2⟩) else 0

variable {U : Window}

lemma isOpen_paths (V : Set ℂ) (hV : IsOpen V) : IsOpen {p : C(ℝ, ℂ) | ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ V} :=
  ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hV

instance : PolishSpace (Dst U) := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  exact polishSpace_continuousMap _ _

instance : StandardBorelSpace (PathIn U) :=
  (isOpen_paths _ U.isOpen).measurableSet.standardBorel

lemma length_congr {D D' : ℂ → ℂ → ℝ≥0∞} {V : Set ℂ} (h : ∀ x ∈ V, ∀ y ∈ V, D x y = D' x y)
    {p : ℝ → ℂ} {a b : ℝ} (hp : ∀ t ∈ Icc a b, p t ∈ V) : S06.length D p a b = S06.length D' p a b := by
  unfold S06.length
  refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun ht => iSup_congr fun h0 =>
    iSup_congr fun hn => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact h _ (hp _ ⟨h0 ▸ ht (Nat.zero_le _), hn ▸ ht hi.le⟩) _ (hp _ ⟨h0 ▸ ht (Nat.zero_le _), hn ▸ ht hi⟩)

lemma wlength_congr {D D' : ℂ → ℂ → ℝ≥0∞} {V : Set ℂ} (h : ∀ x ∈ V, ∀ y ∈ V, D x y = D' x y)
    (w : ℂ → ℝ≥0∞) {p : ℝ → ℂ} (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ V) :
    S06.weightedLength D w p = S06.weightedLength D' w p := by
  unfold S06.weightedLength
  refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun ht => iSup_congr fun h0 =>
    iSup_congr fun hn => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [length_congr h fun s hs => hp s ⟨(h0 ▸ ht (Nat.zero_le i) : (0 : ℝ) ≤ t i).trans hs.1,
    hs.2.trans (hn ▸ ht hi : t (i + 1) ≤ 1)⟩]

lemma lsc_length {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    LowerSemicontinuous fun q : Dst U × PathIn U => S06.length (un q.1) q.2.1 a b := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  unfold S06.length
  refine lowerSemicontinuous_iSup fun n => lowerSemicontinuous_iSup fun t => lowerSemicontinuous_iSup fun ht =>
    lowerSemicontinuous_iSup fun h0 => lowerSemicontinuous_iSup fun hn => ?_
  refine lowerSemicontinuous_sum fun i hi => Continuous.lowerSemicontinuous ?_
  rw [Finset.mem_range] at hi
  have m1 : t i ∈ Icc (0 : ℝ) 1 := ⟨ha.trans (h0 ▸ ht (Nat.zero_le _)), (hn ▸ ht hi.le : t i ≤ b).trans hb⟩
  have m2 : t (i + 1) ∈ Icc (0 : ℝ) 1 := ⟨ha.trans (h0 ▸ ht (Nat.zero_le _)), (hn ▸ ht hi : t (i + 1) ≤ b).trans hb⟩
  have e : (fun q : Dst U × PathIn U => un q.1 (q.2.1 (t i)) (q.2.1 (t (i + 1)))) =
      fun q => q.1 (⟨q.2.1 (t i), q.2.2 _ m1⟩, ⟨q.2.1 (t (i + 1)), q.2.2 _ m2⟩) := by
    funext q
    exact dite_eq_left ⟨q.2.2 _ m1, q.2.2 _ m2⟩
  rw [e]
  refine Continuous.eval continuous_fst (Continuous.prodMk ?_ ?_)
  · exact Continuous.subtype_mk ((continuous_eval_const _).comp
      (continuous_subtype_val.comp continuous_snd)) _
  · exact Continuous.subtype_mk ((continuous_eval_const _).comp
      (continuous_subtype_val.comp continuous_snd)) _

lemma lsc_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ≥0∞} (hf : LowerSemicontinuous f)
    (hg : LowerSemicontinuous g) : LowerSemicontinuous fun x => f x * g x := by
  intro x y hy
  have h : ∃ a < f x, ∃ b < g x, y < a * b := by
    by_contra h
    push Not at h
    exact absurd (ENNReal.mul_le_of_forall_lt h) (not_le.2 hy)
  obtain ⟨a, ha, b, hb, hab⟩ := h
  filter_upwards [hf x a ha, hg x b hb] with z h1 h2
  exact hab.trans_le (mul_le_mul' h1.le h2.le)

lemma lsc_inf {w : ℂ → ℝ≥0∞} (hw : ContinuousOn w U) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    LowerSemicontinuous fun p : PathIn U => ⨅ u ∈ Icc a b, w (p.1 u) := by
  intro p y hy
  obtain ⟨c, hyc, hc⟩ := exists_between hy
  have hW : IsOpen ((U : Set ℂ) ∩ w ⁻¹' Ioi c) := hw.isOpen_inter_preimage U.isOpen isOpen_Ioi
  have ho := (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc (a := a) (b := b)) hW).preimage
    (continuous_subtype_val : Continuous fun p : PathIn U => p.1)
  have hp : p ∈ (fun p : PathIn U => p.1) ⁻¹' {f : C(ℝ, ℂ) | MapsTo f (Icc a b) ((U : Set ℂ) ∩ w ⁻¹' Ioi c)} :=
    fun u hu => ⟨p.2 u ⟨ha.trans hu.1, hu.2.trans hb⟩, hc.trans_le (iInf₂_le u hu)⟩
  filter_upwards [ho.mem_nhds hp] with q hq
  exact hyc.trans_le (le_iInf₂ fun u hu => (hq hu).2.le)

lemma lsc_wlength {w : ℂ → ℝ≥0∞} (hw : ContinuousOn w U) :
    LowerSemicontinuous fun q : Dst U × PathIn U => S06.weightedLength (un q.1) w q.2.1 := by
  unfold S06.weightedLength
  refine lowerSemicontinuous_iSup fun n => lowerSemicontinuous_iSup fun t => lowerSemicontinuous_iSup fun ht =>
    lowerSemicontinuous_iSup fun h0 => lowerSemicontinuous_iSup fun hn => ?_
  refine lowerSemicontinuous_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have ha : 0 ≤ t i := h0 ▸ ht (Nat.zero_le _)
  have hb : t (i + 1) ≤ 1 := hn ▸ ht hi
  exact lsc_mul ((lsc_inf hw ha hb).comp continuous_snd) (lsc_length ha hb)

section Random
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

lemma aem_inf_aux {g : Ω → Dst U} (hg : AEMeasurable g P) {F : Dst U × PathIn U → ℝ≥0∞} (hF : Measurable F)
    {S : Set (PathIn U)} (hS : MeasurableSet S) (c : ℝ≥0∞) :
    NullMeasurableSet ((fun ω => ⨅ p ∈ S, F (g ω, p)) ⁻¹' Iio c) P := by
  have hu : UMeasurableSet {d : Dst U | ∃ p, (d, p) ∈ F ⁻¹' Iio c ∩ Prod.snd ⁻¹' S} :=
    UMeasurableSet.setOf_exists ((hF measurableSet_Iio).inter (measurable_snd hS))
  have h := hu.nullMeasurableSet_preimage hg
  convert h using 1
  ext ω
  simp only [mem_preimage, mem_Iio, iInf_lt_iff, mem_ofPred_eq, mem_inter_iff]
  exact exists_congr fun p => ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩

/-- An infimum over a Borel set of paths. -/
theorem aem_inf {g : Ω → Dst U} (hg : AEMeasurable g P) {F : Dst U × PathIn U → ℝ≥0∞} (hF : Measurable F)
    {S : Set (PathIn U)} (hS : MeasurableSet S) : AEMeasurable (fun ω => ⨅ p ∈ S, F (g ω, p)) P := by
  have hh : Measurable (fun ω : NullMeasurableSpace Ω P => ⨅ p ∈ S, F (g ω, p)) := by
    refine measurable_of_Iio fun c => ?_
    exact aem_inf_aux hg hF hS c
  exact NullMeasurable.aemeasurable hh

omit [IsFiniteMeasure P] in
/-- The random distance as a random element of the Polish space. -/
theorem exists_dst {D : Ω → ℂ → ℂ → ℝ≥0∞} (hm : ∀ x ∈ U, ∀ y ∈ U, AEMeasurable (fun ω => D ω x y) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun q : ℂ × ℂ => D ω q.1 q.2) ((U : Set ℂ) ×ˢ (U : Set ℂ))) :
    ∃ g : Ω → Dst U, AEMeasurable g P ∧ ∀ᵐ ω ∂P, ∀ x ∈ U, ∀ y ∈ U, D ω x y = un (g ω) x y := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let g : Ω → Dst U := fun ω => if h : Continuous fun q : ↥U × ↥U => D ω q.1 q.2 then ⟨_, h⟩ else 0
  have hg : ∀ᵐ ω ∂P, ∀ q : ↥U × ↥U, g ω q = D ω q.1 q.2 := by
    filter_upwards [hc] with ω h q
    have h' : Continuous fun q : ↥U × ↥U => D ω q.1 q.2 :=
      h.comp_continuous (f := fun q : ↥U × ↥U => ((q.1 : ℂ), (q.2 : ℂ))) (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
    simp only [g, dite_eq_left h']
    rfl
  refine ⟨g, NullMeasurable.aemeasurable ?_, ?_⟩
  · refine (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω P) (g := g)).2 fun q => ?_
    exact (((hm _ q.1.2 _ q.2.2).congr (hg.mono fun ω h => (h q).symm)).nullMeasurable)
  · filter_upwards [hg] with ω h x hx y hy
    rw [un, dite_eq_left ⟨hx, hy⟩, h]

theorem aem_setCost {D : Ω → ℂ → ℂ → ℝ≥0∞} (hm : ∀ x ∈ U, ∀ y ∈ U, AEMeasurable (fun ω => D ω x y) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun q : ℂ × ℂ => D ω q.1 q.2) ((U : Set ℂ) ×ˢ (U : Set ℂ)))
    {V A B : Set ℂ} (hV : IsOpen V) (hVU : V ⊆ U) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    AEMeasurable (fun ω => S06.setCost (D ω) V A B) P := by
  obtain ⟨g, hg, hD⟩ := exists_dst hm hc
  have ev : ∀ t : ℝ, Measurable fun p : PathIn U => p.1 t := fun t =>
    ((continuous_eval_const t).comp continuous_subtype_val).measurable
  let S : Set (PathIn U) := {p | (∀ t ∈ Icc (0 : ℝ) 1, p.1 t ∈ V) ∧ p.1 0 ∈ A ∧ p.1 1 ∈ B}
  have hS : MeasurableSet S := by
    refine MeasurableSet.inter ?_ ((ev 0 hA).inter (ev 1 hB))
    exact ((isOpen_paths V hV).preimage continuous_subtype_val).measurableSet
  refine (aem_inf hg (lsc_length le_rfl le_rfl).measurable hS).congr ?_
  filter_upwards [hD] with ω h
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => ?_
    let q : PathIn U := ⟨p.1, fun t ht => hVU (p.2 t ht)⟩
    refine (iInf₂_le q ⟨p.2, h0, h1⟩).trans (le_of_eq ?_)
    exact (length_congr h q.2).symm
  · refine le_iInf₂ fun p hp => ?_
    refine (iInf_le_of_le ⟨p.1, hp.1⟩ (iInf₂_le hp.2.1 hp.2.2)).trans (le_of_eq ?_)
    exact length_congr h p.2

lemma isClosed_sep (z : ℂ) (r : ℝ) : IsClosed {p : C(ℝ, ℂ) | S06.Separates p z r} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  simp only [mem_compl_iff, mem_ofPred_eq, S06.Separates] at hp
  push Not at hp
  obtain ⟨q, h0, h1, h⟩ := hp
  have hK : IsClosed (q '' Icc (0 : ℝ) 1) := (isCompact_Icc.image q.continuous).isClosed
  have hm : MapsTo p (Icc (0 : ℝ) 1) (q '' Icc (0 : ℝ) 1)ᶜ := by
    rintro s hs ⟨t, ht, he⟩
    exact h t ht ⟨s, hs, he.symm⟩
  filter_upwards [(ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hK.isOpen_compl).mem_nhds hm] with p' hp' hs
  obtain ⟨t, ht, s, hs', he⟩ := hs q h0 h1
  exact hp' hs' ⟨t, ht, he.symm⟩

theorem aem_winding {D : Ω → ℂ → ℂ → ℝ≥0∞} (hm : ∀ x ∈ U, ∀ y ∈ U, AEMeasurable (fun ω => D ω x y) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun q : ℂ × ℂ => D ω q.1 q.2) ((U : Set ℂ) ×ˢ (U : Set ℂ)))
    {z : ℂ} {r : ℝ} (hVU : {w | r < dist w z ∧ dist w z < 2 * r} ⊆ (U : Set ℂ)) :
    AEMeasurable (fun ω => S06.windingCost (D ω) z r) P := by
  obtain ⟨g, hg, hD⟩ := exists_dst hm hc
  have ev : ∀ t : ℝ, Measurable fun p : PathIn U => p.1 t := fun t =>
    ((continuous_eval_const t).comp continuous_subtype_val).measurable
  set V : Set ℂ := {w | r < dist w z ∧ dist w z < 2 * r}
  have hV : IsOpen V := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  let S : Set (PathIn U) := {p | (∀ t ∈ Icc (0 : ℝ) 1, p.1 t ∈ V) ∧ p.1 0 = p.1 1 ∧ S06.Separates p.1 z (3 * r)}
  have hS : MeasurableSet S := by
    refine MeasurableSet.inter ?_ ((measurableSet_eq_fun (ev 0) (ev 1)).inter ?_)
    · exact ((isOpen_paths V hV).preimage continuous_subtype_val).measurableSet
    · exact ((isClosed_sep z (3 * r)).preimage continuous_subtype_val).measurableSet
  refine (aem_inf hg (lsc_length le_rfl le_rfl).measurable hS).congr ?_
  filter_upwards [hD] with ω h
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => ?_
    let q : PathIn U := ⟨p.1, fun t ht => hVU (p.2 t ht)⟩
    refine (iInf₂_le q ⟨p.2, h0, h1⟩).trans (le_of_eq ?_)
    exact (length_congr h q.2).symm
  · refine le_iInf₂ fun p hp => ?_
    refine (iInf_le_of_le ⟨p.1, hp.1⟩ (iInf₂_le hp.2.1 hp.2.2)).trans (le_of_eq ?_)
    exact length_congr h p.2

theorem aem_wdist {D : Ω → ℂ → ℂ → ℝ≥0∞} (hm : ∀ x ∈ U, ∀ y ∈ U, AEMeasurable (fun ω => D ω x y) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun q : ℂ × ℂ => D ω q.1 q.2) ((U : Set ℂ) ×ˢ (U : Set ℂ)))
    {w : ℂ → ℝ≥0∞} (hw : ContinuousOn w U) (x y : ℂ) :
    AEMeasurable (fun ω => S06.weightedDistance (points U) (D ω) w x y) P := by
  obtain ⟨g, hg, hD⟩ := exists_dst hm hc
  have ev : ∀ t : ℝ, Measurable fun p : PathIn U => p.1 t := fun t =>
    ((continuous_eval_const t).comp continuous_subtype_val).measurable
  let S : Set (PathIn U) := {p | p.1 0 = x ∧ p.1 1 = y}
  have hS : MeasurableSet S := (ev 0 (measurableSet_singleton x)).inter (ev 1 (measurableSet_singleton y))
  refine (aem_inf hg (lsc_wlength hw).measurable hS).congr ?_
  filter_upwards [hD] with ω h
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => ?_
    exact (iInf₂_le p ⟨h0, h1⟩).trans (le_of_eq (wlength_congr h w p.2).symm)
  · refine le_iInf₂ fun p hp => ?_
    exact (iInf_le_of_le p (iInf₂_le hp.1 hp.2)).trans (le_of_eq (wlength_congr h w p.2))

end Random
end CriticalFK.P125
