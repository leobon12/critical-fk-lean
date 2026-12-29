import CriticalFK.P209Half
import CriticalFK.P205Lift
import CriticalFK.P208WallIntensity

/-! P209: sums over the walls of the field. A wall gets a root which depends only on the wall; so an
integral of a function of the field and a wall over the counting measure of the coupling is a sum
over the walls determined by the field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The wall with the first rational point of its left side as root. -/
def canon (W : Wall) : Wall := ⟨W.loop, pt (fpt .left W), W.level⟩

theorem measurable_canon : Measurable canon := by
  exact measurable_comap_iff.2 (measurable_loop.prodMk
    ((OnePoint.continuous_coe.measurable.comp (measurable_fpt .left)).prodMk measurable_level))

theorem canon_same {W : Wall} (hW : W.Valid) : SameWall W (canon W) := by
  have hn : ¬ ∀ m, pt (rationalPoint m) ∉ W.side .left := by
    obtain ⟨n, hn⟩ := exists_rp (side_open hW .left) (sides hW .left).connA.nonempty
    exact fun h => h n hn
  exact ⟨rfl, ((wall_sides hW).compA (fpt_mem hn)).symm, rfl⟩

theorem canon_eq {W V : Wall} (h : SameWall W V) : canon W = canon V := by
  have hs := P208.sameWall_side h .left
  have hf : fpt .left W = fpt .left V := by
    unfold fpt
    congr 1
    refine Nat.find_congr' ?_ 
    intro n
    simp only [firstPt, hs]
  unfold canon
  rw [h.1, h.2.2, hf]

/-- The `n`th wall of the field. -/
def wl (p : Bool) (x : AuxiliaryField × ℕ) : Wall := selectedWall (walls p x.1) x.2

/-- The pairs with a wall. -/
def On (p : Bool) : Set (AuxiliaryField × ℕ) := {x | (walls p x.1 x.2).isSome}

/-- Fields and indices, the indices counted. -/
def ct : Measure (AuxiliaryField × ℕ) := Measure.sum fun n : ℕ => auxiliaryLaw.map fun J => (J, n)

instance : SFinite ct := by unfold ct; infer_instance

theorem emb (n : ℕ) : MeasurableEmbedding fun J : AuxiliaryField => (J, n) :=
  measurableEmbedding_prod_mk_right n

theorem ae_ct {R : AuxiliaryField × ℕ → Prop} : (∀ᵐ x ∂ct, R x) ↔ ∀ᵐ J ∂auxiliaryLaw, ∀ n, R (J, n) := by
  unfold ct
  rw [Measure.ae_sum_iff, ae_all_iff]
  exact forall_congr' fun n => (emb n).ae_map_iff

theorem on_occurs {p : Bool} {x : AuxiliaryField × ℕ} (h : x ∈ On p) : walls p x.1 x.2 = some (wl p x) := by
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
  simp [wl, selectedWall, hW]

theorem occurs_iff {p : Bool} {J : AuxiliaryField} {W : Wall} :
    Occurs (walls p J) W ↔ ∃ n, (J, n) ∈ On p ∧ wl p (J, n) = W := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp [On, hn], by simp [wl, selectedWall, hn]⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, on_occurs hn⟩

section
variable (hh : U6_1h) (p : Bool)
include hh

theorem measurable_wl : Measurable (wl p) :=
  measurable_from_prod_countable_left fun n => (P208.measurable_selectedWall n).comp (hh p).1.1

theorem measurableSet_on : MeasurableSet (On p) := by
  have h : ∀ n, MeasurableSet {J : AuxiliaryField | (walls p J n).isSome} := fun n =>
    (measurable_id.prodMk (hh p).1.1) (P208.measurable_wallSelected n)
  have e : On p = ⋃ n, Prod.snd ⁻¹' {n} ∩ Prod.fst ⁻¹' {J : AuxiliaryField | (walls p J n).isSome} := by
    ext x
    simp only [On, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨x.2, rfl, h⟩, fun ⟨n, h1, h2⟩ => by rw [h1]; exact h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (measurable_snd (measurableSet_singleton n)).inter (measurable_fst (h n))
end

/-- Sums over two lists of the same system agree. -/
theorem tsum_same {p : Bool} {S T : WallSystem} (hS : ValidSystem p S) (hT : ValidSystem p T)
    (h : SameSystem S T) (g : Wall → ℝ≥0∞) (hg : ∀ W V, SameWall W V → g W = g V) :
    ∑' n, (if (S n).isSome then g (selectedWall S n) else 0) =
      ∑' n, (if (T n).isSome then g (selectedWall T n) else 0) := by
  have sel : ∀ (S : WallSystem) n, (S n).isSome → S n = some (selectedWall S n) := fun S n hn => by
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hn
    simp [selectedWall, hW]
  have key : ∀ n, (T n).isSome → ∃ m, (S m).isSome ∧ SameWall (selectedWall S m) (selectedWall T n) := by
    intro n hn
    obtain ⟨W, ⟨m, hm⟩, hs⟩ := h.2 _ ⟨n, sel T n hn⟩
    exact ⟨m, by simp [hm], by simpa [selectedWall, hm] using hs⟩
  choose! i hi1 hi2 using key
  have hsupp : ∀ n, (if (T n).isSome then g (selectedWall T n) else 0) ≠ 0 → (T n).isSome := fun n hn => by
    by_contra h0
    exact hn (ite_eq_right h0)
  refine tsum_eq_tsum_of_ne_zero_bij (fun n => i n.1) ?_ ?_ ?_
  · intro a b hab
    have ha := hsupp a.1 a.2
    have hb := hsupp b.1 b.2
    refine Subtype.ext (hT.2.1 _ _ _ _ (sel T _ ha) (sel T _ hb) ?_)
    have h1 := (hi2 _ ha).1
    have h2 := (hi2 _ hb).1
    have hab' : i a.1 = i b.1 := hab
    rw [hab'] at h1
    exact h1.symm.trans h2
  · intro m hm
    have hm1 : (S m).isSome := by
      by_contra h0
      exact hm (ite_eq_right h0)
    obtain ⟨V, ⟨n, hn⟩, hs⟩ := h.1 _ ⟨m, sel S m hm1⟩
    have hn1 : (T n).isSome := by simp [hn]
    have hV : V = selectedWall T n := by simp [selectedWall, hn]
    have h3 := hi2 n hn1
    have h4 : i n = m := hS.2.1 _ _ _ _ (sel S _ (hi1 n hn1)) (sel S _ hm1) (h3.1.trans (hV ▸ hs.1).symm)
    refine ⟨⟨n, ?_⟩, h4⟩
    rw [Function.mem_support, ite_eq_left hn1, ← hV, ← hg _ _ hs]
    rwa [Function.mem_support, ite_eq_left hm1] at hm
  · rintro ⟨n, hn⟩
    have h1 := hsupp n hn
    show (if (S (i n)).isSome then _ else _) = if (T n).isSome then _ else _
    rw [ite_eq_left (hi1 n h1), ite_eq_left h1]
    exact hg _ _ (hi2 n h1)

/-- The field and the canonical wall. -/
def cod (x : AuxiliaryField × Wall) : AuxiliaryField × Wall := (x.1, canon x.2)

theorem measurable_cod : Measurable cod := measurable_fst.prodMk (measurable_canon.comp measurable_snd)

section
variable (hb : U6_1b) (hh : U6_1h) (p : Bool)
include hb hh

/-- **The two counting measures agree on physical walls.** -/
theorem count_same : ((wallCampbell (preliminaryLaw p)).map fun x => (x.1.1, x.2)).map cod =
    ((ct.restrict (On p)).map fun x => (x.1, wl p x)).map cod := by
  have m1 : Measurable fun x : PalmSample => (x.1.1, x.2) := measurable_fst.fst.prodMk measurable_snd
  have m2 : Measurable fun x : AuxiliaryField × ℕ => (x.1, wl p x) :=
    measurable_fst.prodMk (measurable_wl hh p)
  have hon := measurableSet_on hh p
  refine Measure.ext fun A hA => ?_
  have hA' := measurable_cod hA
  rw [Measure.map_apply measurable_cod hA, Measure.map_apply m1 hA', Measure.map_apply measurable_cod hA,
    Measure.map_apply m2 hA', Measure.restrict_apply (m2 hA')]
  -- the indicator of the event as a function of the wall
  let g : AuxiliaryField → Wall → ℝ≥0∞ := fun J W => if cod (J, W) ∈ A then 1 else 0
  have hgm : Measurable fun x : AuxiliaryField × Wall => g x.1 x.2 :=
    Measurable.ite hA' measurable_const measurable_const
  have e1 : wallCampbell (preliminaryLaw p) ((fun x : PalmSample => (x.1.1, x.2)) ⁻¹' (cod ⁻¹' A)) =
      ∫⁻ y, ∑' n, (if (y.2 n).isSome then g y.1 (selectedWall y.2 n) else 0) ∂preliminaryLaw p := by
    have hs : ∀ n : ℕ, Measurable fun y : WallSample => selectedWall y.2 n := fun n =>
      (P208.measurable_selectedWall n).comp measurable_snd
    have hm0 : ∀ n : ℕ, Measurable fun y : WallSample =>
        (if (y.2 n).isSome then g y.1 (selectedWall y.2 n) else 0) := fun n =>
      Measurable.ite (P208.measurable_wallSelected n) (hgm.comp (measurable_fst.prodMk (hs n))) measurable_const
    rw [lintegral_tsum fun n => (hm0 n).aemeasurable]
    unfold wallCampbell
    rw [Measure.sum_apply _ (m1 hA')]
    refine tsum_congr fun n => ?_
    have hm : Measurable fun y : WallSample => (y, selectedWall y.2 n) := measurable_id.prodMk (hs n)
    rw [Measure.map_apply hm (m1 hA'), Measure.restrict_apply (hm (m1 hA')), ← lintegral_indicator_one
      ((hm (m1 hA')).inter (P208.measurable_wallSelected n))]
    refine lintegral_congr fun y => ?_
    by_cases h1 : (y.2 n).isSome
    · by_cases h2 : cod (y.1, selectedWall y.2 n) ∈ A
      · refine (indicator_of_mem ?_ _).trans ?_
        · exact ⟨h2, h1⟩
        · rw [ite_eq_left h1]; exact (ite_eq_left h2).symm
      · refine (indicator_of_notMem (fun h => h2 h.1) _).trans ?_
        rw [ite_eq_left h1]; exact (ite_eq_right h2).symm
    · refine (indicator_of_notMem (fun h => h1 h.2) _).trans ?_
      rw [ite_eq_right h1]
  have e2 : ct ((fun x : AuxiliaryField × ℕ => (x.1, wl p x)) ⁻¹' (cod ⁻¹' A) ∩ On p) =
      ∫⁻ J, ∑' n, (if (walls p J n).isSome then g J (selectedWall (walls p J) n) else 0) ∂auxiliaryLaw := by
    have hm : ∀ n : ℕ, Measurable fun J : AuxiliaryField =>
        (if (walls p J n).isSome then g J (selectedWall (walls p J) n) else 0) := fun n =>
      Measurable.ite ((emb n).measurable hon) (hgm.comp (measurable_id.prodMk
        ((measurable_wl hh p).comp (emb n).measurable))) measurable_const
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    unfold ct
    rw [Measure.sum_apply _ ((m2 hA').inter hon)]
    refine tsum_congr fun n => ?_
    rw [Measure.map_apply (emb n).measurable ((m2 hA').inter hon), ← lintegral_indicator_one
      ((emb n).measurable ((m2 hA').inter hon))]
    refine lintegral_congr fun J => ?_
    by_cases h1 : (walls p J n).isSome
    · by_cases h2 : cod (J, wl p (J, n)) ∈ A
      · refine (indicator_of_mem ?_ _).trans ?_
        · exact ⟨h2, h1⟩
        · rw [ite_eq_left h1]; exact (ite_eq_left h2).symm
      · refine (indicator_of_notMem (fun h => h2 h.1) _).trans ?_
        rw [ite_eq_left h1]; exact (ite_eq_right h2).symm
    · refine (indicator_of_notMem (fun h => h1 h.2) _).trans ?_
      rw [ite_eq_right h1]
  rw [e1, e2, ← (hb p).1.2.1, lintegral_map _ measurable_fst]
  · refine lintegral_congr_ae ?_
    have hv := (ae_of_ae_map measurable_fst.aemeasurable (by rw [(hb p).1.2.1]; exact (hh p).1.2.2) :
      ∀ᵐ y ∂preliminaryLaw p, ValidSystem p (walls p y.1))
    filter_upwards [(hb p).1.2.2.1, (hh p).1.2.1, hv] with y h1 h2 h3
    exact tsum_same h1.1 h3 h2 (g y.1) fun W V h => by
      show (if (y.1, canon W) ∈ A then _ else _) = if (y.1, canon V) ∈ A then _ else _
      rw [canon_eq h]
  · exact Measurable.tsum fun n => Measurable.ite ((emb n).measurable hon)
      (hgm.comp (measurable_id.prodMk ((measurable_wl hh p).comp (emb n).measurable))) measurable_const

variable {Z : Type} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z] {f : AuxiliaryField → Wall → Z}
  (hf : ∀ J W V, SameWall W V → f J W = f J V)
  (hm : AEMeasurable (fun x : PalmSample => f x.1.1 x.2) (wallCampbell (preliminaryLaw p)))
include hf hm

/-- **Transfer**: measurability and the law of a function of the field and a physical wall. -/
theorem transfer : AEMeasurable (fun x : AuxiliaryField × ℕ => f x.1 (wl p x)) (ct.restrict (On p)) ∧
    (wallCampbell (preliminaryLaw p)).map (fun x : PalmSample => f x.1.1 x.2) =
      (ct.restrict (On p)).map (fun x : AuxiliaryField × ℕ => f x.1 (wl p x)) := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hb p).1.2.2.2.2.2.1
  have m1 : Measurable fun x : PalmSample => cod (x.1.1, x.2) :=
    measurable_cod.comp (measurable_fst.fst.prodMk measurable_snd)
  have m2 : Measurable fun x : AuxiliaryField × ℕ => cod (x.1, wl p x) :=
    measurable_cod.comp (measurable_fst.prodMk (measurable_wl hh p))
  let F : AuxiliaryField × Wall → Z := fun y => f y.1 y.2
  have hv1 : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), f x.1.1 x.2 = F (cod (x.1.1, x.2)) := by
    filter_upwards [P204.wallCampbell_valid_of hb p] with x hx
    exact hf _ _ _ (canon_same hx)
  have hv2 : ∀ᵐ x ∂ct.restrict (On p), f x.1 (wl p x) = F (cod (x.1, wl p x)) := by
    refine (ae_restrict_iff' (measurableSet_on hh p)).2 (ae_ct.2 ?_)
    filter_upwards [(hh p).1.2.2] with J hJ n hn
    exact hf _ _ _ (canon_same (hJ.1 _ ⟨n, on_occurs hn⟩).1)
  have h1 : AEMeasurable (fun x : PalmSample => F (cod (x.1.1, x.2))) (wallCampbell (preliminaryLaw p)) :=
    hm.congr hv1
  have h2 := P205.aem_descend m1 h1
  have e := count_same hb hh p
  rw [Measure.map_map measurable_cod (measurable_fst.fst.prodMk measurable_snd),
    Measure.map_map measurable_cod (measurable_fst.prodMk (measurable_wl hh p))] at e
  have e' : (wallCampbell (preliminaryLaw p)).map (fun x => cod (x.1.1, x.2)) =
    (ct.restrict (On p)).map fun x => cod (x.1, wl p x) := e
  have h3 := h2
  rw [e'] at h3
  have h4 : AEMeasurable (fun x : AuxiliaryField × ℕ => F (cod (x.1, wl p x))) (ct.restrict (On p)) :=
    h3.comp_measurable m2
  refine ⟨h4.congr (hv2.mono fun x hx => hx.symm), ?_⟩
  rw [Measure.map_congr hv1, Measure.map_congr hv2]
  have a1 := AEMeasurable.map_map_of_aemeasurable h2 m1.aemeasurable
  have a2 := AEMeasurable.map_map_of_aemeasurable h3 m2.aemeasurable
  rw [← e'] at a2
  exact a1.symm.trans a2
end

end CriticalFK.P209
