import CriticalFK.P1228Fibre

/-! P1228: the child tapes are fresh given the rich record and the fillings (as in `P956Fibre`, `P956Global`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P1228
open I01 S48 P657 P842 P656 P956 P909

section
variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Window) (u : Seeds)

/-- One target, with the raw tapes. -/
theorem tape_law (hl : SharedListLaw) (hD : 0 < D.1) (hJ : joinedDisk D.2 = some J)
    (hr : Measurable (rootRecord w)) (o : Option ℕ)
    {B : Set (Rich × (ℕ → S08.Filling))} (hB : MeasurableSet B) {C : Set Tapes}
    (hC : MeasurableSet C) :
    (listLaw.prod tapesLaw) {p | (Target J w u o p.1 ∧
        richT J w (ov J.interior.key u p.1) (trO J w u o) ∈ B) ∧
        tapesT J w (ov J.interior.key u p.1) (trO J w u o) p.2 ∈ C} =
      listLaw {τ | Target J w u o τ ∧ richT J w (ov J.interior.key u τ) (trO J w u o) ∈ B} *
        tapesLaw C := by
  have := fun i => planLaw_prob (plans_good J w (trO J w u o) i)
  let A : (ℕ → ℕ → ℕ) × Tapes → Tapes := fun q i => applyPlan (plans J w (trO J w u o) i) (q.1 i) (q.2 i)
  have hA : Measurable A := replace_measurable (plans J w (trO J w u o))
  have hB' : MeasurableSet {τ | Target J w u o τ ∧
      richT J w (ov J.interior.key u τ) (trO J w u o) ∈ B} :=
    (target_measurable J w u hD o).inter
      (((richT_measurable J w hJ hr _).comp (ov_right J u)) hB)
  have hS : MeasurableSet {p : (ℕ → ℝ) × Tapes | (Target J w u o p.1 ∧
        richT J w (ov J.interior.key u p.1) (trO J w u o) ∈ B) ∧
        tapesT J w (ov J.interior.key u p.1) (trO J w u o) p.2 ∈ C} :=
    (measurable_fst hB').inter (((tapesT_measurable J w (trO J w u o)).comp
      (((ov_right J u).comp measurable_fst).prodMk measurable_snd)) hC)
  rw [Measure.prod_apply_symm hS]
  have h1 : ∀ r : Tapes, listLaw ((fun τ => (τ, r)) ⁻¹' {p : (ℕ → ℝ) × Tapes | (Target J w u o p.1 ∧
        richT J w (ov J.interior.key u p.1) (trO J w u o) ∈ B) ∧
        tapesT J w (ov J.interior.key u p.1) (trO J w u o) p.2 ∈ C}) =
      listLaw {τ | Target J w u o τ ∧ richT J w (ov J.interior.key u τ) (trO J w u o) ∈ B} *
        (Measure.infinitePi fun i => planLaw (plans J w (trO J w u o) i))
          ((fun s => (s, r)) ⁻¹' (A ⁻¹' C)) := fun r =>
    list_law J w u hl hD hJ hr o hB (measurable_prodMk_right (hA hC))
  simp_rw [h1]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_right (hA hC)),
    ← Measure.prod_apply_symm (hA hC), ← Measure.map_apply hA hC,
    tapes_law (plans_good J w (trO J w u o))]

/-- All targets together. -/
theorem fibre_law (hl : SharedListLaw) (hD : 0 < D.1) (hJ : joinedDisk D.2 = some J)
    (hr : Measurable (rootRecord w))
    {B : Set (Rich × (ℕ → S08.Filling))} (hB : MeasurableSet B) {C : Set Tapes}
    (hC : MeasurableSet C) :
    (listLaw.prod tapesLaw) {p | richT J w (ov J.interior.key u p.1)
          (trace J w (ov J.interior.key u p.1)) ∈ B ∧
        tapesT J w (ov J.interior.key u p.1) (trace J w (ov J.interior.key u p.1)) p.2 ∈ C} =
      listLaw {τ | richT J w (ov J.interior.key u τ) (trace J w (ov J.interior.key u τ)) ∈ B} *
        tapesLaw C := by
  let X : Option ℕ → Set (ℕ → ℝ) := fun o => {τ | Target J w u o τ ∧
    richT J w (ov J.interior.key u τ) (trO J w u o) ∈ B}
  let Y : Option ℕ → Set ((ℕ → ℝ) × Tapes) := fun o => {p | (Target J w u o p.1 ∧
        richT J w (ov J.interior.key u p.1) (trO J w u o) ∈ B) ∧
        tapesT J w (ov J.interior.key u p.1) (trO J w u o) p.2 ∈ C}
  have hX : ∀ o, MeasurableSet (X o) := fun o => (target_measurable J w u hD o).inter
      (((richT_measurable J w hJ hr _).comp (ov_right J u)) hB)
  have hY : ∀ o, MeasurableSet (Y o) := fun o =>
    (measurable_fst (hX o)).inter (((tapesT_measurable J w (trO J w u o)).comp
      (((ov_right J u).comp measurable_fst).prodMk measurable_snd)) hC)
  have e1 : {τ | richT J w (ov J.interior.key u τ) (trace J w (ov J.interior.key u τ)) ∈ B} =
      ⋃ o, X o := by
    ext τ
    simp only [mem_iUnion, X, mem_ofPred_eq]
    constructor
    · intro h; exact ⟨_, rfl, by rwa [← trace_ov J w u τ rfl]⟩
    · rintro ⟨o, h, h'⟩; rwa [trace_ov J w u τ h]
  have e2 : {p : (ℕ → ℝ) × Tapes | richT J w (ov J.interior.key u p.1)
          (trace J w (ov J.interior.key u p.1)) ∈ B ∧
        tapesT J w (ov J.interior.key u p.1) (trace J w (ov J.interior.key u p.1)) p.2 ∈ C} =
      ⋃ o, Y o := by
    ext p
    simp only [mem_iUnion, Y, mem_ofPred_eq]
    constructor
    · intro h; refine ⟨_, ⟨rfl, ?_⟩, ?_⟩ <;> rw [← trace_ov J w u p.1 rfl]
      · exact h.1
      · exact h.2
    · rintro ⟨o, ⟨h, h'⟩, h''⟩; rw [trace_ov J w u p.1 h]; exact ⟨h', h''⟩
  rw [e1, e2, measure_iUnion _ hX, measure_iUnion _ hY, ← ENNReal.tsum_mul_right]
  · exact tsum_congr fun o => tape_law J w u hl hD hJ hr o hB hC
  · intro o o' hoo
    exact Set.disjoint_left.2 fun p h h' => hoo (h.1.1.symm.trans h'.1.1)
  · intro o o' hoo
    exact Set.disjoint_left.2 fun p h h' => hoo (h.1.symm.trans h'.1)

end

variable (w : Window)

/-- The rich record and the fillings, read from the exposed data. -/
def richE (h : History) (z : ℝ × (ℕ → ℝ)) : Rich × (ℕ → S08.Filling) :=
  if hJ : ∃ J, joinedDisk h.1.2 = some J then
    richT hJ.choose w (seedsOf hJ.choose.interior.key z) (evs hJ.choose_spec h.2)
    else (((⟨0,0⟩,[]),0,fun _ => (0,0)),fun _ => ⟨0,S03.pointDisk⟩)

theorem richE_eq (x : FanInput) : richE w (history w x) (rootNumbers x) = richFill w x := by
  obtain ⟨D, u⟩ := x
  by_cases hJ : ∃ J, joinedDisk D.2 = some J
  · have h1 : richE w (history w (D,u)) (rootNumbers (D,u)) =
        richT hJ.choose w (seedsOf hJ.choose.interior.key (rootNumbers (D,u)))
          (evs hJ.choose_spec (history w (D,u)).2) := dite_eq_left hJ
    rw [h1, evs_history, rich_eq _ w hJ.choose_spec, rootNumbers_eq hJ.choose_spec]
    exact richT_congr _ w (seedsOf_source _ _) (seedsOf_target _ _) _
  · have h1 : richE w (history w (D,u)) (rootNumbers (D,u)) =
      (((⟨0,0⟩,[]),0,fun _ => (0,0)),fun _ => ⟨0,S03.pointDisk⟩) := dite_eq_right hJ
    have h2 : joinedDisk D.2 = none := Option.eq_none_iff_forall_ne_some.2 fun J h => hJ ⟨J, h⟩
    rw [h1]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · simp only [richFill, rich, rootRecord, h2]
    · simp only [richFill, rich, rootNumbers, h2]
    · funext j
      simp only [richFill, rich, board, h2]
    · funext i
      simp only [richFill, fillings, h2]

theorem rich_fix (hr : Measurable (rootRecord w)) {D : S08.Filling} (J : JoinedDisk D.1 D.2)
    (hJ : joinedDisk D.2 = some J) (tr : List (Ev J)) :
    Measurable fun z : ℝ × (ℕ → ℝ) => richT J w (seedsOf J.interior.key z) tr :=
  Measurable.comp (g := fun u : Seeds => richT J w u tr) (richT_measurable J w hJ hr tr)
    (seedsOf_measurable J.interior.key)

theorem richE_measurable (hr : Measurable (rootRecord w)) :
    Measurable fun q : History × (ℝ × (ℕ → ℝ)) => richE w q.1 q.2 := by
  refine measurable_from_prod_countable_right fun h => ?_
  by_cases hJ : ∃ J, joinedDisk h.1.2 = some J
  · have e : (fun z : ℝ × (ℕ → ℝ) => richE w h z) = fun z =>
        richT hJ.choose w (seedsOf hJ.choose.interior.key z) (evs hJ.choose_spec h.2) :=
      funext fun z => dite_eq_left hJ
    exact e ▸ rich_fix w hr hJ.choose hJ.choose_spec (evs hJ.choose_spec h.2)
  · have e : (fun z : ℝ × (ℕ → ℝ) => richE w h z) = fun _ =>
        (((⟨0,0⟩,[]),0,fun _ => (0,0)),fun _ => ⟨0,S03.pointDisk⟩) :=
      funext fun z => dite_eq_right hJ
    exact e ▸ measurable_const

theorem richFill_measurable (he : Measurable (exposure w)) (hr : Measurable (rootRecord w)) :
    Measurable (richFill w) := by
  have h : richFill w = fun x => richE w (exposure w x).1 (exposure w x).2 := by
    funext x; exact (richE_eq w x).symm
  rw [h]
  exact (richE_measurable w hr).comp he

/-- One root disk of positive perimeter. -/
theorem disk_law (hl : SharedListLaw) (he : Measurable (exposure w))
    (hr : Measurable (rootRecord w)) (D : S08.Filling) (hD : 0 < D.1)
    {B : Set (Rich × (ℕ → S08.Filling))} (hB : MeasurableSet B) {C : Set Tapes}
    (hC : MeasurableSet C) :
    (seedsLaw.prod tapesLaw) {p | richFill w (D,p.1) ∈ B ∧ childTapes w (D,p.1) p.2 ∈ C} =
      seedsLaw {u | richFill w (D,u) ∈ B} * tapesLaw C := by
  obtain ⟨J, hJ, -⟩ := joinedDisk_spec D.2 (P481.CapSphere_of D hD).1
  have hR : Measurable fun u : Seeds => richFill w (D,u) :=
    (richFill_measurable w he hr).comp measurable_prodMk_left
  have hS : MeasurableSet {p : Seeds × Tapes | richFill w (D,p.1) ∈ B ∧
      childTapes w (D,p.1) p.2 ∈ C} :=
    ((hR.comp measurable_fst) hB).inter (((childTapes_measurable w he).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hC)
  have ho := ov_measurable J.interior.key
  have hRB : MeasurableSet {u : Seeds | richFill w (D,u) ∈ B} := hR hB
  have hlaw : (seedsLaw.prod listLaw).map (fun p => ov J.interior.key p.1 p.2) = seedsLaw :=
    ov_law J.interior.key
  have h1 : ∀ u : Seeds, richFill w (D,u) = richT J w u (trace J w u) := fun u => rich_eq J w hJ u
  have h2 : ∀ (u : Seeds) r, childTapes w (D,u) r = tapesT J w u (trace J w u) r :=
    fun u r => childTapes_eq J w hJ u r
  have hg := measurable_measure_prodMk_left (ν := tapesLaw) hS
  rw [Measure.prod_apply hS]
  conv_lhs => rw [← hlaw]
  rw [lintegral_map hg ho, lintegral_prod (fun p : Seeds × (ℕ → ℝ) =>
    tapesLaw (Prod.mk (ov J.interior.key p.1 p.2) ⁻¹' {p : Seeds × Tapes |
      richFill w (D,p.1) ∈ B ∧ childTapes w (D,p.1) p.2 ∈ C})) (hg.comp ho).aemeasurable]
  conv_rhs => rw [← hlaw, Measure.map_apply ho hRB, Measure.prod_apply (ho hRB),
    ← lintegral_mul_const _ (measurable_measure_prodMk_left (ho hRB))]
  refine lintegral_congr fun u => ?_
  have hf := fibre_law J w u hl hD hJ hr hB hC
  have hS' : MeasurableSet {p : (ℕ → ℝ) × Tapes | richT J w (ov J.interior.key u p.1)
          (trace J w (ov J.interior.key u p.1)) ∈ B ∧
        tapesT J w (ov J.interior.key u p.1) (trace J w (ov J.interior.key u p.1)) p.2 ∈ C} := by
    have := ((ov_right J u).comp measurable_fst).prodMk (measurable_snd (α := ℕ → ℝ) (β := Tapes)) hS
    simpa only [preimage, mem_ofPred_eq, h1, h2, Function.comp_def] using this
  rw [Measure.prod_apply hS'] at hf
  refine Eq.trans ?_ (hf.trans ?_)
  · refine lintegral_congr fun τ => congrArg _ ?_
    ext r
    simp only [mem_preimage, mem_ofPred_eq, h1, h2]
  · congr 2
    ext τ
    simp only [mem_preimage, mem_ofPred_eq, h1]

/-- The child tapes are fresh, given the record and the fillings of the children. -/
theorem joint_law (hl : SharedListLaw) {k : ℕ} (hk : 0 < k) (hR : RawFactorization k w)
    (hr : Measurable (rootRecord w)) :
    ((fanLaw k).prod tapesLaw).map (fun v => (richFill w v.1, childTapes w v.1 (rawTapes w v))) =
      ((fanLaw k).map (richFill w)).prod tapesLaw := by
  obtain ⟨he, hm, hlaw⟩ := hR
  have hrf := richFill_measurable w he hr
  have hct := childTapes_measurable w he
  have hG : Measurable fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (richE w q.1.1 q.1.2, tapesE w q.1.1 q.1.2 q.2) :=
    ((richE_measurable w hr).comp measurable_fst).prodMk (tapesE_measurable w)
  have hj : Measurable (fun v : FanInput × Tapes => (exposure w v.1,rawTapes w v)) :=
    (he.comp measurable_fst).prodMk hm
  have hi : Measurable (fun v : FanInput × Tapes => (exposure w v.1,v.2)) :=
    (he.comp measurable_fst).prodMk measurable_snd
  have h0 : ((fanLaw k).prod tapesLaw).map (fun v => (exposure w v.1,rawTapes w v)) =
      ((fanLaw k).prod tapesLaw).map (fun v => (exposure w v.1,v.2)) := by
    rw [hlaw]
    have := Measure.map_prod_map (fanLaw k) tapesLaw he measurable_id
    rw [Measure.map_id] at this
    exact this
  have h1 := congrArg (Measure.map fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (richE w q.1.1 q.1.2, tapesE w q.1.1 q.1.2 q.2)) h0
  rw [Measure.map_map hG hj, Measure.map_map hG hi] at h1
  have e1 : ((fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (richE w q.1.1 q.1.2, tapesE w q.1.1 q.1.2 q.2)) ∘ fun v : FanInput × Tapes => (exposure w v.1,rawTapes w v)) =
      fun v => (richFill w v.1, childTapes w v.1 (rawTapes w v)) := by
    funext v; exact Prod.ext (richE_eq w v.1) (tapesE_eq w v.1 _)
  have e2 : ((fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (richE w q.1.1 q.1.2, tapesE w q.1.1 q.1.2 q.2)) ∘ fun v : FanInput × Tapes => (exposure w v.1,v.2)) =
      fun v => (richFill w v.1, childTapes w v.1 v.2) := by
    funext v; exact Prod.ext (richE_eq w v.1) (tapesE_eq w v.1 _)
  rw [e1, e2] at h1
  rw [h1]
  have hv : Measurable fun v : FanInput × Tapes => (richFill w v.1, childTapes w v.1 v.2) :=
    (hrf.comp measurable_fst).prodMk hct
  have : IsProbabilityMeasure ((fanLaw k).map (richFill w)) :=
    (Measure.isProbabilityMeasure_map_iff hrf.aemeasurable).2 inferInstance
  refine (Measure.prod_eq fun B C hB hC => ?_).symm
  rw [Measure.map_apply hv (hB.prod hC), Measure.map_apply hrf hB]
  have hS : MeasurableSet {q : S08.Filling × (Seeds × Tapes) | richFill w (q.1,q.2.1) ∈ B ∧
      childTapes w (q.1,q.2.1) q.2.2 ∈ C} := by
    have := (((measurable_fst (α := S08.Filling) (β := Seeds × Tapes)).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
        (hv (hB.prod hC))
    exact this
  have hper : ∀ᵐ D ∂P480.crit k, D.1 = k := by
    rw [P480.crit, ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete]
    exact .of_forall fun _ => rfl
  have hassoc := Measure.prodAssoc_prod (μ := P480.crit k) (ν := seedsLaw) (τ := tapesLaw)
  have h3 : ((fanLaw k).prod tapesLaw)
      ((fun v : FanInput × Tapes => (richFill w v.1, childTapes w v.1 v.2)) ⁻¹' B ×ˢ C) =
      ((P480.crit k).prod (seedsLaw.prod tapesLaw)) {q : S08.Filling × (Seeds × Tapes) |
        richFill w (q.1,q.2.1) ∈ B ∧ childTapes w (q.1,q.2.1) q.2.2 ∈ C} := by
    rw [← hassoc, MeasurableEquiv.map_apply]
    rfl
  have h4 : (fanLaw k) (richFill w ⁻¹' B) =
      ∫⁻ D, seedsLaw {u | richFill w (D,u) ∈ B} ∂P480.crit k := by
    change ((P480.crit k).prod seedsLaw) _ = _
    rw [Measure.prod_apply (hrf hB)]
    rfl
  have h5 : Measurable fun D : S08.Filling => seedsLaw {u | richFill w (D,u) ∈ B} :=
    measurable_measure_prodMk_left (hrf hB)
  rw [h3, h4, Measure.prod_apply hS, ← lintegral_mul_const _ h5]
  refine lintegral_congr_ae (hper.mono fun D hD => ?_)
  exact disk_law w hl he hr D (by omega) hB hC

end CriticalFK.P1228

#print axioms CriticalFK.P1228.joint_law
