import CriticalFK.P956Fibre
import CriticalFK.P912Seeds

/-! P956: the root record, the fillings and the child tapes, integrated over the root disk. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P956
open I01 S48 P657 P842 P656

variable (w : Window)

def recFill (x : FanInput) : Record × (ℕ → S08.Filling) := (rootRecord w x, fillings w x)

theorem recFill_measurable (hr : Measurable (rootRecord w)) (hf : Measurable (fillings w)) :
    Measurable (recFill w) := hr.prodMk hf

instance eventsCountable (D : S08.Filling) : Countable (Events D) := by
  unfold Events
  split <;> infer_instance

instance historyCountable : Countable History := by unfold History; infer_instance
instance historyDiscrete : DiscreteMeasurableSpace History := ⟨fun _ => trivial⟩

/-- The child tapes, read from the exposed data and the raw tapes. -/
def tapesE (h : History) (z : ℝ × (ℕ → ℝ)) (r : Tapes) : Tapes :=
  if hJ : ∃ J, joinedDisk h.1.2 = some J then
    tapesT hJ.choose w (seedsOf hJ.choose.interior.key z) (evs hJ.choose_spec h.2) r else r

def recE (h : History) (z : ℝ × (ℕ → ℝ)) : Record × (ℕ → S08.Filling) :=
  if hJ : ∃ J, joinedDisk h.1.2 = some J then
    recT hJ.choose w (seedsOf hJ.choose.interior.key z) (evs hJ.choose_spec h.2)
    else ((⟨0,0⟩,[],0,fun _ => 0),fun _ => ⟨0,S03.pointDisk⟩)

theorem rootNumbers_eq {D : S08.Filling} {J : JoinedDisk D.1 D.2} (hJ : joinedDisk D.2 = some J)
    (u : Seeds) : rootNumbers (D,u) = (sourceSeed u J.interior.key, targetSeed u J.interior.key) := by
  simp only [rootNumbers, hJ]

theorem tapesE_eq (x : FanInput) (r : Tapes) :
    tapesE w (history w x) (rootNumbers x) r = childTapes w x r := by
  obtain ⟨D, u⟩ := x
  by_cases hJ : ∃ J, joinedDisk D.2 = some J
  · have h1 : tapesE w (history w (D,u)) (rootNumbers (D,u)) r =
        tapesT hJ.choose w (seedsOf hJ.choose.interior.key (rootNumbers (D,u)))
          (evs hJ.choose_spec (history w (D,u)).2) r := dite_eq_left hJ
    rw [h1, evs_history, childTapes_eq _ w hJ.choose_spec, rootNumbers_eq hJ.choose_spec]
    exact congrFun (tapesT_congr _ w (seedsOf_source _ _) (seedsOf_target _ _) _) r
  · have h1 : tapesE w (history w (D,u)) (rootNumbers (D,u)) r = r := dite_eq_right hJ
    have h2 : joinedDisk D.2 = none := Option.eq_none_iff_forall_ne_some.2 fun J h => hJ ⟨J, h⟩
    rw [h1]
    funext i q
    simp only [childTapes, h2]

theorem recE_eq (x : FanInput) : recE w (history w x) (rootNumbers x) = recFill w x := by
  obtain ⟨D, u⟩ := x
  by_cases hJ : ∃ J, joinedDisk D.2 = some J
  · have h1 : recE w (history w (D,u)) (rootNumbers (D,u)) =
        recT hJ.choose w (seedsOf hJ.choose.interior.key (rootNumbers (D,u)))
          (evs hJ.choose_spec (history w (D,u)).2) := dite_eq_left hJ
    rw [h1, evs_history, recFill, rec_eq _ w hJ.choose_spec, rootNumbers_eq hJ.choose_spec]
    exact recT_congr _ w (seedsOf_source _ _) (seedsOf_target _ _) _
  · have h1 : recE w (history w (D,u)) (rootNumbers (D,u)) =
      ((⟨0,0⟩,[],0,fun _ => 0),fun _ => ⟨0,S03.pointDisk⟩) := dite_eq_right hJ
    have h2 : joinedDisk D.2 = none := Option.eq_none_iff_forall_ne_some.2 fun J h => hJ ⟨J, h⟩
    rw [h1]
    refine Prod.ext ?_ ?_
    · simp only [recFill, rootRecord, h2]
    · funext i
      simp only [recFill, fillings, h2]

theorem tapes_fix {D : S08.Filling} (J : JoinedDisk D.1 D.2) (tr : List (Ev J)) :
    Measurable fun q : (ℝ × (ℕ → ℝ)) × Tapes => tapesT J w (seedsOf J.interior.key q.1) tr q.2 := by
  have h := tapesT_measurable J w tr
  have h1 := seedsOf_measurable J.interior.key
  have key : ∀ (g : Seeds → Tapes → Tapes) (f : ℝ × (ℕ → ℝ) → Seeds),
      Measurable (fun q : Seeds × Tapes => g q.1 q.2) → Measurable f →
      Measurable fun q : (ℝ × (ℕ → ℝ)) × Tapes => g (f q.1) q.2 := fun g f hg hf =>
    hg.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  exact key (fun u r => tapesT J w u tr r) (seedsOf J.interior.key) h h1

theorem rec_fix (hr : Measurable (rootRecord w)) {D : S08.Filling} (J : JoinedDisk D.1 D.2)
    (hJ : joinedDisk D.2 = some J) (tr : List (Ev J)) :
    Measurable fun z : ℝ × (ℕ → ℝ) => recT J w (seedsOf J.interior.key z) tr :=
  Measurable.comp (g := fun u : Seeds => recT J w u tr) (recT_measurable J w hJ hr tr)
    (seedsOf_measurable J.interior.key)

theorem tapesE_measurable :
    Measurable fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes => tapesE w q.1.1 q.1.2 q.2 := by
  have h : Measurable fun q : History × ((ℝ × (ℕ → ℝ)) × Tapes) => tapesE w q.1 q.2.1 q.2.2 := by
    refine measurable_from_prod_countable_right fun h => ?_
    by_cases hJ : ∃ J, joinedDisk h.1.2 = some J
    · have e : (fun q : (ℝ × (ℕ → ℝ)) × Tapes => tapesE w h q.1 q.2) = fun q =>
          tapesT hJ.choose w (seedsOf hJ.choose.interior.key q.1) (evs hJ.choose_spec h.2) q.2 :=
        funext fun q => dite_eq_left hJ
      exact e ▸ tapes_fix w hJ.choose (evs hJ.choose_spec h.2)
    · have e : (fun q : (ℝ × (ℕ → ℝ)) × Tapes => tapesE w h q.1 q.2) = fun q => q.2 :=
        funext fun q => dite_eq_right hJ
      exact e ▸ measurable_snd
  have h2 : Measurable fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes => (q.1.1, (q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact h.comp h2

theorem recE_measurable (hr : Measurable (rootRecord w)) :
    Measurable fun q : History × (ℝ × (ℕ → ℝ)) => recE w q.1 q.2 := by
  refine measurable_from_prod_countable_right fun h => ?_
  by_cases hJ : ∃ J, joinedDisk h.1.2 = some J
  · have e : (fun z : ℝ × (ℕ → ℝ) => recE w h z) = fun z =>
        recT hJ.choose w (seedsOf hJ.choose.interior.key z) (evs hJ.choose_spec h.2) :=
      funext fun z => dite_eq_left hJ
    exact e ▸ rec_fix w hr hJ.choose hJ.choose_spec (evs hJ.choose_spec h.2)
  · have e : (fun z : ℝ × (ℕ → ℝ) => recE w h z) = fun _ =>
        ((⟨0,0⟩,[],0,fun _ => 0),fun _ => ⟨0,S03.pointDisk⟩) :=
      funext fun z => dite_eq_right hJ
    exact e ▸ measurable_const

theorem childTapes_measurable (he : Measurable (exposure w)) :
    Measurable fun p : FanInput × Tapes => childTapes w p.1 p.2 := by
  have h : (fun p : FanInput × Tapes => childTapes w p.1 p.2) =
      fun p => tapesE w (exposure w p.1).1 (exposure w p.1).2 p.2 := by
    funext p; exact (tapesE_eq w p.1 p.2).symm
  rw [h]
  exact (tapesE_measurable w).comp ((he.comp measurable_fst).prodMk measurable_snd)

/-- One root disk of positive perimeter. -/
theorem disk_law (hl : SharedListLaw) (he : Measurable (exposure w))
    (hr : Measurable (rootRecord w)) (hf : Measurable (fillings w)) (D : S08.Filling) (hD : 0 < D.1)
    {B : Set (Record × (ℕ → S08.Filling))} (hB : MeasurableSet B) {C : Set Tapes}
    (hC : MeasurableSet C) :
    (seedsLaw.prod tapesLaw) {p | recFill w (D,p.1) ∈ B ∧ childTapes w (D,p.1) p.2 ∈ C} =
      seedsLaw {u | recFill w (D,u) ∈ B} * tapesLaw C := by
  obtain ⟨J, hJ, -⟩ := joinedDisk_spec D.2 (P481.CapSphere_of D hD).1
  have hR : Measurable fun u : Seeds => recFill w (D,u) :=
    (recFill_measurable w hr hf).comp measurable_prodMk_left
  have hS : MeasurableSet {p : Seeds × Tapes | recFill w (D,p.1) ∈ B ∧
      childTapes w (D,p.1) p.2 ∈ C} :=
    ((hR.comp measurable_fst) hB).inter (((childTapes_measurable w he).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hC)
  have ho := ov_measurable J.interior.key
  have hRB : MeasurableSet {u : Seeds | recFill w (D,u) ∈ B} := hR hB
  have hlaw : (seedsLaw.prod listLaw).map (fun p => ov J.interior.key p.1 p.2) = seedsLaw :=
    ov_law J.interior.key
  have h1 : ∀ u : Seeds, recFill w (D,u) = recT J w u (trace J w u) := fun u => rec_eq J w hJ u
  have h2 : ∀ (u : Seeds) r, childTapes w (D,u) r = tapesT J w u (trace J w u) r :=
    fun u r => childTapes_eq J w hJ u r
  have hg := measurable_measure_prodMk_left (ν := tapesLaw) hS
  rw [Measure.prod_apply hS]
  conv_lhs => rw [← hlaw]
  rw [lintegral_map hg ho, lintegral_prod (fun p : Seeds × (ℕ → ℝ) =>
    tapesLaw (Prod.mk (ov J.interior.key p.1 p.2) ⁻¹' {p : Seeds × Tapes |
      recFill w (D,p.1) ∈ B ∧ childTapes w (D,p.1) p.2 ∈ C})) (hg.comp ho).aemeasurable]
  conv_rhs => rw [← hlaw, Measure.map_apply ho hRB, Measure.prod_apply (ho hRB),
    ← lintegral_mul_const _ (measurable_measure_prodMk_left (ho hRB))]
  refine lintegral_congr fun u => ?_
  have hf := fibre_law J w u hl hD hJ hr hB hC
  have hS' : MeasurableSet {p : (ℕ → ℝ) × Tapes | recT J w (ov J.interior.key u p.1)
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
    (hr : Measurable (rootRecord w)) (hf : Measurable (fillings w)) :
    ((fanLaw k).prod tapesLaw).map (fun v => (recFill w v.1, childTapes w v.1 (rawTapes w v))) =
      ((fanLaw k).map (recFill w)).prod tapesLaw := by
  obtain ⟨he, hm, hlaw⟩ := hR
  have hrf := recFill_measurable w hr hf
  have hct := childTapes_measurable w he
  have hG : Measurable fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (recE w q.1.1 q.1.2, tapesE w q.1.1 q.1.2 q.2) :=
    ((recE_measurable w hr).comp measurable_fst).prodMk (tapesE_measurable w)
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
      (recE w q.1.1 q.1.2, tapesE w q.1.1 q.1.2 q.2)) h0
  rw [Measure.map_map hG hj, Measure.map_map hG hi] at h1
  have e1 : ((fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (recE w q.1.1 q.1.2, tapesE w q.1.1 q.1.2 q.2)) ∘ fun v : FanInput × Tapes => (exposure w v.1,rawTapes w v)) =
      fun v => (recFill w v.1, childTapes w v.1 (rawTapes w v)) := by
    funext v; exact Prod.ext (recE_eq w v.1) (tapesE_eq w v.1 _)
  have e2 : ((fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (recE w q.1.1 q.1.2, tapesE w q.1.1 q.1.2 q.2)) ∘ fun v : FanInput × Tapes => (exposure w v.1,v.2)) =
      fun v => (recFill w v.1, childTapes w v.1 v.2) := by
    funext v; exact Prod.ext (recE_eq w v.1) (tapesE_eq w v.1 _)
  rw [e1, e2] at h1
  rw [h1]
  have hv : Measurable fun v : FanInput × Tapes => (recFill w v.1, childTapes w v.1 v.2) :=
    (hrf.comp measurable_fst).prodMk hct
  have : IsProbabilityMeasure ((fanLaw k).map (recFill w)) :=
    (Measure.isProbabilityMeasure_map_iff hrf.aemeasurable).2 inferInstance
  refine (Measure.prod_eq fun B C hB hC => ?_).symm
  rw [Measure.map_apply hv (hB.prod hC), Measure.map_apply hrf hB]
  have hS : MeasurableSet {q : S08.Filling × (Seeds × Tapes) | recFill w (q.1,q.2.1) ∈ B ∧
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
      ((fun v : FanInput × Tapes => (recFill w v.1, childTapes w v.1 v.2)) ⁻¹' B ×ˢ C) =
      ((P480.crit k).prod (seedsLaw.prod tapesLaw)) {q : S08.Filling × (Seeds × Tapes) |
        recFill w (q.1,q.2.1) ∈ B ∧ childTapes w (q.1,q.2.1) q.2.2 ∈ C} := by
    rw [← hassoc, MeasurableEquiv.map_apply]
    rfl
  have h4 : (fanLaw k) (recFill w ⁻¹' B) =
      ∫⁻ D, seedsLaw {u | recFill w (D,u) ∈ B} ∂P480.crit k := by
    change ((P480.crit k).prod seedsLaw) _ = _
    rw [Measure.prod_apply (hrf hB)]
    rfl
  have h5 : Measurable fun D : S08.Filling => seedsLaw {u | recFill w (D,u) ∈ B} :=
    measurable_measure_prodMk_left (hrf hB)
  rw [h3, h4, Measure.prod_apply hS, ← lintegral_mul_const _ h5]
  refine lintegral_congr_ae (hper.mono fun D hD => ?_)
  exact disk_law w hl he hr hf D (by omega) hB hC

end CriticalFK.P956

#print axioms CriticalFK.P956.joint_law
