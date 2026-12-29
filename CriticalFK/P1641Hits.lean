import CriticalFK.P1641Rec
import CriticalFK.P1157
import CriticalFK.P266Geometry

/-! P1641: sets on the sphere through the unions of balls which they meet, and the images of finite cells under the
placement of a stage: "the image of the cell meets an open set" is a Borel property of the stage. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1641
open I01 P557

/-! Smallness and nearness read from the places. -/

/-- Smallness, read from the places. -/
def SmallB (ε : ℝ) (p : ℕ → Bool) : Prop :=
  ∀ i j, p i = true → p j = true → ∃ z ∈ ballUnion i, ∃ w ∈ ballUnion j, dist z w < ε

/-- A lies in the neighbourhood of C, read from the places. -/
def NearB (ε : ℝ) (p q : ℕ → Bool) : Prop :=
  ∀ i, p i = true → ∃ j, q j = true ∧ ∀ w ∈ ballUnion j, ∃ z ∈ ballUnion i, dist z w < ε

theorem mem_placesOf {A : Set ST1.Sphere} {i : ℕ} : P591.placesOf A i = true ↔ (A ∩ ballUnion i).Nonempty :=
  decide_eq_true_iff

theorem smallB_of {ε : ℝ} {A : Set ST1.Sphere} (h : Small ε A) : SmallB ε (P591.placesOf A) := fun i j hi hj => by
  obtain ⟨z,hz,hz'⟩ := mem_placesOf.1 hi
  obtain ⟨w,hw,hw'⟩ := mem_placesOf.1 hj
  exact ⟨z,hz',w,hw',h z hz w hw⟩

theorem small_of {ε δ : ℝ} (hδ : ε < δ) {A : Set ST1.Sphere} (h : SmallB ε (P591.placesOf A)) : Small δ A := by
  intro z hz w hw
  have h0 : 0 < (δ - ε) / 2 := by linarith
  obtain ⟨i,hi,hi'⟩ := exists_small z Metric.isOpen_ball (Metric.mem_ball_self h0)
  obtain ⟨j,hj,hj'⟩ := exists_small w Metric.isOpen_ball (Metric.mem_ball_self h0)
  obtain ⟨z',hz',w',hw',hd⟩ := h i j (mem_placesOf.2 ⟨z,hz,hi⟩) (mem_placesOf.2 ⟨w,hw,hj⟩)
  have h1 : dist z z' < (δ - ε) / 2 := by rw [dist_comm]; exact hi' hz'
  have h2 : dist w' w < (δ - ε) / 2 := hj' hw'
  linarith [dist_triangle z z' w, dist_triangle z' w' w]

theorem nearB_of {ε : ℝ} {A C : Set ST1.Sphere} (h : ∀ z ∈ A, ∃ w ∈ C, dist z w < ε) :
    NearB ε (P591.placesOf A) (P591.placesOf C) := fun i hi => by
  obtain ⟨z,hz,hz'⟩ := mem_placesOf.1 hi
  obtain ⟨w,hw,hd⟩ := h z hz
  obtain ⟨j,hj,hj'⟩ := exists_small w (U := Metric.ball z ε) Metric.isOpen_ball (by rwa [Metric.mem_ball, dist_comm])
  exact ⟨j,mem_placesOf.2 ⟨w,hw,hj⟩,fun v hv => ⟨z,hz',by rw [dist_comm]; exact hj' hv⟩⟩

theorem near_of {ε δ : ℝ} (hδ : ε < δ) {A C : Set ST1.Sphere} (h : NearB ε (P591.placesOf A) (P591.placesOf C)) :
    ∀ z ∈ A, ∃ w ∈ C, dist z w < δ := by
  intro z hz
  obtain ⟨i,hi,hi'⟩ := exists_small z Metric.isOpen_ball (Metric.mem_ball_self (sub_pos.2 hδ))
  obtain ⟨j,hj,h1⟩ := h i (mem_placesOf.2 ⟨z,hz,hi⟩)
  obtain ⟨w,hw,hw'⟩ := mem_placesOf.1 hj
  obtain ⟨v,hv,hd⟩ := h1 w hw'
  have h2 : dist z v < δ - ε := by rw [dist_comm]; exact hi' hv
  exact ⟨w,hw,by linarith [dist_triangle z v w]⟩

section
variable {X : Type*} [MeasurableSpace X] {p q : X → ℕ → Bool}

theorem place_test (hp : Measurable p) (i : ℕ) : Measurable fun x => p x i = true :=
  (measurable_of_countable fun b : Bool => b = true).comp ((measurable_pi_apply i).comp hp)

theorem smallB_measurable (ε : ℝ) (hp : Measurable p) : Measurable fun x => SmallB ε (p x) :=
  Measurable.forall fun i => Measurable.forall fun j =>
    (place_test hp i).imp ((place_test hp j).imp measurable_const)

theorem nearB_measurable (ε : ℝ) (hp : Measurable p) (hq : Measurable q) : Measurable fun x => NearB ε (p x) (q x) :=
  Measurable.forall fun i => (place_test hp i).imp
    (Measurable.exists fun j => (place_test hq j).and measurable_const)
end

/-! Finite maps and placements. -/

/-- Size and class of a finite map. -/
abbrev Cls := Σ k : ℕ, ST1.F (ST4.size k)
abbrev Cls.map (c : Cls) : ST1.Decorated (ST4.size c.1) := ST1.representative c.2
def cls (z : PalmSample) : Cls := ⟨z.1,z.2.1.1.1⟩

/-- The three marks, if the map has the class c. -/
def marksAt (c : Cls) (z : PalmSample) : ST1.MarkTriple c.map.1.val :=
  if h : cls z = c then h ▸ z.2.1.1.2 else ST1.cornerMarks _

theorem marksAt_cls (z : PalmSample) : marksAt (cls z) z = z.2.1.1.2 := by
  unfold marksAt
  rw [dite_eq_left rfl]

theorem marksAt_measurable (c : Cls) : Measurable (marksAt c) := by
  apply P191.measurable_sigma_out
  intro k
  have h : Measurable fun y : ST1.Sample (ST4.size k) =>
      if h : (⟨k,y.1⟩ : Cls) = c then (h ▸ y.2 : ST1.MarkTriple c.map.1.val) else ST1.cornerMarks _ := by
    apply P191.measurable_sigma_out
    intro M
    by_cases h : (⟨k,M⟩ : Cls) = c
    · subst h
      simp only [dite_true]
      exact measurable_id
    · simp only [h, dite_false]
      exact measurable_const
  exact h.comp measurable_fst.fst

theorem homeo_symm_eq (c : Charts) (w : ST1.Sphere) : (homeo c).symm w =
    if (∀ z, app c.2 (app c.1 z) = z) ∧ ∀ z, app c.1 (app c.2 z) = z then app c.2 w else w := by
  unfold homeo
  split_ifs <;> rfl

theorem app_continuous : Continuous fun q : ChartStage × ST1.Sphere => app q.1 q.2 :=
  (continuous_eval : Continuous fun q : SphereContinuous × ST1.Sphere => q.1 q.2)

theorem inverse_measurableSet :
    MeasurableSet {c : Charts | (∀ z, app c.2 (app c.1 z) = z) ∧ ∀ z, app c.1 (app c.2 z) = z} := by
  have h (z : ST1.Sphere) : Continuous fun c : ChartStage => app c z :=
    app_continuous.comp (continuous_id.prodMk continuous_const)
  have h1 : IsClosed (⋂ z, {c : Charts | app c.2 (app c.1 z) = z}) := isClosed_iInter fun z => isClosed_eq
    (app_continuous.comp (continuous_snd.prodMk ((h z).comp continuous_fst))) continuous_const
  have h2 : IsClosed (⋂ z, {c : Charts | app c.1 (app c.2 z) = z}) := isClosed_iInter fun z => isClosed_eq
    (app_continuous.comp (continuous_fst.prodMk ((h z).comp continuous_snd))) continuous_const
  convert (h1.inter h2).measurableSet using 1
  ext c
  simp

theorem homeo_symm_measurable : Measurable fun q : Charts × ST1.Sphere => (homeo q.1).symm q.2 := by
  simp only [homeo_symm_eq]
  exact Measurable.ite (measurable_fst inverse_measurableSet)
    (app_continuous.measurable.comp (measurable_fst.snd.prodMk measurable_snd)) measurable_snd

/-- The placement of a stage on the sphere of the class c. -/
def move (c : Cls) (s : Stage) (q : ST1.FlagSphere c.map.1.val) : ST1.Sphere :=
  (homeo s.2).symm (ST4.uniformization c.map.1 (marksAt c s.1) q)

theorem move_cls (s : Stage) (q) : move (cls s.1) s q = place s q := by
  unfold move
  rw [marksAt_cls]
  exact congrArg (homeo s.2).symm (P539.unif_eq s.1 q).symm

theorem move_continuous (c : Cls) (s : Stage) : Continuous (move c s) :=
  (homeo s.2).symm.continuous.comp (ContinuousMap.continuous _)

theorem move_measurable (c : Cls) (q : ST1.FlagSphere c.map.1.val) : Measurable fun s => move c s q :=
  homeo_symm_measurable.comp (measurable_snd.prodMk ((P266.uniformizationMeasurable _ _).comp
    (((marksAt_measurable c).comp measurable_fst).prodMk measurable_const)))

/-- Images of sets which depend on a countable reading of the map meet an open set: a Borel test. -/
theorem meets_measurable {X : Type*} [MeasurableSpace X] {K : Cls → Type} [∀ c, Countable (K c)]
    {F : X → Σ c, K c} (hF : ∀ v, MeasurableSet {x | F x = v}) {σ : X → Stage} (hσ : Measurable σ)
    (S : (v : Σ c, K c) → Set (ST1.FlagSphere v.1.map.1.val)) {U : Set ST1.Sphere} (hU : IsOpen U) :
    Measurable fun x => (move (F x).1 (σ x) '' S (F x) ∩ U).Nonempty := by
  have key (v : Σ c, K c) : MeasurableSet {x | (move v.1 (σ x) '' S v ∩ U).Nonempty} := by
    obtain ⟨D,hD,hc,hd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (S v)).exists_countable_dense_subset
    have e : {x | (move v.1 (σ x) '' S v ∩ U).Nonempty} = ⋃ q ∈ D, {x | move v.1 (σ x) q ∈ U} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion₂, exists_prop]
      constructor
      · rintro ⟨_,⟨q,hq,rfl⟩,h⟩
        obtain ⟨q',h1,h2⟩ := mem_closure_iff.1 (hd hq) _ (hU.preimage (move_continuous v.1 (σ x))) h
        exact ⟨q',h2,h1⟩
      · rintro ⟨q,hq,h⟩
        exact ⟨_,⟨q,hD hq,rfl⟩,h⟩
    rw [e]
    exact MeasurableSet.biUnion hc fun q _ => ((move_measurable v.1 q).comp hσ) hU.measurableSet
  have e : {x | (move (F x).1 (σ x) '' S (F x) ∩ U).Nonempty} =
      ⋃ v, {x | F x = v} ∩ {x | (move v.1 (σ x) '' S v ∩ U).Nonempty} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨F x,rfl,h⟩,fun ⟨v,h1,h2⟩ => by rw [h1]; exact h2⟩
  refine measurableSet_setOfPred.1 ?_
  rw [e]
  exact MeasurableSet.iUnion fun v => (hF v).inter (key v)

/-- The caller at the address a, with the class of the map. -/
def callerAt (a : S12.Address) (z : PalmSample) : Σ c : Cls, Option (FanCaller c.map) := ⟨cls z,finiteCaller z a⟩

theorem callerAt_measurable (a : S12.Address) (v) : MeasurableSet {z | callerAt a z = v} :=
  measurableSet_setOfPred.2 (P1157.two_callers a [] fun k M o _ =>
    ((⟨⟨k,M⟩,o⟩ : Σ c : Cls, Option (FanCaller c.map)) = v))

/-- The cell of a caller. -/
def cellAt (v : Σ c : Cls, Option (FanCaller c.map)) : Set (ST1.FlagSphere v.1.map.1.val) :=
  match v.2 with
  | none => ∅
  | some c => c.disk.cell

theorem finiteCell_cellAt {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell p ω j a = p.placement ω j '' cellAt (callerAt a (p.finite j ω)) := by
  simp only [finitePrimaryCell, cellAt, callerAt]
  cases finiteCaller (p.finite j ω) a with
  | none => exact (image_empty _).symm
  | some c => rfl

theorem finiteCell_eq (P : ℕ → ℝ) (ν : Measure Rec) (e : Rec) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell (copy P ν).primary e j a = move (cls (e.1 j).1) (e.1 j) '' cellAt (callerAt a (e.1 j).1) := by
  have h : move (cls (e.1 j).1) (e.1 j) = place (e.1 j) := funext (move_cls _)
  rw [h]
  exact finiteCell_cellAt (copy P ν).primary e j a

theorem stage_measurable (j : ℕ) : Measurable fun e : Rec => e.1 j := (measurable_pi_apply j).comp measurable_fst

theorem finiteCell_places (P : ℕ → ℝ) (ν : Measure Rec) (j : ℕ) (a : S12.Address) :
    Measurable fun e : Rec => P591.placesOf (finitePrimaryCell (copy P ν).primary e j a) := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [finiteCell_eq, P591.placesOf]
  exact (measurable_of_countable fun p : Prop => decide p).comp
    (meets_measurable (F := fun e : Rec => callerAt a (e.1 j).1)
      (fun v => (stage_measurable j).fst (callerAt_measurable a v)) (stage_measurable j) cellAt (P591.ballUnion_open i))

end CriticalFK.P1641
