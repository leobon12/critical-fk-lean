import CriticalFK.P1698Reads
import CriticalFK.P1698Cells
import CriticalFK.P655Measurable
import CriticalFK.P660FanGood

/-! P1698: all readings of a limit fan as one measurable map into a space with a countable base; along the points of a conull set with nearly the
same readings the structure `Reads` holds. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1698
open S48 S07 P655 P912

local instance closedsMS_read : MeasurableSpace (Closeds ST3.Sphere) := borel _
local instance closedsBS_read : BorelSpace (Closeds ST3.Sphere) := ⟨rfl⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The real numbers which are read at an address. -/
def nums (Φ : FanSpace T Z) (s : Z → List ℕ → ℕ → ℝ) (z : Z) (a : List ℕ) : Fin 4 ⊕ (Fin 3 × ℕ) → ℝ
  | .inl 0 => Φ.size z a
  | .inl 1 => (T.disk (Φ.node z a)).totalArea
  | .inl 2 => (Φ.path z a).1.toReal
  | .inl 3 => Φ.marks z a 0
  | .inr (0, j) => entryAt Φ z a j
  | .inr (1, j) => placeAt Φ z a j
  | .inr (2, j) => s z a j

/-- The yes-no questions at an address. -/
def bits (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : Fin 3 ⊕ (Fin 2 × ℕ) → Bool
  | .inl 0 => decide (Φ.Fresh z a)
  | .inl 1 => Φ.positive z a
  | .inl 2 => Φ.rightward z a
  | .inr (0, j) => decide ((Φ.rim z a).birth = [] → entryAt Φ z a j ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi)
  | .inr (1, j) => decide (entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi)

/-- The boundary labels of the root. -/
def labels (Φ : FanSpace T Z) (z : Z) : C(Icc (0 : ℝ) 1, ST3.Sphere) :=
  if h : Continuous (Φ.rooted z []).label then ⟨fun t => OnePoint.some ((Φ.rooted z []).label t), OnePoint.continuous_coe.comp (h.comp continuous_subtype_val)⟩
  else ContinuousMap.const _ OnePoint.infty

abbrev Space := (List ℕ → Fin 4 ⊕ (Fin 3 × ℕ) → ℝ) × (List ℕ → Fin 3 ⊕ (Fin 2 × ℕ) → Bool) × (List ℕ → Closeds ST3.Sphere) × (List ℕ → S12.SidePath) ×
  C(Icc (0 : ℝ) 1, ST3.Sphere)

def reading (Φ : FanSpace T Z) (s : Z → List ℕ → ℕ → ℝ) (z : Z) : Space :=
  (nums Φ s z, bits Φ z, fun a => cellK Φ a z, fun a => pathOf (Φ.path z a), labels Φ z)

variable {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ}

theorem decide_aemeasurable {μ : Measure Z} {P : Z → Prop} [∀ z, Decidable (P z)] (h : NullMeasurableSet {z | P z} μ) : AEMeasurable (fun z => decide (P z)) μ := by
  obtain ⟨t, h1, h2⟩ := h
  refine ⟨fun z => if z ∈ t then true else false, Measurable.ite h1 measurable_const measurable_const, ?_⟩
  filter_upwards [h2] with z hz
  have h3 : P z ↔ z ∈ t := Iff.of_eq hz
  by_cases h4 : z ∈ t
  · rw [ite_eq_left h4]; exact decide_eq_true (h3.2 h4)
  · rw [ite_eq_right h4]; exact decide_eq_false fun h => h4 (h3.1 h)

theorem place_aemeasurable (h : IsFan Φ) (a : List ℕ) (j : ℕ) : AEMeasurable (fun z => placeAt Φ z a j) Φ.law := by
  have hb : MeasurableSet {q : Coord × ℝ × ℝ | q.1.1 = a} :=
    (measurable_fst.fst : Measurable fun q : Coord × ℝ × ℝ => q.1.1) (MeasurableSet.of_discrete (s := {a}))
  have hm : Measurable fun q : Coord × ℝ × ℝ => if q.1.1 = a ∧ (a = [] → Φ.start = none) then Int.fract (q.2.1 + q.2.2)
      else (q.2.1 - q.1.2.2.2.1) * q.1.2.2.2.2 :=
    Measurable.ite (hb.inter (MeasurableSet.const _)) (measurable_fract.comp (measurable_snd.fst.add measurable_snd.snd)) (by fun_prop)
  refine (hm.comp_aemeasurable ((rim_aemeasurable h a).prodMk ((entry_aemeasurable h a (j + 1)).prodMk (marks_measurable h a 0).aemeasurable))).congr ?_
  refine Eventually.of_forall fun z => ?_
  simp only [Function.comp_def, toCoord, placeAt, FanSpace.Fresh, Rim.own, entryAt]
  exact ite_inst _ _ _ _

theorem nums_aemeasurable (h : IsFan Φ) (hs : ∀ a n, AEMeasurable (fun z => s z a n) Φ.law) (a : List ℕ) :
    ∀ i, AEMeasurable (fun z => nums Φ s z a i) Φ.law
  | .inl 0 => size_aemeasurable h a []
  | .inl 1 => (P484.measurable_totalArea.comp (h.1.2.1.comp (h.2.2.2.2.1 a))).aemeasurable
  | .inl 2 => ((measurable_fst.comp (measurable_path h a)).ennreal_toReal).aemeasurable
  | .inl 3 => (marks_measurable h a 0).aemeasurable
  | .inr (0, j) => entry_aemeasurable h a (j + 1)
  | .inr (1, j) => place_aemeasurable h a j
  | .inr (2, j) => hs a j

theorem bits_aemeasurable (h : IsFan Φ) (a : List ℕ) : ∀ i, AEMeasurable (fun z => bits Φ z a i) Φ.law
  | .inl 0 => decide_aemeasurable (null_fresh h a)
  | .inl 1 => (decide_aemeasurable (null_positive h a true)).congr (Eventually.of_forall fun z => by
      change decide (true = Φ.positive z a) = bits Φ z a _
      cases hx : Φ.positive z a <;> simp [bits, hx])
  | .inl 2 => (decide_aemeasurable (null_rightward h a true)).congr (Eventually.of_forall fun z => by
      change decide (true = Φ.rightward z a) = bits Φ z a _
      cases hx : Φ.rightward z a <;> simp [bits, hx])
  | .inr (0, j) => decide_aemeasurable (by
      have h1 : NullMeasurableSet {z | (Φ.rim z a).birth = []} Φ.law := null_pre (birth_aemeasurable h a) (MeasurableSet.of_discrete (s := {[]}))
      have h2 : NullMeasurableSet {z | entryAt Φ z a j ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi} Φ.law :=
        null_pre (entry_aemeasurable h a (j + 1)) measurableSet_Ioo
      convert h1.compl.union h2 using 1
      ext z; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; exact imp_iff_not_or)
  | .inr (1, j) => decide_aemeasurable (P := fun z => entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi) (by
      have h1 := (rim_aemeasurable h a).prodMk (entry_aemeasurable h a (j + 1))
      exact null_pre h1 (S := {q : Coord × ℝ | q.1.2.1 < q.2 ∧ q.2 < q.1.2.2.1})
        ((measurableSet_lt (f := fun q : Coord × ℝ => q.1.2.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)).inter
          (measurableSet_lt (f := fun q : Coord × ℝ => q.2) (g := fun q => q.1.2.2.1) (by fun_prop) (by fun_prop))))

theorem path_measurable (h : IsFan Φ) (a : List ℕ) : Measurable fun z => pathOf (Φ.path z a) := by
  refine GMCTilings.CadlagPath.measurable_of_forall_eval fun t => ?_
  simp only [pathOf_apply]
  have h1 := (P142.measurable_side .left t).comp (measurable_path h a)
  have h2 := (P142.measurable_side .right t).comp (measurable_path h a)
  have hg : Continuous fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  exact hg.measurable.comp (h1.prodMk h2)

theorem labels_aemeasurable (h : IsFan Φ) : AEMeasurable (labels Φ) Φ.law := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 (rooted_regular h))
  refine ⟨fun z => if z ∈ N then ContinuousMap.const _ OnePoint.infty else labels Φ z, ?_, ?_⟩
  · rw [ContinuousMap.measurable_iff_eval]
    intro t
    have h4 : Measurable fun z => (OnePoint.some ((Φ.rooted z []).label t) : ST3.Sphere) :=
      OnePoint.continuous_coe.measurable.comp (P660.measurable_label2.comp ((rooted_measurable h).prodMk measurable_const))
    have h6 : (fun z => (if z ∈ N then ContinuousMap.const _ OnePoint.infty else labels Φ z : C(Icc (0 : ℝ) 1, ST3.Sphere)) t) =
        fun z => if z ∈ N then (OnePoint.infty : ST3.Sphere) else OnePoint.some ((Φ.rooted z []).label t) := ?_
    · rw [h6]; exact Measurable.ite h2 measurable_const h4
    funext z
    by_cases hz : z ∈ N
    · simp only [ite_eq_left hz]; rfl
    · have h5 : RegularDisk (Φ.rooted z []) := by by_contra h; exact hz (h1 h)
      simp only [ite_eq_right hz]
      unfold labels
      rw [dite_eq_left (P660.label_continuous h5)]; rfl
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with z hz
    exact (ite_eq_right hz).symm

theorem reading_aemeasurable (h : IsFan Φ) (hs : ∀ a n, AEMeasurable (fun z => s z a n) Φ.law) : AEMeasurable (reading Φ s) Φ.law :=
  (aemeasurable_pi_iff.2 fun a => aemeasurable_pi_iff.2 fun i => nums_aemeasurable h hs a i).prodMk
    ((aemeasurable_pi_iff.2 fun a => aemeasurable_pi_iff.2 fun i => bits_aemeasurable h a i).prodMk
      ((aemeasurable_pi_iff.2 fun a => (measurable_cellK h a).aemeasurable).prodMk
        ((aemeasurable_pi_iff.2 fun a => (path_measurable h a).aemeasurable).prodMk (labels_aemeasurable h))))

/-- What is used of one fan. -/
def Fine (Φ : FanSpace T Z) (s : Z → List ℕ → ℕ → ℝ) (z : Z) : Prop :=
  Typical Φ z ∧ P660.GoodFan Φ z ∧ RegularDisk (Φ.rooted z []) ∧ ∀ a n, 0 < s z a n

/-- **From readings to `Reads`.** -/
theorem reads_of (h : IsFan Φ) {l : Filter Z} {z₀ : Z} (h₀ : Fine Φ s z₀) (hl : ∀ᶠ z in l, Fine Φ s z)
    (ht : Tendsto (reading Φ s) l (𝓝 (reading Φ s z₀))) : Reads Φ s z₀ l := by
  obtain ⟨t1, t2, t3, t4, t5⟩ : Tendsto (fun z => nums Φ s z) l (𝓝 (nums Φ s z₀)) ∧ Tendsto (fun z => bits Φ z) l (𝓝 (bits Φ z₀)) ∧
      Tendsto (fun z a => cellK Φ a z) l (𝓝 fun a => cellK Φ a z₀) ∧ Tendsto (fun z a => pathOf (Φ.path z a)) l (𝓝 fun a => pathOf (Φ.path z₀ a)) ∧
      Tendsto (labels Φ) l (𝓝 (labels Φ z₀)) := by
    refine ⟨(continuous_fst.tendsto _).comp ht, (continuous_snd.fst.tendsto _).comp ht, (continuous_snd.snd.fst.tendsto _).comp ht,
      (continuous_snd.snd.snd.fst.tendsto _).comp ht, (continuous_snd.snd.snd.snd.tendsto _).comp ht⟩
  have n : ∀ a i, Tendsto (fun z => nums Φ s z a i) l (𝓝 (nums Φ s z₀ a i)) := fun a i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t1 a) i
  have b : ∀ a i, ∀ᶠ z in l, bits Φ z a i = bits Φ z₀ a i := fun a i =>
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t2 a) i).eventually ((isOpen_discrete {bits Φ z₀ a i}).mem_nhds rfl)
  have reg : ∀ {z}, Typical Φ z → ∀ a, CornerRegular (Φ.path z a) := fun hz a => (hz a).1.1.2.2.1.1
  exact {
    size := fun a => n a (.inl 0)
    area := fun a => n a (.inl 1)
    life := fun a => n a (.inl 2)
    source := fun a => n a (.inl 3)
    entry := fun a j => n a (.inr (0, j))
    place := fun a j => n a (.inr (1, j))
    modulus := fun a j => n a (.inr (2, j))
    fresh := fun a => (b a (.inl 0)).mono fun z hz => decide_eq_decide.1 hz
    positive := fun a => b a (.inl 1)
    rightward := fun a => b a (.inl 2)
    window := fun a j => (b a (.inr (0, j))).mono fun z hz => decide_eq_decide.1 hz
    inside := fun a j => (b a (.inr (1, j))).mono fun z hz => decide_eq_decide.1 hz
    path := fun a => tendsto_pi_nhds.1 t4 a
    cell := fun a ε hε => by
      have h1 : ∀ᶠ z in l, edist (cellK Φ a z) (cellK Φ a z₀) < ENNReal.ofReal ε :=
        EMetric.tendsto_nhds.1 (tendsto_pi_nhds.1 t3 a) _ (ENNReal.ofReal_pos.2 hε)
      filter_upwards [h1, hl] with z h2 h3
      have key : ∀ {z z'}, Typical Φ z → Typical Φ z' → edist (cellK Φ a z) (cellK Φ a z') < ENNReal.ofReal ε → ∀ w ∈ closedBall (0 : ℂ) 1,
          ∃ w' ∈ closedBall (0 : ℂ) 1, dist (OnePoint.some (Φ.view z a w) : ST3.Sphere) (OnePoint.some (Φ.view z' a w')) < ε := by
        intro z z' hz hz' hd w hw
        have h4 : (OnePoint.some (Φ.view z a w) : ST3.Sphere) ∈ (cellK Φ a z : Set ST3.Sphere) := by
          rw [cellK_eq h hz]; exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        obtain ⟨y, h5, h6⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt h4 hd
        rw [cellK_eq h hz'] at h5
        obtain ⟨_, ⟨w', hw', rfl⟩, rfl⟩ := h5
        exact ⟨w', hw', by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at h6⟩
      exact ⟨key h3.1 h₀.1 h2, key h₀.1 h3.1 (by rwa [edist_comm])⟩
    label := fun ε hε => by
      filter_upwards [Metric.tendsto_nhds.1 t5 ε hε, hl] with z h2 h3 t
      have h4 : ∀ {z}, RegularDisk (Φ.rooted z []) → ∀ t, (OnePoint.some ((Φ.rooted z []).label t) : ST3.Sphere) =
          labels Φ z ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ := fun {z} hz t => by
        have h5 := P660.label_shift (Φ.rooted z []) (Int.fract t) ⌊t⌋
        rw [Int.fract_add_floor] at h5
        unfold labels
        rw [dite_eq_left (P660.label_continuous hz), h5]; rfl
      rw [h4 h3.2.2.1, h4 h₀.2.2.1]
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt h2
    finite := hl.mono fun z hz a => (reg hz.1 a).2.1
    regular := reg h₀.1
    sizePos := h₀.2.1.2.1
    modPos := h₀.2.2.2 }

theorem space_borel : BorelSpace Space := by
  have i1 : BorelSpace (List ℕ → Fin 4 ⊕ (Fin 3 × ℕ) → ℝ) := inferInstance
  have i2 : BorelSpace (List ℕ → Fin 3 ⊕ (Fin 2 × ℕ) → Bool) := inferInstance
  have i3 : BorelSpace (List ℕ → Closeds ST3.Sphere) := inferInstance
  have i4 : BorelSpace (List ℕ → S12.SidePath) := inferInstance
  have i5 : BorelSpace C(Icc (0 : ℝ) 1, ST3.Sphere) := inferInstance
  have j4 : BorelSpace ((List ℕ → S12.SidePath) × C(Icc (0 : ℝ) 1, ST3.Sphere)) := Prod.borelSpace
  have j3 : BorelSpace ((List ℕ → Closeds ST3.Sphere) × (List ℕ → S12.SidePath) × C(Icc (0 : ℝ) 1, ST3.Sphere)) := Prod.borelSpace
  have j2 : BorelSpace ((List ℕ → Fin 3 ⊕ (Fin 2 × ℕ) → Bool) × (List ℕ → Closeds ST3.Sphere) × (List ℕ → S12.SidePath) ×
    C(Icc (0 : ℝ) 1, ST3.Sphere)) := Prod.borelSpace
  exact Prod.borelSpace

/-- **The readings.** -/
theorem exists_reading (h : IsFan Φ) (hs : ∀ a n, AEMeasurable (fun z => s z a n) Φ.law) (hs0 : ∀ z a n, 0 < s z a n) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : SecondCountableTopology X) (_ : MeasurableSpace X) (_ : BorelSpace X) (f : Z → X) (D : Set Z),
      Measurable f ∧ MeasurableSet D ∧ (∀ᵐ z ∂Φ.law, z ∈ D) ∧ (∀ z ∈ D, P660.GoodFan Φ z) ∧ ∀ z₀ ∈ D, Reads Φ s z₀ (around f D z₀) := by
  have hr := reading_aemeasurable h hs
  have hg : ∀ᵐ z ∂Φ.law, reading Φ s z = hr.mk _ z ∧ Fine Φ s z := by
    filter_upwards [hr.ae_eq_mk, typical_ae h, P660.goodFan_ae h, rooted_regular h] with z h1 h2 h3 h4 using ⟨h1, h2, h3, h4, hs0 z⟩
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hg)
  have hD : ∀ z ∈ Nᶜ, reading Φ s z = hr.mk _ z ∧ Fine Φ s z := fun z hz => by by_contra h; exact hz (h1 h)
  refine ⟨Space, inferInstance, inferInstance, inferInstance, space_borel, hr.mk _, Nᶜ, hr.measurable_mk, h2.compl,
    measure_eq_zero_iff_ae_notMem.1 h3, fun z hz => (hD z hz).2.2.1, fun z₀ hz₀ => ?_⟩
  have hl : ∀ᶠ z in around (hr.mk _) Nᶜ z₀, z ∈ Nᶜ := mem_inf_of_right (mem_principal_self _)
  refine reads_of h (hD z₀ hz₀).2 (hl.mono fun z hz => (hD z hz).2) ?_
  rw [(hD z₀ hz₀).1]
  refine Tendsto.congr' (hl.mono fun z hz => (hD z hz).1.symm) ?_
  exact tendsto_comap.mono_left inf_le_left

end CriticalFK.P1698
