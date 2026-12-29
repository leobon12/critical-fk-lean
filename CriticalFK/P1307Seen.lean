import CriticalFK.P1307Tests
import CriticalFK.P1307Chars
import CriticalFK.P1150Reduce

/-! P1307: the field in a side off a window, read from countably many tests. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal Distributions
namespace CriticalFK.P1307
open S10 P801 P202 P1171
open IGBlueprint.Root80_5 (block exists_block Disc)

/-- The value of a test in `U` off `D`, zero for all other tests. -/
def seen (D U : Window) (h : PlaneField) (φ : PlaneTest) : ℝ :=
  if tsupport φ ⊆ points U ∧ Disjoint (tsupport φ) (points D) then h φ else 0

theorem measurable_seen (D : Window) {s : S10.Wall → Window} (hs : Measurable s)
    {N : Marked → PlaneField} (hN : Measurable N) (φ : PlaneTest) :
    Measurable fun y : Marked => seen D (s y.2) (N y) φ := by
  have h1 : MeasurableSet {y : Marked | tsupport φ ⊆ points (s y.2)} :=
    (hs.comp measurable_snd) (MoT.S05M2.meas_sub φ.hasCompactSupport.isCompact)
  exact Measurable.ite (h1.inter (MeasurableSet.const _))
    ((measurable_distOn_apply φ).comp hN) measurable_const

section
variable (t : Side) (D : Window) (N : Marked → PlaneField)

theorem sideExt_snd : Measurable[sideExt t D N] (Prod.snd : Marked → S10.Wall) :=
  (comap_measurable _).mono le_sup_left le_rfl

theorem sideExt_seen (φ : PlaneTest) :
    Measurable[sideExt t D N] fun y => seen D (sideWindow y.2 t) (N y) φ := by
  have h : MeasurableSpace.comap (fun y : Marked => seen D (sideWindow y.2 t) (N y) φ)
      inferInstance ≤ sideExt t D N :=
    (le_iSup (fun φ : PlaneTest => MeasurableSpace.comap
      (fun y : Marked => seen D (sideWindow y.2 t) (N y) φ) inferInstance) φ).trans le_sup_right
  exact (comap_measurable _).mono h le_rfl

theorem sideExt_le : sideExt t D N ≤ MeasurableSpace.comap
    (fun y : Marked => (y.2, seen D (sideWindow y.2 t) (N y))) inferInstance := by
  have h0 : Measurable[MeasurableSpace.comap
      (fun y : Marked => (y.2, seen D (sideWindow y.2 t) (N y))) inferInstance]
      (fun y : Marked => (y.2, seen D (sideWindow y.2 t) (N y))) := comap_measurable _
  refine sup_le (measurable_fst.comp h0).comap_le (iSup_le fun φ => ?_)
  exact ((measurable_pi_apply φ).comp (measurable_snd.comp h0)).comap_le

variable (U : Window)

theorem ext_seen (φ : PlaneTest) :
    Measurable[exteriorRecord U D (fun y => restrictField U (N y))] fun y => seen D U (N y) φ := by
  by_cases h : tsupport φ ⊆ points U ∧ Disjoint (tsupport φ) (points D)
  · have h1 := P1150.exterior_read U D (fun y => restrictField U (N y)) (P1150.onto U φ h.1) h.2
    refine (congrArg (Measurable[exteriorRecord U D (fun y => restrictField U (N y))])
      (funext fun y => ?_)).mp h1
    rw [seen, ite_eq_left h]
    exact restrict_eq U (N y) (P1150.onto U φ h.1) φ fun _ => rfl
  · simp only [seen, ite_eq_right h]
    exact measurable_const

theorem ext_le : exteriorRecord U D (fun y => restrictField U (N y)) ≤ MeasurableSpace.comap
    (fun (y : Marked) (i : offT D) => seen D U (N y) i) inferInstance := by
  refine iSup_le fun φ => ?_
  by_cases hφ : Disjoint (tsupport φ) (points D)
  swap
  · rw [ite_eq_right hφ]; exact bot_le
  rw [ite_eq_left hφ]
  let ψ : PlaneTest := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  obtain ⟨u, hu, ht⟩ := offT_dense D U ψ φ.tsupport_subset hφ
  have h0 : Measurable[MeasurableSpace.comap
      (fun (y : Marked) (i : offT D) => seen D U (N y) i) inferInstance]
      (fun (y : Marked) (i : offT D) => seen D U (N y) i) := comap_measurable _
  refine Measurable.comap_le (@measurable_of_tendsto_metrizable _ _ (MeasurableSpace.comap
    (fun (y : Marked) (i : offT D) => seen D U (N y) i) inferInstance) _ _ _ _
    (fun n y => seen D U (N y) (u n)) _ (fun n => (measurable_pi_apply (u n)).comp h0)
    (tendsto_pi_nhds.2 fun y => ?_))
  rw [restrict_eq U (N y) φ ψ fun _ => rfl]
  simp only [seen, ite_eq_left (hu _)]
  exact ((map_continuous (N y)).tendsto ψ).comp ht

end

/-- The countable record: the field in the side off `D`, and the event. -/
def crec (D : Window) (s : S10.Wall → Window) (N : Marked → PlaneField) (E : Marked → Window)
    (y : Marked) : (offT D → ℝ) × Prop := (fun i => seen D (s y.2) (N y) i, y ∈ below D E)

theorem crec_cg (D : Window) : MeasurableSpace.CountablyGenerated ((offT D → ℝ) × Prop) := by
  have : Countable (offT D) := (offT_countable D).to_subtype
  infer_instance

theorem crec_event {D U : Window} {N : Marked → PlaneField} {E : Marked → Window} {A : Set Marked}
    (hA : MeasurableSet[exteriorRecord U D (fun y => restrictField U (N y)) ⊔
      MeasurableSpace.generateFrom {below D E}] A) :
    ∃ C, MeasurableSet C ∧ A = crec D (fun _ => U) N E ⁻¹' C := by
  have h0 : Measurable[MeasurableSpace.comap (crec D (fun _ => U) N E) inferInstance]
      (crec D (fun _ => U) N E) := comap_measurable _
  have h : exteriorRecord U D (fun y => restrictField U (N y)) ⊔
      MeasurableSpace.generateFrom {below D E} ≤
      MeasurableSpace.comap (crec D (fun _ => U) N E) inferInstance := by
    refine sup_le ((ext_le D N U).trans (measurable_fst.comp h0).comap_le)
      (MeasurableSpace.generateFrom_le ?_)
    rintro _ rfl
    exact ⟨{q | q.2}, measurableSet_setOfPred.2 measurable_snd, rfl⟩
  obtain ⟨C, hC, e⟩ := h A hA
  exact ⟨C, hC, e.symm⟩

theorem compact_stab (n : ℕ) : IsCompact (closure (points (stab n))) :=
  (stab_stable n).2.isCompact_closure

/-- A record in any sigma-algebra which knows the values and the event. -/
theorem measurable_crec {m : MeasurableSpace Marked} {D : Window} {s : S10.Wall → Window}
    {N : Marked → PlaneField} {E : Marked → Window}
    (h : ∀ φ : PlaneTest, Measurable fun y => seen D (s y.2) (N y) φ)
    (hb : MeasurableSet (below D E)) : Measurable (crec D s N E) := by
  have h1 : Measurable fun y : Marked => y ∈ below D E := measurableSet_setOfPred.1 hb
  exact Measurable.prodMk (measurable_pi_iff.2 fun i => h i) h1

/-- A reading with the wall frozen. -/
theorem measurable_frozen {m : MeasurableSpace Marked} {D : Window} {f : Marked → PlaneTest → ℝ}
    (hf : ∀ φ, Measurable fun y => f y φ) {G : S10.Wall × (PlaneTest → ℝ) → Fld D}
    (hG : Measurable G) (V : S10.Wall) : Measurable fun y => G (V, f y) :=
  hG.comp (measurable_const.prodMk (measurable_pi_iff.2 hf))

/-- The Borel form of the mean. -/
def mn (t : Side) (D : Window) (N : Marked → PlaneField) (G : S10.Wall × (PlaneTest → ℝ) → Fld D)
    (y : Marked) : Fld D := G (y.2, seen D (sw t y.2) (N y))

theorem measurable_mn (t : Side) {D : Window} {N : Marked → PlaneField} (hN : Measurable N)
    {G : S10.Wall × (PlaneTest → ℝ) → Fld D} (hG : Measurable G) : Measurable (mn t D N G) :=
  hG.comp (measurable_snd.prodMk
    (measurable_pi_iff.2 fun φ => measurable_seen D (measurable_sw t) hN φ))

/-- The bounded difference of the two characters at one test of a block. -/
def dif (t : Side) (D : Window) (N : Marked → PlaneField) (G : S10.Wall × (PlaneTest → ℝ) → Fld D)
    {l : List Disc} (h : (block l : Set ℂ) ⊆ points D) (p : BT l) (y : Marked) : ℂ :=
  cis (N y (pl p)) - chr (mn t D N G y (inB h p)) (greenCov (points D) (pl p) (pl p))

theorem measurable_dif (t : Side) {D : Window} {N : Marked → PlaneField} (hN : Measurable N)
    {G : S10.Wall × (PlaneTest → ℝ) → Fld D} (hG : Measurable G) {l : List Disc}
    (h : (block l : Set ℂ) ⊆ points D) (p : BT l) : Measurable (dif t D N G h p) :=
  (continuous_cis.measurable.comp ((measurable_distOn_apply (pl p)).comp hN)).sub
    (measurable_chr ((measurable_distOn_apply (inB h p)).comp (measurable_mn t hN hG))
      measurable_const)

end CriticalFK.P1307
