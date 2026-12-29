import CriticalFK.P504CodeLaw
import CriticalFK.P503DiskEncoding
import CriticalFK.F14StoppedMoments

/-! The decoded fillings: every code is decoded to its own disk, and independent codes
give independent critical disks. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P504
open I01 F14 S19

/-- The occurrences of a filling record as a list. -/
def entries (z : FillingState) : List S08.Filling :=
  List.ofFn fun i : Fin z.1.length => (⟨z.1[i], z.2 i⟩ : S08.Filling)

theorem entries_fst (z : FillingState) : (entries z).map Sigma.fst = z.1 := by
  rw [entries, List.map_ofFn]
  exact List.ofFn_getElem

theorem entries_injective : Function.Injective entries := by
  rintro ⟨qs, z⟩ ⟨qs', z'⟩ h
  have h1 := congrArg (List.map Sigma.fst) h
  rw [entries_fst, entries_fst] at h1
  dsimp only at h1
  subst h1
  have h2 := List.ofFn_injective h
  congr 1
  funext i
  exact eq_of_heq (Sigma.mk.inj (congrFun h2 i)).2

theorem decoded_spec (ds : List DiskCode) (h : ∀ d ∈ ds, d.WellFormed) :
    List.Forall₂ Represents ds (entries (decodedFillings ds)) := by
  have hx : ∃ z : FillingState, z.1.length = ds.length ∧
      ∀ i : Fin z.1.length, ∃ d, ds[i.val]? = some d ∧ Represents d ⟨_, z.2 i⟩ := by
    have h1 : ∀ i : Fin (ds.map DiskCode.perimeter).length,
        ∃ D : S03.Disk (ds.map DiskCode.perimeter)[i], ∃ d, ds[i.val]? = some d ∧
          Represents d ⟨(ds.map DiskCode.perimeter)[i], D⟩ := by
      intro i
      have hi : i.val < ds.length := by simpa using i.isLt
      obtain ⟨⟨n, D⟩, hD⟩ := P503.represents_exists ds[i.val] (h _ (List.getElem_mem hi))
      have hp : (ds.map DiskCode.perimeter)[i] = n := by
        rw [← show ds[i.val].perimeter = n from P503.represents_perimeter hD]
        simp
      rw [hp]
      exact ⟨D, _, List.getElem?_eq_getElem hi, hD⟩
    choose z hz using h1
    exact ⟨⟨ds.map DiskCode.perimeter, z⟩, by simp, hz⟩
  rw [decodedFillings, dite_eq_left hx]
  obtain ⟨h1, h2⟩ := hx.choose_spec
  generalize hx.choose = z at h1 h2
  rw [List.forall₂_iff_get]
  refine ⟨by simp [entries, h1], fun i hi hi' => ?_⟩
  obtain ⟨d, hd, hr⟩ := h2 ⟨i, by omega⟩
  rw [List.getElem?_eq_getElem hi] at hd
  cases Option.some.inj hd
  simpa [entries] using hr

theorem forall_unique : ∀ {ds : List DiskCode} {xs ys : List S08.Filling},
    List.Forall₂ Represents ds xs → List.Forall₂ Represents ds ys → xs = ys
  | [], _, _, .nil, .nil => rfl
  | _ :: _, _, _, .cons h t, .cons h' t' => by
    rw [P503.represents_unique _ h h', forall_unique t t']

theorem decoded_iff (ds : List DiskCode) (h : ∀ d ∈ ds, d.WellFormed) (z : FillingState) :
    decodedFillings ds = z ↔ List.Forall₂ Represents ds (entries z) :=
  ⟨fun hz => hz ▸ decoded_spec ds h,
    fun hz => entries_injective (forall_unique (decoded_spec ds h) hz)⟩

theorem forall_perimeter {ds : List DiskCode} {xs : List S08.Filling}
    (h : List.Forall₂ Represents ds xs) : xs.map Sigma.fst = ds.map DiskCode.perimeter := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, ih, P503.represents_perimeter h]

theorem forall_volume {ds : List DiskCode} {xs : List S08.Filling}
    (h : List.Forall₂ Represents ds xs) :
    (xs.map fun x => S03.diskVolume x.2).sum = (ds.map DiskCode.volume).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, List.sum_cons, ih, (P503.represents_stats _ h).1]

theorem decoded_perimeters (ds : List DiskCode) (h : ∀ d ∈ ds, d.WellFormed) :
    (decodedFillings ds).1 = ds.map DiskCode.perimeter := by
  rw [← entries_fst, forall_perimeter (decoded_spec ds h)]

theorem decoded_volume (ds : List DiskCode) (h : ∀ d ∈ ds, d.WellFormed) :
    fillingVolume (decodedFillings ds) = (ds.map DiskCode.volume).sum := by
  rw [← forall_volume (decoded_spec ds h), entries, List.map_ofFn, List.sum_ofFn]
  rfl

/-! ### Laws -/

theorem codeLaw_event (p : ℕ) (A : Set DiskCode) :
    codeLaw p A = ∑' d, diskMass p d * if d ∈ A then 1 else 0 := by
  rw [codeLaw, Measure.sum_apply _ (MeasurableSet.of_discrete)]
  refine tsum_congr fun d => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator_apply]
  rfl

/-- Every event which is read from the code. -/
theorem code_event (p : ℕ) (A : Set DiskCode) :
    diskLaw p {x | diskCode x.1 x.2 ∈ A} = ∑' d, diskMass p d * if d ∈ A then 1 else 0 := by
  rw [← codeLaw_event, ← code_law P503.DiskEncoding_of,
    Measure.map_apply (code_measurable P503.DiskEncoding_of p) MeasurableSet.of_discrete]
  rfl

theorem represents_mass (F : S08.Filling) :
    ∑' d, diskMass F.1 d * (if Represents d F then 1 else 0) = S03.criticalDisk F.1 {F.2} := by
  obtain ⟨p, D⟩ := F
  have h1 := code_event p {d | Represents d ⟨p, D⟩}
  have h2 : {x : S03.Disk p × (ℕ → Bool) | diskCode x.1 x.2 ∈ {d | Represents d ⟨p, D⟩}} =
      {D} ×ˢ univ := by
    ext x
    have hx := (P503.DiskEncoding_of.1 p x.1 x.2).2.1
    simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
    exact ⟨fun h => eq_of_heq (Sigma.mk.inj (P503.represents_unique _ hx h)).2, fun h => h ▸ hx⟩
  rw [h2, diskLaw, Measure.prod_prod, measure_univ, mul_one] at h1
  exact h1.symm

def pieceMass (F : S08.Filling) (d : DiskCode) : ℝ≥0∞ :=
  diskMass F.1 d * if Represents d F then 1 else 0

theorem pieces_weight (xs : List S08.Filling) (ds : List DiskCode) :
    tupleWeight pieceMass xs ds = tupleWeight diskMass (xs.map Sigma.fst) ds *
      if List.Forall₂ Represents ds xs then 1 else 0 := by
  induction xs generalizing ds with
  | nil => cases ds <;> simp [tupleWeight]
  | cons x xs ih =>
    cases ds with
    | nil => simp [tupleWeight]
    | cons d ds =>
      simp only [tupleWeight, List.map_cons, ih, pieceMass, List.forall₂_cons]
      by_cases h1 : Represents d x <;> by_cases h2 : List.Forall₂ Represents ds xs <;>
        simp [h1, h2]

theorem tuple_wf {qs : List ℕ} {ds : List DiskCode} (h : tupleWeight diskMass qs ds ≠ 0) :
    ∀ d ∈ ds, d.WellFormed := by
  induction qs generalizing ds with
  | nil => cases ds <;> simp_all [tupleWeight]
  | cons q qs ih =>
    cases ds with
    | nil => simp
    | cons d ds =>
      rw [tupleWeight] at h
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact (diskMass_ne_zero (left_ne_zero_of_mul h)).1
      · exact ih (right_ne_zero_of_mul h) e he

theorem tuple_perimeters {qs : List ℕ} {ds : List DiskCode} (h : tupleWeight diskMass qs ds ≠ 0) :
    ds.map DiskCode.perimeter = qs := by
  induction qs generalizing ds with
  | nil => cases ds <;> simp_all [tupleWeight]
  | cons q qs ih =>
    cases ds with
    | nil => simp [tupleWeight] at h
    | cons d ds =>
      rw [tupleWeight] at h
      rw [List.map_cons, ih (right_ne_zero_of_mul h),
        (diskMass_ne_zero (left_ne_zero_of_mul h)).2]

/-- Independent codes are decoded to one prescribed list of disks with the product mass. -/
theorem decoded_atom (qs : List ℕ) (z : skeletonFillings qs) :
    ∑' ds, tupleWeight diskMass qs ds * (if decodedFillings ds = ⟨qs, z⟩ then 1 else 0) =
      ∏ i, S03.criticalDisk qs[i] {z i} := by
  have h1 : ∀ ds, tupleWeight diskMass qs ds *
      (if decodedFillings ds = ⟨qs, z⟩ then 1 else 0) =
        tupleWeight pieceMass (entries ⟨qs, z⟩) ds := by
    intro ds
    rw [pieces_weight, entries_fst]
    by_cases h : tupleWeight diskMass qs ds = 0
    · simp [h]
    · simp only [decoded_iff ds (tuple_wf h)]
  rw [tsum_congr h1, tsum_tupleWeight, entries, List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => represents_mass _

theorem fresh_event (qs : List ℕ) (A : Set (skeletonFillings qs)) :
    freshFillings qs A = ∑' z, (∏ i, S03.criticalDisk qs[i] {z i}) * if z ∈ A then 1 else 0 := by
  have : ∀ i : Fin qs.length, IsProbabilityMeasure (S03.criticalDisk qs[i]) :=
    fun i => P397.disk_probability _
  rw [← Measure.tsum_indicator_apply_singleton _ A (MeasurableSet.of_discrete)]
  refine tsum_congr fun z => ?_
  rw [Set.indicator_apply, freshFillings, Measure.pi_singleton]
  split_ifs <;> simp

/-- The decoded fillings of independent codes are independent critical disks. -/
theorem decoded_law (qs : List ℕ) {C : Set FillingState} (hC : MeasurableSet C) :
    ∑' ds, tupleWeight diskMass qs ds * (if decodedFillings ds ∈ C then 1 else 0) =
      freshFillingState qs C := by
  have hm : Measurable (Sigma.mk qs : skeletonFillings qs → FillingState) :=
    measurable_of_countable _
  rw [freshFillingState, Measure.map_apply hm hC, fresh_event]
  simp only [← decoded_atom, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ds => ?_
  by_cases h : tupleWeight diskMass qs ds = 0
  · simp [h]
  have hp : (decodedFillings ds).1 = qs :=
    (decoded_perimeters ds (tuple_wf h)).trans (tuple_perimeters h)
  obtain ⟨z, hz⟩ : ∃ z, decodedFillings ds = ⟨qs, z⟩ := by
    generalize decodedFillings ds = y at hp
    obtain ⟨q, y⟩ := y
    dsimp only at hp
    subst hp
    exact ⟨y, rfl⟩
  rw [tsum_eq_single z]
  · rw [hz, ite_eq_left rfl, mul_one]; rfl
  · intro y hy
    rw [hz, ite_eq_right, mul_zero, zero_mul]
    intro he
    exact hy (eq_of_heq (Sigma.mk.inj he).2).symm

end CriticalFK.P504
