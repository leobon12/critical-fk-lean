import CriticalFK.P1882Read
import CriticalFK.P1825Aim
import CriticalFK.P954First

/-! P1882: the labels of the pool of a disk as a function of its own numbers; the probability that one of them is near a point, and
that the first N of them miss an interval. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1882
open I01 S03 S48 P1825
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

/-- The place of the slot of the number r on a rim of length p. -/
def spot (p : ℕ) (r : ℝ) : ℝ := ((P798.slot p r : ℕ) : ℝ) / p

theorem spot_measurable (p : ℕ) : Measurable (spot p) := by
  unfold spot P798.slot
  exact (measurable_from_top (f := fun n : ℕ => ((n % p : ℕ) : ℝ) / p)).comp (Nat.measurable_floor.comp (measurable_id.mul_const _))

theorem spot_near {p : ℕ} (hp : 0 < p) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : spot p r ≤ r ∧ r < spot p r + 1 / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h0 : 0 ≤ r * p := mul_nonneg hr.1 hp'.le
  have hl : ⌊r * p⌋₊ < p := (Nat.floor_lt h0).2 (by nlinarith [hr.2])
  have e : P798.slot p r = ⌊r * p⌋₊ := Nat.mod_eq_of_lt hl
  unfold spot
  rw [e, div_le_iff₀ hp', ← add_div, lt_div_iff₀ hp']
  exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩

/-- One label is near a given point with small probability. -/
theorem near_law {p : ℕ} (hp : 0 < p) (y ε : ℝ) : seedLaw {r | |spot p r - y| < ε} ≤ ENNReal.ofReal (2 * ε + 1 / p) := by
  have hm : MeasurableSet {r | |spot p r - y| < ε} := measurableSet_lt ((spot_measurable p).sub_const y).abs measurable_const
  rw [seedLaw, Measure.restrict_apply hm]
  refine (measure_mono (t := Icc (y - ε) (y + ε + 1 / p)) ?_).trans (le_of_eq ?_)
  · rintro r ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := spot_near hp h2
    obtain ⟨b1, b2⟩ := abs_lt.1 (show |spot p r - y| < ε from h1)
    exact ⟨by linarith, by linarith⟩
  · rw [Real.volume_Icc]; congr 1; ring

/-- One label misses an interval with probability away from one. -/
theorem miss_law {p : ℕ} (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (h : 1 / (p : ℝ) ≤ (b - a) / 2) :
    seedLaw {r | spot p r ∉ Icc a b} ≤ ENNReal.ofReal (1 - (b - a) / 2) := by
  have hm : MeasurableSet {r | spot p r ∈ Icc a b} := (spot_measurable p) measurableSet_Icc
  have h1 : ENNReal.ofReal ((b - a) / 2) ≤ seedLaw {r | spot p r ∈ Icc a b} := by
    rw [seedLaw, Measure.restrict_apply hm]
    refine le_trans (le_of_eq ?_) (measure_mono (s := Ico (a + (b - a) / 2) b) fun r hr => ?_)
    · rw [Real.volume_Ico]; congr 1; ring
    · have h2 : r ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨a1, a2⟩ := spot_near hp h2
      exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, h2⟩
  have e : {r | spot p r ∉ Icc a b} = {r | spot p r ∈ Icc a b}ᶜ := rfl
  rw [e, prob_compl_eq_one_sub hm, ENNReal.ofReal_sub _ (by linarith), ENNReal.ofReal_one]
  exact tsub_le_tsub_left h1 _

/-- The labels of the pool of a filling with numbers v. -/
def fillLabels (C : S08.Filling) (v : Seeds) (j : ℕ) : ℝ :=
  match joinedDisk C.2 with
  | none => 0
  | some J => spot C.1 (v (2, J.interior.key, j))

theorem fill_measurable (C : S08.Filling) (j : ℕ) : Measurable fun v => fillLabels C v j := by
  unfold fillLabels
  cases joinedDisk C.2 with
  | none => exact measurable_const
  | some J => exact (spot_measurable _).comp (measurable_pi_apply _)

theorem coord_law (a : SeedKey) {S : Set ℝ} (hS : MeasurableSet S) : seedsLaw {v | v a ∈ S} = seedLaw S := by
  have := Measure.infinitePi_map_eval (fun _ : SeedKey => seedLaw) a
  rw [← this, Measure.map_apply (measurable_pi_apply a) hS]; rfl

theorem fill_near (C : S08.Filling) (hC : 0 < C.1) (j : ℕ) (y ε : ℝ) :
    seedsLaw {v | |fillLabels C v j - y| < ε} ≤ ENNReal.ofReal (2 * ε + 1 / C.1) := by
  obtain ⟨J, hJ, -⟩ := P1342.joined_exists _ hC C.2
  have e : {v : Seeds | |fillLabels C v j - y| < ε} = {v | v (2, J.interior.key, j) ∈ {r | |spot C.1 r - y| < ε}} := by
    ext v; simp only [mem_ofPred_eq, fillLabels, hJ]
  rw [e, coord_law _ (measurableSet_lt ((spot_measurable _).sub_const y).abs measurable_const)]
  exact near_law hC y ε

theorem fill_miss (C : S08.Filling) (hC : 0 < C.1) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (h : 1 / (C.1 : ℝ) ≤ (b - a) / 2) (N : ℕ) :
    seedsLaw {v | ∀ j < N, fillLabels C v j ∉ Icc a b} ≤ ENNReal.ofReal (1 - (b - a) / 2) ^ N := by
  obtain ⟨J, hJ, -⟩ := P1342.joined_exists _ hC C.2
  let f : ℕ ↪ SeedKey := ⟨fun j => (2, J.interior.key, j), fun i j h => congrArg (fun q : SeedKey => q.2.2) h⟩
  have hm : MeasurableSet {r | spot C.1 r ∉ Icc a b} := ((spot_measurable _) measurableSet_Icc).compl
  have e : {v : Seeds | ∀ j < N, fillLabels C v j ∉ Icc a b} =
      Set.pi ((Finset.range N).map f : Finset SeedKey) fun _ => {r | spot C.1 r ∉ Icc a b} := by
    ext v
    simp only [mem_ofPred_eq, fillLabels, hJ, Set.mem_pi, Finset.mem_coe, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro h _ ⟨j, hj, rfl⟩; exact h j hj
    · exact fun h j hj => h _ ⟨j, hj, rfl⟩
  rw [e, seedsLaw, Measure.infinitePi_pi _ fun _ _ => hm, Finset.prod_const, Finset.card_map, Finset.card_range]
  exact pow_le_pow_left' (miss_law hC ha hb hab h) N

/-- **The labels of the pool in the map** are these. -/
theorem pool_fill {k : ℕ} (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)} (hD : P659.Located D) (hi : Function.Injective D.dart)
    {J : JoinedDisk D.filling.1 D.filling.2} (hJ : joinedDisk D.filling.2 = some J) (j : ℕ) :
    poolLabels x D j = .inr (fillLabels D.filling (localizedDiskSeeds x D J) j) := by
  have hp : 0 < D.filling.1 := P1118.joined_pos hJ
  have hl : J.interior.boundary.length = D.filling.1 := P656.boundary_length _
  have hn := P656.boundary_nodup J.interior (P1118.joined_injective J)
  set v := localizedDiskSeeds x D J with hv
  have hlt : P798.slot D.filling.1 (v (2, J.interior.key, j)) < J.interior.boundary.length := by rw [hl]; exact Nat.mod_lt _ hp
  have e : (diskQueryCaller J v (diskEntryQuery (windowsCode []))).targetAt (J.sample, v) j =
      some (J.interior.boundary[P798.slot D.filling.1 (v (2, J.interior.key, j))]'hlt) := by
    unfold FanCaller.targetAt diskQueryCaller cyclicSlot targetSeed
    dsimp only
    simp only [hl, hp, dite_true, Option.bind_eq_bind, Option.bind_some]
    exact List.getElem?_eq_getElem hlt
  have h := (query_rel x hD hi hJ (diskEntryQuery (windowsCode [])) 1 1).2 j
  rw [← hv, e, Option.map_some, hn.idxOf_getElem] at h
  refine (labels_place x _ 0 1 1 j).trans ((congrArg (place D.filling.1) h.symm).trans ?_)
  unfold place fillLabels spot
  simp only [hJ]

end CriticalFK.P1882
