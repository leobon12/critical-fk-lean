import CriticalFK.P842Plan
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-! P958: almost every seed family lies in [0,1) and visits every slot infinitely often. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P958
open I01 S48 P657 P842

/-- The part of [0,1) which `cyclicSlot p` sends to `i`. -/
def cell (p i : ℕ) : Set ℝ := Ico ((i : ℝ) / p) (((i : ℝ) + 1) / p)

theorem cell_measurable (p i : ℕ) : MeasurableSet (cell p i) := measurableSet_Ico

theorem slot_of_cell {p : ℕ} (i : Fin p) {r : ℝ} (h : r ∈ cell p i) :
    cyclicSlot p r = some i := by
  have hp : 0 < p := i.pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ((i : ℕ) : ℝ) ≤ r * p := (div_le_iff₀ hp').1 h.1
  have h2 : r * p < ((i : ℕ) : ℝ) + 1 := (lt_div_iff₀ hp').1 h.2
  have hf : ⌊r * p⌋₊ = i :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h1)).2 ⟨h1,h2⟩
  simp only [cyclicSlot, dite_eq_left hp, hf, Nat.mod_eq_of_lt i.isLt]

theorem cell_mass {p : ℕ} (i : Fin p) : seedLaw (cell p i) ≠ 0 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast i.pos
  have hs : cell p i ⊆ Ico 0 1 := by
    apply Ico_subset_Ico (by positivity)
    rw [div_le_one hp']
    exact_mod_cast i.isLt
  rw [seedLaw, Measure.restrict_apply (cell_measurable p i), inter_eq_left.2 hs, cell,
    Real.volume_Ico]
  have h : 0 < ((i : ℕ) + 1 : ℝ) / p - ((i : ℕ) : ℝ) / p := by
    rw [← sub_div]
    simpa using hp'
  exact (ENNReal.ofReal_pos.2 h).ne'

theorem coordinate_range (q : SeedKey) : ∀ᵐ u ∂seedsLaw, u q ∈ Ico (0 : ℝ) 1 := by
  have := P659.seed_probability
  have h : ∀ᵐ r ∂seedLaw, r ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  rw [← Measure.infinitePi_map_eval (fun _ : SeedKey => seedLaw) q] at h
  exact ae_of_ae_map (measurable_pi_apply q).aemeasurable h

theorem coordinates_indep (key : List ℕ) :
    iIndepFun (fun (j : ℕ) (u : Seeds) => u (2,key,j)) seedsLaw := by
  have := P659.seed_probability
  have h : iIndepFun (fun (q : SeedKey) (u : Seeds) => u q) seedsLaw :=
    iIndepFun_infinitePi (P := fun _ : SeedKey => seedLaw) (X := fun _ r => r)
      fun _ => measurable_id
  exact h.precomp (g := fun j : ℕ => ((2,key,j) : SeedKey)) fun a b hab => by
    simpa using hab

theorem slot_often (key : List ℕ) (p : ℕ) (i : Fin p) :
    ∀ᵐ u ∂seedsLaw, {j | cyclicSlot p (targetSeed u key j) = some i}.Infinite := by
  have := P659.seed_probability
  have := P657.seeds_probability
  let s : ℕ → Set Seeds := fun j => (fun u => u (2,key,j)) ⁻¹' cell p i
  have hm : ∀ j, MeasurableSet (s j) := fun j => measurable_pi_apply _ (cell_measurable p i)
  have hi : iIndepSet s seedsLaw := (iIndepSet_iff_meas_biInter hm).2 fun t =>
    (coordinates_indep key).meas_biInter fun j _ => ⟨_,cell_measurable p i,rfl⟩
  have hv : ∀ j, seedsLaw (s j) = seedLaw (cell p i) := fun j => by
    have h := Measure.infinitePi_map_eval (fun _ : SeedKey => seedLaw) (2,key,j)
    have hq : Measurable fun u : Seeds => u (2,key,j) := measurable_pi_apply (2,key,j)
    exact (Measure.map_apply hq (cell_measurable p i)).symm.trans
      (congrArg (fun μ : Measure ℝ => μ (cell p i)) h)
  have ht : ∑' j, seedsLaw (s j) = ∞ := by
    simp only [hv]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (cell_mass i)
  have hl := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).2
    (measure_limsup_eq_one hm hi ht)
  filter_upwards [hl] with u hu
  exact (Nat.frequently_atTop_iff_infinite.1 (mem_limsup_iff_frequently_mem.1 hu)).mono
    fun j hj => slot_of_cell i hj

theorem Gap4_of : CriticalFK.P842.Gap4 := by
  have hd : ∀ᵐ u ∂seedsLaw, DenseSeeds u :=
    ae_all_iff.2 fun key => ae_all_iff.2 fun p => ae_all_iff.2 fun i => slot_often key p i
  exact hd.and (ae_all_iff.2 coordinate_range)

end CriticalFK.P958

#print axioms CriticalFK.P958.Gap4_of
