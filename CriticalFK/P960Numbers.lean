import CriticalFK.P960Root
import Mathlib.Analysis.SpecificLimits.Basic

/-! P960: the root numbers almost surely hit an eligible slot, and they are independent of the signs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P960
open I01 S48 P798

instance : IsProbabilityMeasure seedLaw := P657.seed_probability
instance : IsProbabilityMeasure seedsLaw := P657.seeds_probability
instance : IsProbabilityMeasure numbersLaw := by unfold numbersLaw; infer_instance

/-- Independent copies hit a set of positive mass. -/
theorem ae_hit {B : Set ℝ} (hB : MeasurableSet B) (h0 : seedLaw B ≠ 0) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : ℕ => seedLaw), ∃ j, v j ∈ B := by
  rw [ae_iff]
  have hc : seedLaw Bᶜ < 1 := by
    rw [prob_compl_eq_one_sub hB]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
  have hle (n : ℕ) : Measure.infinitePi (fun _ : ℕ => seedLaw) {v | ¬ ∃ j, v j ∈ B} ≤
      seedLaw Bᶜ ^ n := by
    calc
      _ ≤ Measure.infinitePi (fun _ : ℕ => seedLaw)
          (((Finset.range n : Finset ℕ) : Set ℕ).pi fun _ => Bᶜ) :=
        measure_mono fun v (hv : ¬ ∃ j, v j ∈ B) i _ hi => hv ⟨i,hi⟩
      _ = _ := by
        rw [Measure.infinitePi_pi _ fun _ _ => hB.compl]
        simp
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) hle) bot_le

theorem slot_pos {k e : ℕ} (he : e < k) : seedLaw {r | slot k r = e} ≠ 0 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have he' : (e : ℝ) + 1 ≤ k := by exact_mod_cast he
  have hsub : Ico ((e : ℝ)/k) ((e+1)/k) ⊆ {r | slot k r = e} ∩ Ico 0 1 := by
    rintro r ⟨h1,h2⟩
    rw [div_le_iff₀ hk] at h1
    rw [lt_div_iff₀ hk] at h2
    have hf : ⌊r * k⌋₊ = e :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg e) h1)).2 ⟨h1,h2⟩
    refine ⟨?_,?_,?_⟩
    · change ⌊r * k⌋₊ % k = e
      rw [hf,Nat.mod_eq_of_lt he]
    · by_contra hr
      have := mul_neg_of_neg_of_pos (not_le.1 hr) hk
      have := Nat.cast_nonneg (α := ℝ) e
      linarith
    · by_contra hr
      have := mul_le_mul_of_nonneg_right (not_lt.1 hr) hk.le
      linarith
  have hm : MeasurableSet {r | slot k r = e} := slot_measurable k (measurableSet_singleton e)
  rw [seedLaw,Measure.restrict_apply hm]
  refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
  rw [Real.volume_Ico,ENNReal.ofReal_pos,← sub_div]
  exact div_pos (by linarith) hk

theorem good_ae {k : ℕ} (hk : 2 ≤ k) {w : P657.Window} (hw : P657.ValidWindow k w) :
    ∀ᵐ z ∂numbersLaw, GoodNumbers k w z := by
  obtain ⟨e,he,hek⟩ : ∃ e, Eligible k w e ∧ e < k := by
    cases w with
    | none => exact ⟨1,by simp only [Eligible,Option.getD_none]; omega,by omega⟩
    | some p =>
      have := hw p rfl
      exact ⟨max 1 p.1,by simp only [Eligible,Option.getD_some]; omega,by omega⟩
  have h : ∀ᵐ z ∂numbersLaw, ∃ j, z.2 j ∈ {r | slot k r = e} :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_hit (slot_measurable k (measurableSet_singleton e)) (slot_pos hek))
  filter_upwards [h] with z hz
  have hz' : ∃ j, Eligible k w (slot k (z.2 j)) := hz.imp fun j hj => by
    rw [show slot k (z.2 j) = e from hj]; exact he
  have hf : Eligible k w (firstSlot k w z) := by
    rw [firstSlot,dite_eq_left hz']
    exact Nat.find_spec hz'
  refine ⟨?_,hf.1,?_⟩
  · cases w with
    | none => exact Nat.mod_lt _ (by omega)
    | some p => exact (by omega : 0 < k)
  · rw [firstSlot,dite_eq_left hz']
    exact Nat.mod_lt _ (by omega)

/-- The sign coordinates. -/
def lane (u : Seeds) (i : ℕ) : ℝ := u (0,[],i)
def back (v : ℕ → ℝ) : Seeds := fun q => v q.2.2

theorem lane_measurable : Measurable lane := measurable_pi_iff.2 fun _ => measurable_pi_apply _
theorem back_measurable : Measurable back := measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem routeReadout_lane (D : S08.Filling) (s t : ℕ) (u : Seeds) :
    P800.routeReadout D s t u = P800.routeReadout D s t (back (lane u)) :=
  P800.routeReadout_congr D s t _ _ fun _ => rfl

/-- Rows of seed coordinates: the signs, the source, the target list, and unused ones. -/
def code (key : List ℕ) : ℕ × ℕ → SeedKey
  | (0,j) => (0,[],j)
  | (1,j) => (1,key,j)
  | (2,j) => (2,key,j)
  | (m+3,j) => (3,[m],j)

theorem code_injective (key : List ℕ) : Function.Injective (code key) := by
  rintro ⟨_ | _ | _ | a,i⟩ ⟨_ | _ | _ | b,j⟩ h <;> simp_all [code]

theorem numbers_lane_law (key : List ℕ) :
    seedsLaw.map (fun u => (lane u,P657.numbersAt key u)) =
      (Measure.infinitePi fun _ : ℕ => seedLaw).prod numbersLaw := by
  let γ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => seedLaw
  let rows : Seeds → ℕ → ℕ → ℝ := fun u i j => u (code key (i,j))
  have hrows : Measurable rows :=
    measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have h1 : seedsLaw.map rows = Measure.infinitePi fun _ : ℕ => γ := by
    have h2 : seedsLaw.map (fun u q => u (code key q)) =
        Measure.infinitePi fun _ : ℕ × ℕ => seedLaw :=
      P348.infinitePi_reindex seedLaw (code_injective key)
    have h3 : (Measure.infinitePi fun _ : ℕ × ℕ => seedLaw).map (MeasurableEquiv.curry ℕ ℕ ℝ) =
        Measure.infinitePi fun _ : ℕ => γ := Measure.infinitePi_map_curry fun _ _ => seedLaw
    have hq : Measurable (fun (u : Seeds) (q : ℕ × ℕ) => u (code key q)) :=
      measurable_pi_iff.2 fun _ => measurable_pi_apply _
    rw [← h3,← h2,Measure.map_map (MeasurableEquiv.measurable _) hq]
    rfl
  let g : (ℕ → ℕ → ℝ) → Numbers := fun r => (r 0 0,r 1)
  have hg : Measurable g :=
    ((measurable_pi_apply 0).comp (measurable_pi_apply 0)).prodMk (measurable_pi_apply 1)
  have hsplit : Measurable (fun r : ℕ → ℕ → ℝ => (r 0,fun n => r (n+1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  have hj : seedsLaw.map (fun u => (lane u,P657.numbersAt key u)) =
      γ.prod ((Measure.infinitePi fun _ : ℕ => γ).map g) := by
    have h4 := P348.infinitePi_head_tail γ
    have h5 := Measure.map_prod_map γ (Measure.infinitePi fun _ : ℕ => γ)
      (measurable_id (α := ℕ → ℝ)) hg
    rw [Measure.map_id] at h5
    rw [h5,← h4,← h1,Measure.map_map hsplit hrows,
      Measure.map_map (measurable_id.prodMap hg) (hsplit.comp hrows)]
    rfl
  have hs : seedsLaw.map (P657.numbersAt key) = (Measure.infinitePi fun _ : ℕ => γ).map g := by
    have : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => γ).map g) := ⟨by
      rw [Measure.map_apply hg .univ,preimage_univ]; exact measure_univ⟩
    have h6 := congrArg (Measure.map Prod.snd) hj
    rw [Measure.map_snd_prod,measure_univ,one_smul,
      Measure.map_map measurable_snd (lane_measurable.prodMk (P657.numbersAt_measurable key))] at h6
    exact h6
  rw [hj,← hs,P657.numbersAt_law]
  rfl

/-- Integrate over the numbers first; the signs stay fresh. -/
theorem fresh_signs (key : List ℕ) {B : Set ((ℕ → ℝ) × Numbers)} (hB : MeasurableSet B) :
    seedsLaw {u | (lane u,P657.numbersAt key u) ∈ B} =
      ∫⁻ z, seedsLaw {u | (lane u,z) ∈ B} ∂numbersLaw := by
  have hl : seedsLaw.map lane = Measure.infinitePi fun _ : ℕ => seedLaw := by
    refine P348.infinitePi_reindex seedLaw (e := fun i : ℕ => ((0,[],i) : SeedKey)) ?_
    intro i j h
    simpa using h
  have hm := lane_measurable.prodMk (P657.numbersAt_measurable key)
  change seedsLaw ((fun u => (lane u,P657.numbersAt key u)) ⁻¹' B) = _
  rw [← Measure.map_apply hm hB,numbers_lane_law,Measure.prod_apply_symm hB]
  refine lintegral_congr fun z => ?_
  rw [← hl,Measure.map_apply lane_measurable (measurable_prodMk_right hB)]
  rfl

end CriticalFK.P960

#print axioms CriticalFK.P960.good_ae
#print axioms CriticalFK.P960.fresh_signs
