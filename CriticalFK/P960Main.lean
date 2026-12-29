import CriticalFK.P960Numbers
import CriticalFK.P960Mix
import CriticalFK.P800Plan

/-! P960: the conditional law of the detached fillings given the word and all root numbers. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P960
open I01 S48 P798

variable (k : ℕ) (w : P657.Window)

/-- Everything which the root shows, for given numbers and a given seed of the signs. -/
def shown (D : S08.Filling) (z : Numbers) (u : Seeds) : P800.Observation × P800.Fillings :=
  glue k (sourceSlot k w z) (targetSlot k w z) z
    (P800.routeReadout D (sourceSlot k w z) (targetSlot k w z) u)

theorem slots_measurable : Measurable (fun z => (sourceSlot k w z,targetSlot k w z)) :=
  (sourceSlot_measurable k w).prodMk
    ((measurable_of_countable (fun p : ℕ × ℕ => (p.1 + p.2) % k)).comp
      ((firstSlot_measurable k w).prodMk (sourceSlot_measurable k w)))

theorem shown_measurable (D : S08.Filling) :
    Measurable (fun p : (ℕ → ℝ) × Numbers => shown k w D p.2 (back p.1)) := by
  let f : (ℕ → ℝ) × Numbers → ℕ × ℕ → P800.Observation × P800.Fillings := fun p c =>
    glue k c.1 c.2 p.2 (P800.routeReadout D c.1 c.2 (back p.1))
  have hf (c : ℕ × ℕ) : Measurable (fun p => f p c) := by
    have h1 : Measurable (fun p : (ℕ → ℝ) × Numbers => P800.routeReadout D c.1 c.2 (back p.1)) :=
      (P800.routeReadout_measurable D c.1 c.2).comp (back_measurable.comp measurable_fst)
    exact (glue_measurable k c.1 c.2).comp (measurable_snd.prodMk h1)
  let g : (ℕ → ℝ) × Numbers → ℕ × ℕ := fun p => (sourceSlot k w p.2,targetSlot k w p.2)
  have hg : Measurable g := (slots_measurable k w).comp measurable_snd
  exact P800.measurable_varying (f := f) hf (g := g) hg

theorem shown_lane (D : S08.Filling) (z : Numbers) (u : Seeds) :
    shown k w D z u = shown k w D z (back (lane u)) := by
  unfold shown
  rw [← routeReadout_lane]

variable {k w}

theorem section_measurable (D : S08.Filling) {A : Set (P800.Observation × P800.Fillings)}
    (hA : MeasurableSet A) : Measurable (fun z => seedsLaw {u | shown k w D z u ∈ A}) := by
  have h : MeasurableSet {p : Seeds × Numbers | shown k w D p.2 (back (lane p.1)) ∈ A} :=
    ((shown_measurable k w D).comp
      ((lane_measurable.comp measurable_fst).prodMk measurable_snd)) hA
  have he : (fun z => seedsLaw {u | shown k w D z u ∈ A}) =
      fun z => seedsLaw {u | shown k w D z (back (lane u)) ∈ A} := by
    funext z
    congr 1
    ext u
    change shown k w D z u ∈ A ↔ shown k w D z (back (lane u)) ∈ A
    rw [← shown_lane]
  rw [he]
  exact measurable_measure_prodMk_right h

/-- One disk: integrate over the root numbers with fresh signs. -/
theorem fibre (hk : 2 ≤ k) (hw : P657.ValidWindow k w) (D : S03.Disk k)
    {A : Set (P800.Observation × P800.Fillings)} (hA : MeasurableSet A) :
    seedsLaw {u | (P800.observation w (⟨k,D⟩,u),P657.fillings w (⟨k,D⟩,u)) ∈ A} =
      ∫⁻ z, seedsLaw {u | shown k w ⟨k,D⟩ z u ∈ A} ∂numbersLaw := by
  obtain ⟨J,hJ,-⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨k,D⟩ (by change 0 < k; omega)).1
  have hr (u : Seeds) : rootNumbers (⟨k,D⟩,u) = P657.numbersAt J.interior.key u := by
    simp only [rootNumbers,hJ]; rfl
  have hg : ∀ᵐ u ∂seedsLaw, GoodNumbers k w (P657.numbersAt J.interior.key u) := by
    have h := good_ae hk hw
    rw [numbersLaw,← P657.numbersAt_law J.interior.key] at h
    exact ae_of_ae_map (P657.numbersAt_measurable _).aemeasurable h
  have he : {u | (P800.observation w (⟨k,D⟩,u),P657.fillings w (⟨k,D⟩,u)) ∈ A} =ᵐ[seedsLaw]
      {u | shown k w ⟨k,D⟩ (P657.numbersAt J.interior.key u) (back (lane u)) ∈ A} := by
    filter_upwards [hg] with u hu
    have h := root_eq_glue ⟨k,D⟩ (by change 0 < k; omega) u w (by rw [hr]; exact hu.2.1)
    rw [hr] at h
    apply propext
    change _ ∈ A ↔ _ ∈ A
    rw [← shown_lane,h]
    rfl
  rw [measure_congr he]
  refine (fresh_signs J.interior.key ((shown_measurable k w ⟨k,D⟩) hA)).trans ?_
  refine lintegral_congr fun z => ?_
  congr 1
  ext u
  change shown k w ⟨k,D⟩ z (back (lane u)) ∈ A ↔ shown k w ⟨k,D⟩ z u ∈ A
  rw [← shown_lane]

variable (k w)

/-- The law of the observation, before it is recognized as such. -/
def mixed : Measure P800.Observation := numbersLaw.bind fun z =>
  cell (P800.canonicalSplit k (sourceSlot k w z) (targetSlot k w z)) z

theorem mixed_measurable : Measurable fun z =>
    cell (P800.canonicalSplit k (sourceSlot k w z) (targetSlot k w z)) z := by
  let f : Numbers → ℕ × ℕ → Measure P800.Observation := fun z c =>
    cell (P800.canonicalSplit k c.1 c.2) z
  let g : Numbers → ℕ × ℕ := fun z => (sourceSlot k w z,targetSlot k w z)
  exact P800.measurable_varying (f := f) (fun _ => cell_measurable _) (g := g)
    (slots_measurable k w)

variable {k w}

theorem targetSlot_spec {z : Numbers} (h : GoodNumbers k w z) :
    sourceSlot k w z < k ∧ targetSlot k w z < k ∧ sourceSlot k w z ≠ targetSlot k w z := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨h1,Nat.mod_lt _ (by omega),?_⟩
  unfold targetSlot
  generalize firstSlot k w z = a at *
  generalize sourceSlot k w z = b at *
  rcases lt_or_ge (a+b) k with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]; omega

theorem joint_law (h : P800.PhysicalRouteLaw) (hk : 2 ≤ k) (hw : P657.ValidWindow k w) :
    (fanLaw k).map (fun x => (P800.observation w x,P657.fillings w x)) =
      (mixed k w).bind (P800.markedKernel Prod.fst) := by
  have hf := (P800.observation_measurable w).prodMk (P800.fillings_measurable w)
  have hkm := P800.markedKernel_measurable (R := P800.Observation) (word := Prod.fst) measurable_fst
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hf hA,fanLaw,Measure.prod_apply (hf hA),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.bind_apply hA hkm.aemeasurable,mixed,
    Measure.lintegral_bind (f := fun q => P800.markedKernel Prod.fst q A)
      (mixed_measurable k w).aemeasurable
      ((Measure.measurable_coe hA).comp hkm).aemeasurable]
  calc
    _ = ∫⁻ D, ∫⁻ z, seedsLaw {u | shown k w ⟨k,D⟩ z u ∈ A} ∂numbersLaw ∂S03.criticalDisk k :=
      lintegral_congr fun D => fibre hk hw D hA
    _ = ∫⁻ z, ∫⁻ D, seedsLaw {u | shown k w ⟨k,D⟩ z u ∈ A} ∂S03.criticalDisk k ∂numbersLaw := by
      apply lintegral_lintegral_swap
      exact (measurable_from_prod_countable_right fun D =>
        section_measurable ⟨k,D⟩ hA).aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [good_ae hk hw] with z hz
      obtain ⟨h1,h2,h3⟩ := targetSlot_spec hz
      exact route_mix h hk h1 h2 h3 z hA

/-- **P800.Gap2.** Given the word and all root numbers, the detached fillings are independent
Boltzmann disks. -/
theorem Gap2_of : CriticalFK.P800.Gap2 := by
  intro h k hk w hw
  have hl := factor (joint_law h hk hw)
  rw [Measure.map_map measurable_fst
    ((P800.observation_measurable w).prodMk (P800.fillings_measurable w))] at hl
  exact hl

end CriticalFK.P960

#print axioms CriticalFK.P960.Gap2_of
