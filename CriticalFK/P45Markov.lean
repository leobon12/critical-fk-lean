import CriticalFK.P41Measurability
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31 MoT.S04L1

lemma integral_stop_incr (t : ℝ≥0) {F : MoT.HalfPath × MoT.HalfPath → ℝ}
    (hF : Measurable F)
    (hi : Integrable (fun w => F (stopPath t w, incr t w)) brownLaw) :
    (∫ w, F (stopPath t w, incr t w) ∂brownLaw) =
      ∫ w, ∫ w', F (stopPath t w, w') ∂brownLaw ∂brownLaw := by
  have hm := (measurable_stopPath t).prodMk (measurable_incr t)
  have hp : Integrable F ((brownLaw.map (stopPath t)).prod brownLaw) := by
    rw [← map_stop_incr]
    exact (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).mpr hi
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable, map_stop_incr,
    integral_prod _ hp, integral_map (measurable_stopPath t).aemeasurable
      hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]

lemma rho_stop {δ a u R s : ℝ} (w : MoT.HalfPath) (hs : s ≤ u) :
    brownRho δ a R (stopPath (u-a).toNNReal w) s = brownRho δ a R w s := by
  simp only [brownRho, stopPath, ContinuousMap.coe_mk,
    min_eq_left (Real.toNNReal_mono (sub_le_sub_right hs a))]

lemma rho_restart {δ a u R s : ℝ} (w : MoT.HalfPath)
    (hau : a ≤ u) (hus : u ≤ s) :
    brownRho δ u (brownRho δ a R w u) (incr (u-a).toNNReal w) s =
      brownRho δ a R w s := by
  have he : (u-a).toNNReal + (s-u).toNNReal = (s-a).toNNReal := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, Real.toNNReal_of_nonneg (sub_nonneg.mpr hau),
      Real.toNNReal_of_nonneg (sub_nonneg.mpr hus),
      Real.toNNReal_of_nonneg (sub_nonneg.mpr (hau.trans hus))]
    simp only [NNReal.coe_mk]
    ring
  simp only [brownRho, incr, ContinuousMap.coe_mk, he]
  ring

lemma alive_stop {δ a u T R : ℝ} (hTu : T ≤ u) (w : MoT.HalfPath) :
    stopPath (u-a).toNNReal w ∈ brownAlive δ a T R ↔ w ∈ brownAlive δ a T R := by
  unfold brownAlive
  simp only [mem_setOf_eq]
  constructor <;> intro h s hs
  · simpa only [rho_stop w (hs.2.trans hTu)] using h s hs
  · simpa only [rho_stop w (hs.2.trans hTu)] using h s hs

lemma good_stop {δ a u T R : ℝ} (hTu : T ≤ u) (w : MoT.HalfPath) :
    stopPath (u-a).toNNReal w ∈ brownGood δ a T R ↔ w ∈ brownGood δ a T R := by
  unfold brownGood
  simp only [mem_setOf_eq]
  constructor <;> intro h s hs
  · simpa only [rho_stop w (hs.2.trans hTu)] using h s hs
  · simpa only [rho_stop w (hs.2.trans hTu)] using h s hs

lemma bad_stop {δ a u v T R : ℝ} (hTu : T ≤ u) (w : MoT.HalfPath) :
    stopPath (u-a).toNNReal w ∈ brownBad δ a v T R ↔ w ∈ brownBad δ a v T R := by
  change (_ ∈ brownAlive δ a T R ∧ _) ↔ (_ ∈ brownAlive δ a T R ∧ _)
  rw [alive_stop hTu]
  apply and_congr_right'
  change (∃ s ∈ Icc v T, _) ↔ (∃ s ∈ Icc v T, _)
  apply exists_congr
  intro s
  by_cases hs : s ∈ Icc v T
  · simp only [hs, true_and, rho_stop w (hs.2.trans hTu)]
  · simp only [hs, false_and]

lemma alive_split {δ a u T R : ℝ} (hau : a ≤ u) (huT : u ≤ T) (w : MoT.HalfPath) :
    w ∈ brownAlive δ a T R ↔ w ∈ brownAlive δ a u R ∧
      incr (u-a).toNNReal w ∈ brownAlive δ u T (brownRho δ a R w u) := by
  constructor
  · intro h
    refine ⟨P41.alive_mono huT h, fun s hs => ?_⟩
    rw [rho_restart w hau hs.1]
    exact h s ⟨hau.trans hs.1, hs.2⟩
  · rintro ⟨h, h'⟩ s hs
    rcases le_total s u with hsu | hus
    · exact h s ⟨hs.1, hsu⟩
    · simpa only [rho_restart w hau hus] using h' s ⟨hus, hs.2⟩

lemma good_split {δ a u T R : ℝ} (hau : a ≤ u) (huT : u ≤ T) (w : MoT.HalfPath) :
    w ∈ brownGood δ a T R ↔ w ∈ brownGood δ a u R ∧
      incr (u-a).toNNReal w ∈ brownGood δ u T (brownRho δ a R w u) := by
  constructor
  · intro h
    refine ⟨P41.good_mono huT h, fun s hs => ?_⟩
    rw [rho_restart w hau hs.1]
    exact h s ⟨hau.trans hs.1, hs.2⟩
  · rintro ⟨h, h'⟩ s hs
    rcases le_total s u with hsu | hus
    · exact h s ⟨hs.1, hsu⟩
    · simpa only [rho_restart w hau hus] using h' s ⟨hus, hs.2⟩

lemma measurableSet_joint_alive (δ a T : ℝ) :
    MeasurableSet {p : ℝ × MoT.HalfPath | p.2 ∈ brownAlive δ a T p.1} := by
  by_cases h : a ≤ T
  · have hm : Measurable (fun p : ℝ × MoT.HalfPath => lin 1 δ p.1 (-p.2)) :=
      (measurable_lin 1 δ).comp (measurable_fst.prodMk measurable_snd.neg)
    convert hm (MoT.S04L1.measurableSet_alive (T-a).toNNReal) using 1
    ext p
    change p.2 ∈ brownAlive δ a T p.1 ↔ _
    rw [P41.alive_eq_preimage h]
    rfl
  · have he : {p : ℝ × MoT.HalfPath | p.2 ∈ brownAlive δ a T p.1} = univ := by
      ext p
      simp [brownAlive, Icc_eq_empty_of_lt (lt_of_not_ge h)]
    rw [he]
    exact MeasurableSet.univ

lemma setIntegral_restart {δ a u R : ℝ} {A : Set MoT.HalfPath}
    (hA : MeasurableSet A)
    (hstop : ∀ w, stopPath (u-a).toNNReal w ∈ A ↔ w ∈ A)
    {G : ℝ × MoT.HalfPath → ℝ} (hG : Measurable G)
    (hi : Integrable (A.indicator (fun w => G (brownRho δ a R w u,
      incr (u-a).toNNReal w))) brownLaw) :
    (∫ w in A, G (brownRho δ a R w u, incr (u-a).toNNReal w) ∂brownLaw) =
      ∫ w in A, ∫ w', G (brownRho δ a R w u, w') ∂brownLaw ∂brownLaw := by
  let F : MoT.HalfPath × MoT.HalfPath → ℝ :=
    (Prod.fst ⁻¹' A).indicator (fun p => G (brownRho δ a R p.1 u, p.2))
  have hF : Measurable F :=
    (hG.comp (((P41.measurable_rho δ a R u).comp measurable_fst).prodMk
      measurable_snd)).indicator (measurable_fst hA)
  have he : ∀ w w', F (stopPath (u-a).toNNReal w, w') =
      A.indicator (fun w => G (brownRho δ a R w u, w')) w := by
    intro w w'
    by_cases hw : w ∈ A
    · simp [F, indicator_of_mem hw, hstop w, hw, rho_stop w le_rfl]
    · simp [F, hstop w, hw]
  have hd : (fun w => F (stopPath (u-a).toNNReal w, incr (u-a).toNNReal w)) =
      A.indicator (fun w => G (brownRho δ a R w u, incr (u-a).toNNReal w)) := by
    funext w
    rw [he]
    by_cases hw : w ∈ A <;> simp [hw]
  have hh := integral_stop_incr (u-a).toNNReal hF (hd ▸ hi)
  rw [hd, integral_indicator hA] at hh
  rw [hh, ← integral_indicator hA]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    simp only [he]
    by_cases hw : w ∈ A <;> simp [hw]

lemma prob_restart {δ a u R : ℝ} {A : Set MoT.HalfPath}
    (hA : MeasurableSet A)
    (hstop : ∀ w, stopPath (u-a).toNNReal w ∈ A ↔ w ∈ A)
    {B : Set (ℝ × MoT.HalfPath)} (hB : MeasurableSet B) :
    (brownLaw (A ∩ {w | (brownRho δ a R w u, incr (u-a).toNNReal w) ∈ B})).toReal =
      ∫ w in A, (brownLaw {w' | (brownRho δ a R w u, w') ∈ B}).toReal ∂brownLaw := by
  let f := fun w => (brownRho δ a R w u, incr (u-a).toNNReal w)
  have hm : Measurable f := (P41.measurable_rho δ a R u).prodMk (measurable_incr (u-a).toNNReal)
  have hE : MeasurableSet {w | (brownRho δ a R w u, incr (u-a).toNNReal w) ∈ B} := hm hB
  have he : A.indicator (fun w => B.indicator (1 : ℝ × MoT.HalfPath → ℝ)
      (brownRho δ a R w u, incr (u-a).toNNReal w)) = (A ∩ f ⁻¹' B).indicator 1 := by
    funext w
    by_cases h : w ∈ A <;> by_cases h' : f w ∈ B <;> simp [h, h', f] at *
  have hh := setIntegral_restart (δ := δ) (a := a) (u := u) (R := R) hA hstop
    (measurable_one.indicator hB) (by
      rw [he]
      exact (integrable_const (1 : ℝ)).indicator (hA.inter hE))
  rw [← integral_indicator hA, he, integral_indicator_one (hA.inter (hm hB))] at hh
  refine hh.trans (setIntegral_congr_fun hA fun w _ => ?_)
  have hsec : MeasurableSet {w' : MoT.HalfPath | (brownRho δ a R w u, w') ∈ B} :=
    measurable_prodMk_left hB
  exact integral_indicator_one hsec

end CriticalFK.P45
