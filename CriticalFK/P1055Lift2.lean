import CriticalFK.P1055Lift
import CriticalFK.P615Shift

/-! P1055, part 3: the lift of a cut (areas, inside, labels). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 P615 P889 P1009 P603

/-- The area of the outside is at least the area of the surface there. -/
theorem outside_le {y : Core} {L : Loop} {q : ℂ} {O : Rim} {I : Core} (H : LoopHole pWin (pt 1) y.1 y.2 L q O I) :
    S41.area 2 y.1 (outside pWin L) ≤ rimArea O := by
  obtain ⟨a, ha, -, -, -, hA⟩ := H.outer
  let S : ℕ → Set ℂ := fun n => if ‖O.1‖ ≤ radius n then a '' ring (radius n) else ∅
  have St : ∀ {n}, ‖O.1‖ ≤ radius n → S n = a '' ring (radius n) := fun h => ite_eq_left h
  have Sf : ∀ {n}, ¬ ‖O.1‖ ≤ radius n → S n = ∅ := fun h => ite_eq_right h
  have hS : outside pWin L = ⋃ n, S n := by
    rw [← ha.image]
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn hu.1
      have h0 : (0 : ℝ) < r := (norm_nonneg _).trans_lt h1
      obtain ⟨n, hn⟩ := radius_surj r (by exact_mod_cast h0.le) (by exact_mod_cast h2.trans hu.2)
      refine mem_iUnion.2 ⟨n, ?_⟩
      rw [St (by rw [hn]; exact h1.le), hn]
      exact mem_image_of_mem a ⟨h2, hu.2⟩
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.1 h
      by_cases hr : ‖O.1‖ ≤ radius n
      · rw [St hr] at hn
        obtain ⟨u, hu, rfl⟩ := hn
        exact ⟨u, ⟨hr.trans_lt hu.1, hu.2⟩, rfl⟩
      · rw [Sf hr] at hn; exact hn.elim
  have hd : Directed (· ⊆ ·) S := by
    have key : ∀ m n, radius m ≤ radius n → ‖O.1‖ ≤ radius m → S n ⊆ S m := fun m n h hm => by
      rw [St hm, St (hm.trans h)]
      exact image_mono fun u hu => ⟨h.trans_lt hu.1, hu.2⟩
    intro m n
    by_cases hm : ‖O.1‖ ≤ radius m
    · by_cases hn : ‖O.1‖ ≤ radius n
      · rcases le_total (radius m) (radius n) with h | h
        · exact ⟨m, subset_rfl, key m n h hm⟩
        · exact ⟨n, key n m h hn, subset_rfl⟩
      · exact ⟨m, subset_rfl, (Sf hn).trans_subset (empty_subset _)⟩
    · exact ⟨n, (Sf hm).trans_subset (empty_subset _), subset_rfl⟩
  rw [hS, hd.measure_iUnion]
  refine iSup_mono fun n => ?_
  by_cases hr : ‖O.1‖ ≤ radius n
  · rw [St hr, ite_eq_left hr]
    have h1 := congrArg (fun μ => μ univ) (hA n hr)
    have hm := area_aemeas (radius_mem n).2 (O.2.1 n) (ha.cont.mono (union_subset_union_left _ fun u hu => ⟨hr.trans_lt hu.1, hu.2⟩))
    simp only [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, Measure.restrict_apply_univ, preimage_univ] at h1
    exact h1.symm.le
  · rw [Sf hr, measure_empty]; exact zero_le

theorem le_outside {y : Core} {L : Loop} {q : ℂ} {O : Rim} {I : Core} (H : LoopHole pWin (pt 1) y.1 y.2 L q O I) :
    rimArea O ≤ S41.area 2 y.1 (outside pWin L) := by
  obtain ⟨a, ha, -, -, -, hA⟩ := H.outer
  refine iSup_le fun n => ?_
  by_cases hr : ‖O.1‖ ≤ radius n
  · rw [ite_eq_left hr]
    have h1 := congrArg (fun μ => μ univ) (hA n hr)
    have hm := area_aemeas (radius_mem n).2 (O.2.1 n) (ha.cont.mono (union_subset_union_left _ fun u hu => ⟨hr.trans_lt hu.1, hu.2⟩))
    simp only [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, Measure.restrict_apply_univ, preimage_univ] at h1
    refine h1.le.trans (measure_mono ?_)
    rw [← ha.image]
    exact image_mono fun u hu => ⟨hr.trans_lt hu.1, hu.2⟩
  · rw [ite_eq_right hr]; exact zero_le

variable {y z : Core} {f : ℂ → ℂ} {e : Occurrence z.2 ↪ Occurrence y.2}

theorem Part.outside (P : Part y z f e) (j : Occurrence z.2) : f '' outside pWin (occurrenceLoop j) ⊆ outside pWin (occurrenceLoop (e j)) := by
  rintro _ ⟨u, ⟨hu, ho⟩, rfl⟩
  have hD : u ∈ D := by
    rw [P615.points_ringWin] at hu; exact mem_ball_zero_iff.2 hu.2
  refine ⟨P.map.conf.maps hu, ?_⟩
  by_contra hn
  have hou : pt u ∉ (occurrenceLoop j).trace := fun h => connectedComponentIn_subset _ _ ho h
  have h1 : f u ∉ flat (occurrenceLoop (e j)).trace := by
    rw [flat_trace_image (P.loops j)]
    rintro ⟨w, hw, hwu⟩
    exact hou (P.map.inj (flat_trace_disk (P.small.2 j) hw) hD hwu ▸ hw)
  have h2 : f u ∈ flat (loopInterior (occurrenceLoop (e j))) := fun h => h.elim h1 hn
  rw [← P.full j] at h2
  obtain ⟨w, hw, hwu⟩ := h2
  rw [P.map.inj (full_inside_disk (P.small.1.1 j) (P.small.2 j) hw) hD hwu] at hw
  exact hw (Or.inr ho)

theorem outside_open (L : Loop) : IsOpen (S49.outside pWin L) := by
  refine IsOpen.inter ?_ ((P170.trace_isClosed _).isOpen_compl.connectedComponentIn.preimage OnePoint.continuous_coe)
  exact pWin.isOpen

/-- **The lift of a cut.** -/
theorem Part.lift (P : Part y z f e)
    (hh : ∀ L u, (∃ i : Occurrence y.2, occurrenceLoop i = L) → (y.2, L) ∈ aroundAt 0 → u ∈ flat L.trace → ∃ O I, Hole 0 y L u O I)
    {L : Loop} {q : ℂ} {O : Rim} {I : Core} (H : Hole 0 z L q O I) :
    ∃ j, occurrenceLoop j = L ∧ ∃ O₁, Hole 0 y (occurrenceLoop (e j)) (f q) O₁ I ∧ rimArea O ≤ rimArea O₁ ∧
      ∀ t z₁, AtLabel L q I t z₁ → AtLabel (occurrenceLoop (e j)) (f q) I t (f z₁) := by
  have hq := H.mem
  obtain ⟨⟨j, rfl⟩, ⟨h0, hd⟩, H⟩ := H
  refine ⟨j, rfl, ?_⟩
  have h01 := (P.zero_iff j).2 h0
  have hq1 : f q ∈ flat (occurrenceLoop (e j)).trace := by rw [flat_trace_image (P.loops j)]; exact mem_image_of_mem f hq
  obtain ⟨O₁, I₁, H₁⟩ := hh _ _ ⟨e j, rfl⟩ ⟨h01, (P.depth j).trans hd⟩ hq1
  have hin := punctured_interior_image P.map (P.small.1.1 j) (P.small.2 j) (P.full j)
  have hsub := punctured_trace (P.small.2 j) h0
  have hc : ∀ {b}, RingChart 0 (inside (occurrenceLoop j)) (flat (occurrenceLoop j).trace) q b →
      RingChart 0 (inside (occurrenceLoop (e j))) (flat (occurrenceLoop (e j)).trace) (f q) (f ∘ b) := fun hb =>
    ringChart_comp P.map.conf (P.small.1.1 j) hsub hin (P.loops j) hb
  have hI : I₁ = I := by
    obtain ⟨b, hb, hf, hl, -⟩ := H.inner
    obtain ⟨b₁, hb₁, hf₁, hl₁, -⟩ := H₁.2.2.inner
    have he : EqOn (f ∘ b) b₁ (ring 0 ∪ S04.boundaryCircle) := P612.inner_chart_unique H₁.2.2.simple H₁.pole h01 (hc hb) hb₁
    have hbc : Conf b pWin pWin := P626.ringChart_conf hb (P626.disk_inside_subset (P.small.1.1 j) hsub)
    refine Prod.ext ?_ ?_
    · rw [hf₁, hf, P.field, chg_comp 2 P.map.conf hbc]
      have he' : EqOn b₁ (f ∘ b) (points pWin) := fun u hu => (he (Or.inl (by rwa [P615.points_ringWin] at hu))).symm
      exact S03S2.chg_congr' 2 he' y.1
    · have h1 := P612.loopsBy_transport hl (P.matching j)
      refine P612.loopsBy_unique (P612.atInfinity_injOn (hb₁.inj.mono subset_union_left)) hl₁ (P612.loopsBy_congr ?_ h1)
      rintro _ ⟨u, hu, rfl⟩
      exact congrArg pt (he (Or.inl hu))
  subst hI
  refine ⟨O₁, H₁, ?_, fun t z₁ ⟨b, hb, hz⟩ => ⟨f ∘ b, hc hb, by rw [hz]; rfl⟩⟩
  refine (le_outside H).trans (le_trans ?_ (outside_le H₁.2.2))
  rw [P.field, P291.area_two, P291.area_two, (P291.ag_chart P.map.conf P.good).2 (S49.outside pWin (occurrenceLoop j)) inter_subset_left (outside_open _).measurableSet]
  exact measure_mono (P.outside j)

end CriticalFK.P1055
#print axioms CriticalFK.P1055.Part.lift
