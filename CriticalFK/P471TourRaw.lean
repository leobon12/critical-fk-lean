import CriticalFK.P471TourInterior
import CriticalFK.P471LoopRegion

/-! Tours yield positive raw cuts without additional loop-law hypotheses. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

theorem image_region_closed {U V C : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hd : DifferentiableOn ℂ f U)
    (hb : BijOn f U V) (hC : IsOpen C) (hsub : C ⊆ U)
    (hk : IsCompact (closure C)) (hc : ContinuousOn f (closure C))
    (hi : InjOn f (closure C)) :
    IsOpen (f '' C) ∧ closure (f '' C) = f '' closure C ∧
      frontier (f '' C) = f '' frontier C := by
  have ho := image_region_open hU hV hd hb hC hsub
  have hk' := hk.image_of_continuousOn hc
  have hcl : closure (f '' C) = f '' closure C :=
    (closure_minimal (image_mono subset_closure) hk'.isClosed).antisymm hc.image_closure
  refine ⟨ho, hcl, ?_⟩
  rw [frontier, frontier, hC.interior_eq, ho.interior_eq, hcl]
  simpa only [inter_eq_right.mpr subset_closure] using (hi.image_sdiff (t := C)).symm

theorem filling_closed_half (h : HField) (n : ℕ) :
    closure (filling h n) ⊆ {z : ℂ | 0 ≤ z.im} :=
  closure_minimal (fun z hz => (show 0 < z.im from filling_inside h n hz).le)
    (isClosed_le continuous_const Complex.continuous_im)

theorem tour_raw_cut_of_trunk {h : HField} {g : Geometry}
    (H : IsTour h g) (hc : Continuous g.trunk)
    {d : MarkedD} (hd : P112.Marks d)
    {j : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) :
    ∃ i ch, rawCut 2 d g i = some ch ∧ ch.time = b ∧ ch.positive = true := by
  obtain ⟨n, hn, T⟩ := H.tours j a b hj
  have hg := H.fine.gen
  have hdiff : DifferentiableOn ℂ (P114.Ma d) IGBlueprint.H :=
    fun z hz => (P114.ma_diff hd (le_of_lt hz)).differentiableWithinAt
  obtain ⟨hopen, hcl, hfr⟩ := image_region_closed QuantumZipper.isOpen_H isOpen_ball
    hdiff (P114.ma_bij hd) (filling_open h n) (filling_inside h n)
    (filling_compact H T)
    (fun z hz => (P114.ma_diff hd (filling_closed_half h n hz)).continuousAt.continuousWithinAt)
    ((P114.ma_inj hd).mono (filling_closed_half h n))
  have htrace : parentTrace d g = P114.Ma d ∘ g.full := funext (P114.ma_trace hd hg.tame)
  apply raw_of_loop_region hd hg hopen
    ((filling_connected h n).image _ (hdiff.continuousOn.mono (filling_inside h n)))
    ((filling_nonempty hn).image _) ?_ ?_ T.lt ?_ ?_ ⟨j, a, b, hj, rfl⟩
  · exact image_subset_iff.2 fun z hz => (P114.ma_bij hd).mapsTo (filling_inside h n hz)
  · rw [hcl]
    rintro ⟨z, hz, he⟩
    have hh := P110.mo_ne hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)
      (filling_closed_half h n hz)
    rw [P101.mid_sq hd.1 hd.2.1] at hh
    exact hh he
  · intro t ht
    rw [htrace]
    rintro ⟨z, hz, he⟩
    exact full_off_until_tour H hc T t ht
      ((P114.ma_inj hd (show 0 < z.im from filling_inside h n hz).le (H.full.2 t) he) ▸ hz)
  · rw [hfr]
    change P114.Ma d '' ring h n = _
    rw [← T.onto, image_image, htrace]
    rfl

#print axioms tour_raw_cut_of_trunk
end CriticalFK.P471
