import CriticalFK.P465Same
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N42_1FinOrder
import IGBlueprint.Lib.N35_3FinRebMrk

/-! P465, the full path determines the exploration, 2: force, clock, trunk; `geometry_determined`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44

variable {h h' : HField} {g g' : S05.Geometry} {n m : ℕ} {a b a' b' s t : ℝ≥0}

/-! ## The direction of a loop -/

/-- Two lifts of the angle have the same total change. -/
theorem lift_change {f : ℝ≥0 → ℂ} {φ ψ : ℝ≥0 → ℝ} {z : ℂ} (hab : a ≤ b) (h1 : ContinuousOn φ (Icc a b))
    (h2 : ContinuousOn ψ (Icc a b)) (e1 : ∀ t ∈ Icc a b, f t ≠ z ∧ f t - z = ‖f t - z‖ * cis (φ t))
    (e2 : ∀ t ∈ Icc a b, f t ≠ z ∧ f t - z = ‖f t - z‖ * cis (ψ t)) : φ b - φ a = ψ b - ψ a := by
  have hm : MapsTo Real.toNNReal (Icc (a : ℝ) b) (Icc a b) := fun t ht =>
    ⟨NNReal.le_toNNReal_of_coe_le ht.1, Real.toNNReal_le_iff_le_coe.2 ht.2⟩
  have hc : ContinuousOn (fun t : ℝ => φ t.toNNReal - ψ t.toNNReal) (Icc (a : ℝ) b) :=
    (h1.comp continuous_real_toNNReal.continuousOn hm).sub (h2.comp continuous_real_toNNReal.continuousOn hm)
  have key : ∀ t ∈ Icc a b, cis (φ t - ψ t) = 1 := by
    intro t ht
    have hn : ((‖f t - z‖ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]; exact sub_ne_zero.2 (e1 t ht).1
    have h : cis (φ t) = cis (ψ t) := mul_left_cancel₀ hn ((e1 t ht).2.symm.trans (e2 t ht).2)
    unfold cis at h ⊢
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have hab' : (a : ℝ) ≤ b := hab
  have h := IGBlueprint.Lib.N35_3.Reb.const_of_cis isPreconnected_Icc hc
    (fun x hx => key _ (hm hx)) (x := (a : ℝ)) (y := (b : ℝ)) ⟨le_rfl, hab'⟩ ⟨hab', le_rfl⟩
  simp only [Real.toNNReal_coe] at h
  linarith

theorem Nice.filling_eq (H : Nice h) (hn : Met h n) (T : Tours h g n a b) (hc : Continuous g.full) :
    filling h n = InteractingSLE.WangWu.jordanIn (ring h n) ∧ (filling h n).Nonempty := by
  have ho : IsOpen (filling h n) := open_half (TopologicalSpace.Opens.isOpen _) (subset_closure.trans (H.inside n hn.1))
  have hcon := (H.conn n hn.1).image _ (toHalf_cont.mono (subset_closure.trans (H.inside n hn.1)))
  have hJ : LQGMetric.JordanMap.IsJordanCurve (ring h n) := by
    rw [← T.onto]; exact P212.tour_jordan hc ⟨T.lt, T.closed, T.once⟩
  refine ⟨Lib.N79_1RulNul.eq_inside hJ ho hcon.isPreconnected hcon.nonempty (H.clos hn.1).2
    (closure_eq_self_union_frontier _) fun z hz h => h.2 (by rwa [ho.interior_eq]), hcon.nonempty⟩

theorem force_eq (H : Nice h) (G : IsTour h g) (H' : Nice h') (G' : IsTour h' g') (ef : g.full = g'.full) :
    g.force = g'.force := by
  have ee := exc_eq H G H' G' ef
  have ed := driver_eq G G' ef
  funext t
  by_cases ht : InTour g t
  · obtain ⟨j, a, b, hj, hI⟩ := ht
    obtain ⟨n, hn, T⟩ := G.tours j a b hj
    obtain ⟨m, hm, T'⟩ := G'.tours j a b (ee ▸ hj)
    have er : ring h n = ring h' m := by rw [← T.onto, ← T'.onto, ef]
    have eF : filling h n = filling h' m := by
      rw [(H.filling_eq hn T G.full.1).1, (H'.filling_eq hm T' G'.full.1).1, er]
    obtain ⟨z, hz⟩ := (H.filling_eq hn T G.full.1).2
    obtain ⟨φ, h1, h2, h3⟩ := T.winds z hz
    obtain ⟨ψ, k1, k2, k3⟩ := T'.winds z (eF ▸ hz)
    rw [← ef] at k2
    have e := lift_change T.lt.le h1 k1 h2 k2
    rw [h3, k3] at e
    have e' : (turn h n : ℝ) = turn h' m := mul_left_cancel₀ Real.two_pi_pos.ne' e
    rw [T.gap t (Ioo_subset_Icc_self hI), T'.gap t (Ioo_subset_Icc_self hI), ed, e']
  · rw [(G.off t ht).2, (G'.off t fun k => ht ((inTour_congr ee t).2 k)).2, ed]

/-! ## The clock -/

/-- Each value of the clock is taken outside the open tours. -/
theorem clock_onto (H : Nice h) (G : IsTour h g) (u : ℝ≥0) : ∃ t, ¬ InTour g t ∧ g.clock t = u := by
  obtain ⟨T, hT⟩ := (G.clock.2.2.2.eventually (eventually_ge_atTop u)).exists
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ T) G.clock.1.continuousOn
    (show u ∈ Icc (g.clock 0) (g.clock T) from ⟨by rw [G.clock.2.2.1]; exact zero_le, hT⟩)
  by_cases hI : InTour g t
  · obtain ⟨j, a, b, hj, hI⟩ := hI
    obtain ⟨n, hn, T⟩ := G.tours j a b hj
    refine ⟨a, start_off H G ⟨j, hj⟩, ?_⟩
    rw [T.still a ⟨le_rfl, T.lt.le⟩, ← T.still t (Ioo_subset_Icc_self hI), ht]
  · exact ⟨t, hI, ht⟩

theorem Nice.pt_trunk (H : Nice h) (u : ℝ≥0) : pt (trunkAt h u) = (line h).run ((u : ℝ) / (1 + u)) := by
  have hu : (0 : ℝ) ≤ u := u.2
  have h1 : (u : ℝ) / (1 + u) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h0 : 0 ≤ (u : ℝ) / (1 + u) := by positivity
  have hne : (line h).run ((u : ℝ) / (1 + u)) ≠ pole := by
    rw [← H.fin]
    intro e
    exact h1.ne (H.simple ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ e)
  unfold trunkAt
  induction hx : (line h).run ((u : ℝ) / (1 + u)) using OnePoint.rec with
  | infty => exact absurd hx hne
  | coe x => rfl

/-- The time of the curve as a time in `[0,∞)`. -/
def inv (r : ℝ) : ℝ≥0 := (r / (1 - r)).toNNReal

theorem inv_spec {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ((inv r : ℝ≥0) : ℝ) / (1 + inv r) = r := by
  have h2 : 0 < 1 - r := by linarith
  rw [inv, Real.coe_toNNReal _ (div_nonneg h0 h2.le)]
  field_simp
  ring

theorem inv_mono {r s : ℝ} (h1 : s < 1) (hrs : r ≤ s) : inv r ≤ inv s := by
  refine Real.toNNReal_le_toNNReal ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Two trunks which differ by an increasing change of time are equal.** -/
theorem trunk_unique (H : Nice h) (H' : Nice h') {φ : ℝ≥0 → ℝ≥0} (hm : Monotone φ) (hs : Function.Surjective φ)
    (e : ∀ u, trunkAt h u = trunkAt h' (φ u)) : trunkAt h = trunkAt h' ∧ φ = id := by
  have hφc : Continuous φ := hm.continuous_of_surjective hs
  have hφ0 : φ 0 = 0 := by
    obtain ⟨u, hu⟩ := hs 0
    exact le_antisymm ((hm (zero_le : 0 ≤ u)).trans hu.le) zero_le
  let ψ : ℝ → ℝ := fun r => if r < 1 then (φ (inv r) : ℝ) / (1 + φ (inv r)) else 1
  have mon : Monotone fun u : ℝ≥0 => (u : ℝ) / (1 + u) := by
    intro u v huv
    have h1 : (0 : ℝ) ≤ u := u.2
    have h2 : (u : ℝ) ≤ v := huv
    show (u : ℝ) / (1 + u) ≤ v / (1 + v)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have rng : ∀ u : ℝ≥0, (u : ℝ) / (1 + u) ∈ Ico (0 : ℝ) 1 := fun u => by
    have hu : (0 : ℝ) ≤ u := u.2
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hmap : ∀ r ∈ unitInterval, ψ r ∈ unitInterval := by
    intro r hr
    by_cases h1 : r < 1
    · simp only [ψ, h1, ite_true]; exact Ico_subset_Icc_self (rng _)
    · simp only [ψ, h1, ite_false]; exact ⟨zero_le_one, le_rfl⟩
  have hmon : MonotoneOn ψ unitInterval := by
    intro r hr s hs' hrs
    by_cases h1 : s < 1
    · simp only [ψ, h1, hrs.trans_lt h1, ite_true]
      exact mon (hm (inv_mono h1 hrs))
    · have : ψ s = 1 := by simp only [ψ, h1, ite_false]
      rw [this]; exact (hmap r hr).2
  have h0 : ψ 0 = 0 := by simp [ψ, inv, hφ0]
  have h1 : ψ 1 = 1 := by simp [ψ]
  have onto : ψ '' unitInterval = unitInterval := by
    refine subset_antisymm (image_subset_iff.2 hmap) fun r hr => ?_
    rcases hr.2.lt_or_eq with k | k
    · obtain ⟨u, hu⟩ := hs (inv r)
      refine ⟨(u : ℝ) / (1 + u), Ico_subset_Icc_self (rng u), ?_⟩
      have e1 : inv ((u : ℝ) / (1 + u)) = u := by
        have hu : (0 : ℝ) ≤ u := u.2
        refine NNReal.coe_injective ?_
        rw [inv, Real.coe_toNNReal _ (div_nonneg (rng u).1 (sub_nonneg.2 (rng u).2.le))]
        have : (1 : ℝ) + u ≠ 0 := by linarith
        field_simp
        ring
      simp only [ψ, (rng u).2, ite_true, e1, hu]
      exact inv_spec hr.1 k
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1.trans k.symm⟩
  have hc : ContinuousOn ψ unitInterval := by
    let Ψ : unitInterval → unitInterval := fun r => ⟨ψ r, hmap r r.2⟩
    have k1 : Monotone Ψ := fun r s hrs => hmon r.2 s.2 hrs
    have k2 : Function.Surjective Ψ := fun r => by
      obtain ⟨x, hx, e⟩ := onto.symm.subset r.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (k1.continuous_of_surjective k2)
  have key : ∀ r ∈ unitInterval, (line h).run r = (line h').run (ψ r) := by
    intro r hr
    rcases hr.2.lt_or_eq with k | k
    · have e1 := H.pt_trunk (inv r)
      have e2 := H'.pt_trunk (φ (inv r))
      rw [inv_spec hr.1 k] at e1
      simp only [ψ, k, ite_true]
      rw [← e1, ← e2, e]
    · subst k
      rw [h1]; exact H.fin.trans H'.fin.symm
  have key' : (line h).run = (line h').run ∘ ψ := by
    funext r
    have ep : ∀ c : Curve, c.run r = c.run (projIcc (0 : ℝ) 1 zero_le_one r) := fun c => by
      rw [Lib.N17_2Window.run_eq, Lib.N17_2Window.run_eq c (projIcc (0 : ℝ) 1 zero_le_one r), projIcc_val]
    have eψ : ψ (projIcc (0 : ℝ) 1 zero_le_one r) = ψ r := by
      rcases le_or_gt r 0 with k | k
      · rw [projIcc_of_le_left _ k]
        have : inv r = 0 := Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg k (by linarith))
        simp only [ψ, this, hφ0, show r < 1 by linarith, ite_true]
        simpa [ψ] using h0
      · rcases le_or_gt 1 r with k' | k'
        · rw [projIcc_of_right_le _ k']
          simp only [ψ, not_lt.2 k', ite_false]; simp
        · rw [projIcc_of_mem _ ⟨k.le, k'.le⟩]
    rw [ep, key _ (projIcc (0 : ℝ) 1 zero_le_one r).2, eψ]; rfl
  have el : line h = line h' := by
    rw [← Lib.N42_1Fin.ofFun_run (line h), ← Lib.N42_1Fin.ofFun_run (line h'),
      ← Lib.StrongMarkov.ofFun_comp' (Lib.N17_2Window.continuous_run (line h')).continuousOn hmap hc hmon h0 h1]
    rw [key']
  have et : trunkAt h = trunkAt h' := by funext u; unfold trunkAt; rw [el]
  exact ⟨et, funext fun u => H'.inj ((e u).symm.trans (by rw [et]; rfl))⟩

/-- **The full path determines the exploration.** -/
theorem geometry_determined (H : Nice h) (G : IsTour h g) (H' : Nice h') (G' : IsTour h' g') (ef : g.full = g'.full) :
    g = g' := by
  have ee := exc_eq H G H' G' ef
  have ed := driver_eq G G' ef
  have eF := force_eq H G H' G' ef
  choose T hT1 hT2 using clock_onto H G
  have off' : ∀ t, ¬ InTour g t → ¬ InTour g' t := fun t ht k => ht ((inTour_congr ee t).2 k)
  have eq1 : ∀ t, ¬ InTour g t → trunkAt h (g.clock t) = trunkAt h' (g'.clock t) := fun t ht => by
    have e1 := (G.off t ht).1
    have e2 := (G'.off t (off' t ht)).1
    rw [G.trunk] at e1
    rw [G'.trunk] at e2
    rw [← e1, ← e2, ef]
  obtain ⟨et, eid⟩ := trunk_unique H H' (φ := fun u => g'.clock (T u))
    (fun u v huv => by
      rcases huv.lt_or_eq with k | k
      · refine G'.clock.2.1 (le_of_not_gt fun hlt => ?_)
        have := G.clock.2.1 hlt.le
        rw [hT2, hT2] at this
        exact absurd k (not_lt.2 this)
      · subst k; exact le_rfl)
    (fun v => by
      obtain ⟨t, h1, h2⟩ := clock_onto H' G' v
      have h1' : ¬ InTour g t := fun k => h1 ((inTour_congr ee t).1 k)
      refine ⟨g.clock t, H'.inj ?_⟩
      show trunkAt h' (g'.clock (T (g.clock t))) = _
      rw [← eq1 _ (hT1 _), hT2, eq1 t h1', h2])
    (fun u => by rw [← eq1 _ (hT1 u), hT2])
  have c1 : ∀ t, ¬ InTour g t → g.clock t = g'.clock t := fun t ht => H.inj ((eq1 t ht).trans (by rw [et]))
  have ec : g.clock = g'.clock := by
    funext t
    by_cases ht : InTour g t
    · obtain ⟨j, a, b, hj, hI⟩ := ht
      obtain ⟨n, hn, T⟩ := G.tours j a b hj
      obtain ⟨m, hm, T'⟩ := G'.tours j a b (ee ▸ hj)
      rw [T.still t (Ioo_subset_Icc_self hI), T'.still t (Ioo_subset_Icc_self hI), ← T.still a ⟨le_rfl, T.lt.le⟩,
        ← T'.still a ⟨le_rfl, T.lt.le⟩]
      exact c1 a (start_off H G ⟨j, hj⟩)
    · exact c1 t ht
  have etr : g.trunk = g'.trunk := funext fun u => by rw [G.trunk, G'.trunk, et]
  have eco : g.complete = g'.complete := funext fun u => by rw [G.complete, G'.complete, ec]
  cases g; cases g'; simp_all

end CriticalFK.P465
