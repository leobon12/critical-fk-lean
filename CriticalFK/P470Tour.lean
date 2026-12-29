import CriticalFK.P470Exc
import CriticalFK.P470Wind
import CriticalFK.P231LineScale
import CriticalFK.P114Born
import InteractingSLE.Spec.Restart.ClockTrace
import CriticalFK.P230Good
import CriticalFK.S44StatementsMap
import IGBlueprint.Lib.N11_4TfrDom

/-! P470, part 9: the loops of the exploration. At the end of a tour the inside of the loop is cut off, so there are positive cuts at
arbitrarily late times; and a positive cut keeps its side under a link, since the winding number is carried. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 S44
open P112 (Cht Marks)
open P100 (Fine2 Cuts)
open P106 (Gen drv dom)
open P114 (Ma)
open QuantumZipper (fwdHull fwdMapInv)

local notation "ℍₒ" => QuantumZipper.H

/-- The image of an open set with compact closure in the domain of an injective map. -/
theorem front_image {S O : Set ℂ} {F : ℂ → ℂ} (hS : IsOpen S) (hK : IsCompact (closure S)) (hSO : closure S ⊆ O)
    (hF : ContinuousOn F O) (hi : InjOn F O) :
    IsOpen (F '' S) ∧ closure (F '' S) = F '' closure S ∧ frontier (F '' S) = F '' frontier S := by
  have h1 : IsOpen (F '' S) := IGBlueprint.Lib.N11_4Tfr.isOpen_image hS (hF.mono (subset_closure.trans hSO)) (hi.mono (subset_closure.trans hSO))
  have h2 : closure (F '' S) = F '' closure S :=
    Subset.antisymm (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn (hF.mono hSO)).isClosed)
      (hF.mono hSO).image_closure
  refine ⟨h1, h2, ?_⟩
  rw [frontier, h2, h1.interior_eq, frontier, hS.interior_eq, (hi.mono hSO).image_sdiff_subset subset_closure]

theorem points_hWin' : (hWin : Set ℂ) = ℍₒ := by
  rfl

/-- The loops which the trunk meets, in the half-plane. -/
structure Lps (h : HField) : Prop where
  op : ∀ n, Met h n → IsOpen (filling h n) ∧ IsConnected (filling h n) ∧ IsCompact (closure (filling h n)) ∧ closure (filling h n) ⊆ ℍₒ
  disj : ∀ n m, Met h n → Met h m → n ≠ m → Disjoint (closure (filling h n)) (closure (filling h m))
  off : ∀ n, Met h n → ∀ u, trunkAt h u ∉ filling h n

theorem ae_lps (h1 : Q13_loops) (h2 : Q13_meet) : ∀ᵐ h ∂zeroLaw, Lps h := by
  have hc := P231.toHalf_conf
  have ho := P231.toHalf_onto
  have eD : (dWin : Set ℂ) = IGBlueprint.D := Metric.isOpen_ball.interior_eq
  have eH : (hWin : Set ℂ) = ℍₒ := P470.points_hWin'
  rw [eD, eH] at ho
  have hcD : ContinuousOn toHalf IGBlueprint.D := ho.1.continuousOn
  have hiD : InjOn toHalf IGBlueprint.D := ho.2.injOn
  filter_upwards [h1.2, h2] with h a b
  obtain ⟨v, a1, a2, -⟩ := a
  have key : ∀ n, S10.CellIndex dWin (loopLayer h) n → IsCompact (closure (points (S10.cell dWin (loopLayer h) n))) := fun n hn =>
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_ball.subset (a1 n hn).2.2)
  have key2 : ∀ n, S10.CellIndex dWin (loopLayer h) n → closure (filling h n) = toHalf '' closure (points (S10.cell dWin (loopLayer h) n)) :=
    fun n hn => (front_image (S10.cell dWin (loopLayer h) n).isOpen (key n hn) (a1 n hn).2.2 hcD hiD).2.1
  refine ⟨fun n hn => ⟨(front_image (S10.cell dWin (loopLayer h) n).isOpen (key n hn.1) (a1 n hn.1).2.2 hcD hiD).1, ?_, ?_, ?_⟩,
    fun n m hn hm hne => ?_, fun n hn => b.1 n hn.1⟩
  · exact (v.2.2.1 n hn.1).image _ (hcD.mono (subset_closure.trans (a1 n hn.1).2.2))
  · rw [key2 n hn.1]; exact (key n hn.1).image_of_continuousOn (hcD.mono (a1 n hn.1).2.2)
  · rw [key2 n hn.1]
    rintro _ ⟨w, hw, rfl⟩
    exact ho.2.mapsTo ((a1 n hn.1).2.2 hw)
  · rw [key2 n hn.1, key2 m hm.1]
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    have := hiD ((a1 m hm.1).2.2 hw') ((a1 n hn.1).2.2 hw) e
    exact disjoint_left.1 (a2 n m hn.1 hm.1 hne) hw (this ▸ hw')

section Cut
variable {h : HField} {d : MarkedD} {g : Geometry} (T : IsTour h g) (L : Lps h)
include T L

/-- The path off its own tour does not meet the filling, and before the tour it does not meet the loop, except at the contact point. -/
theorem fill_free {n : ℕ} (hn : Met h n) (t : ℝ≥0) : g.full t ∉ filling h n := by
  by_cases ht : InTour g t
  · obtain ⟨j, a, b, hj, hab⟩ := ht
    obtain ⟨m, hm, R⟩ := T.tours j a b hj
    have hr : g.full t ∈ ring h m := R.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hab)
    intro hf
    by_cases e : n = m
    · subst e; exact (((L.op n hn).1).inter_frontier_eq.subset ⟨hf, hr⟩)
    · exact disjoint_left.1 (L.disj n m hn hm e) (subset_closure hf) (frontier_subset_closure hr)
  · rw [(T.off t ht).1, T.trunk]; exact L.off n hn _

theorem ring_fresh {j n : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) (hn : Met h n) (R : Tours h g n a b) {s t : ℝ≥0}
    (hst : s < t) (ha : a < t) (hb : t < b) : g.full t ∉ g.full '' Icc 0 s := by
  rintro ⟨r, hr, e⟩
  have hrt : r < t := hr.2.trans_lt hst
  rcases le_or_gt a r with h1 | h1
  · exact hrt.ne (R.once ⟨h1, hrt.trans hb⟩ ⟨ha.le, hb⟩ e)
  have hring : g.full r ∈ ring h n := e ▸ R.onto ▸ mem_image_of_mem _ ⟨ha.le, hb.le⟩
  have hca : g.clock a = contact h n := R.still a ⟨le_rfl, R.lt.le⟩
  by_cases hi : InTour g r
  · obtain ⟨i, a', b', hi', hab'⟩ := hi
    obtain ⟨m, hm, R'⟩ := T.tours i a' b' hi'
    have hr' : g.full r ∈ ring h m := R'.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hab')
    have hmn : n = m := by
      by_contra hne
      exact disjoint_left.1 (L.disj n m hn hm hne) (frontier_subset_closure hring) (frontier_subset_closure hr')
    subst hmn
    obtain ⟨k, -, hk⟩ := T.all n hn
    obtain rfl := (hk i ⟨a', b', hi', R'⟩).trans (hk j ⟨a, b, hj, R⟩).symm
    rw [hj, Option.some_inj, Prod.mk.injEq] at hi'
    exact absurd (hi'.1 ▸ hab'.1) (not_lt.2 h1.le)
  · have h2 : trunkAt h (g.clock r) ∈ ring h n := by rw [← T.trunk, ← (T.off r hi).1]; exact hring
    have h3 : contact h n ≤ g.clock r := csInf_le (OrderBot.bddBelow _) h2
    have h4 : g.clock r = g.clock a := le_antisymm (T.clock.2.1 h1.le) (hca ▸ h3)
    have na : ¬ InTour g a := (ends_tour T j a b hj).2.1
    have e2 : g.full r = g.full a := by rw [(T.off r hi).1, (T.off a na).1, h4]
    exact ha.ne' (R.once ⟨ha.le, hb⟩ ⟨le_rfl, R.lt⟩ (e.symm.trans e2))

/-- **The inside of a loop is cut off at the end of its tour.** -/
theorem tour_dom (hg : Gen g) {j n : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) (hn : Met h n) (R : Tours h g n a b) :
    (∀ s < b, filling h n ⊆ dom g s) ∧ Disjoint (filling h n) (dom g b) ∧
      ∀ z ∈ filling h n, connectedComponentIn (ℍₒ \ g.full '' Icc 0 b) z = filling h n := by
  obtain ⟨o1, o2, o3, o4⟩ := L.op n hn
  have hoff : ∀ s, filling h n ⊆ ℍₒ \ g.full '' Icc 0 s := fun s z hz =>
    ⟨o4 (subset_closure hz), by rintro ⟨r, -, rfl⟩; exact fill_free T L hn r hz⟩
  have hring : ring h n ⊆ g.full '' Icc 0 b := by
    rw [← R.onto]; exact image_mono (Icc_subset_Icc_left zero_le)
  have hcomp : ∀ z ∈ filling h n, connectedComponentIn (ℍₒ \ g.full '' Icc 0 b) z = filling h n := fun z hz => by
    refine Subset.antisymm ?_ (o2.isPreconnected.subset_connectedComponentIn hz (hoff b))
    refine IGBlueprint.Lib.N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn ⟨z, mem_connectedComponentIn (hoff b hz), hz⟩ ?_
    exact disjoint_left.2 fun w hw hw' => (connectedComponentIn_subset _ _ hw).2 (hring hw')
  refine ⟨fun s hs => ?_, ?_, hcomp⟩
  · obtain ⟨t, h1, h2⟩ := exists_between (max_lt hs R.lt)
    have hst := (le_max_left s a).trans_lt h1
    have hat := (le_max_right s a).trans_lt h1
    have hnew := ring_fresh T L hj hn R hst hat h2
    have hr : g.full t ∈ ring h n := R.onto ▸ mem_image_of_mem _ ⟨hat.le, h2.le⟩
    have hcl : g.full t ∈ closure (dom g s) := by
      have k := InteractingSLE.Restart.IsGeneratingTrace.mem_closure_of_lt hg.gen hg.cont.continuousOn hg.zero hst le_top
      have e := (P114.tl_trace hg).2.2 (s : ℝ) s.2
      have e2 := P114.tl_img g 0 s
      rw [NNReal.coe_zero] at e2
      rw [e2] at e
      rwa [← e] at k
    have hH : g.full t ∈ ℍₒ := o4 (frontier_subset_closure hr)
    -- the point of the loop is not explored yet, so it is in the unbounded domain
    have hin : g.full t ∈ dom g s := by
      obtain ⟨z, hz, e⟩ := P106.dom_comp hg s
      have hop : IsOpen (ℍₒ \ g.full '' Icc 0 s) :=
        QuantumZipper.isOpen_H.sdiff (isCompact_Icc.image hg.tame.1).isClosed
      have hbo := hop.connectedComponentIn (x := g.full t)
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hcl _ hbo (mem_connectedComponentIn ⟨hH, hnew⟩)
      rw [← P114.dom_component hg s hw2, ← connectedComponentIn_eq hw1]
      exact mem_connectedComponentIn ⟨hH, hnew⟩
    have hdo : IsOpen (dom g s) := by
      obtain ⟨z, hz, e⟩ := P106.dom_comp hg s
      rw [← e]
      exact (QuantumZipper.isOpen_H.sdiff (isCompact_Icc.image hg.tame.1).isClosed).connectedComponentIn
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 (frontier_subset_closure hr) _ hdo hin
    rw [← P114.dom_component hg s hw1]
    exact o2.isPreconnected.subset_connectedComponentIn hw2 (hoff s)
  · refine disjoint_left.2 fun z hz hz' => ?_
    have e := P114.dom_component hg b hz'
    rw [hcomp z hz] at e
    obtain ⟨M, hM⟩ := P106.dom_far hg b
    obtain ⟨C, hC⟩ := (o3.isBounded.subset subset_closure).exists_norm_le
    set R0 : ℝ := |M| + |C| + 1 with hR0
    have hR0' : 0 < R0 := by positivity
    have hnorm : ‖(R0 : ℂ) * Complex.I‖ = R0 := by simp [abs_of_pos hR0']
    have hbig : (R0 : ℂ) * Complex.I ∈ dom g b := hM _ (P114.iy_mem hR0') (by
      rw [hnorm, hR0]; have := le_abs_self M; have := abs_nonneg C; linarith)
    rw [← e] at hbig
    have := hC _ hbig
    rw [hnorm, hR0] at this
    have := le_abs_self C; have := abs_nonneg M; linarith

/-- The region of a tour in the disk. -/
theorem tour_cut (hd : Marks d) (hg : Gen g) {j n : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) (hn : Met h n)
    (R : Tours h g n a b) {ζ : ℂ} (hζ : ζ ∈ filling h n) :
    birthTime d g (Ma d ζ) = b ∧ bornRegion d g (Ma d ζ) = Ma d '' filling h n ∧ Cuts d g (Ma d ζ) := by
  obtain ⟨o1, o2, o3, o4⟩ := L.op n hn
  obtain ⟨t1, t2, t3⟩ := tour_dom T L hg hj hn R
  have hH : ∀ {z}, z ∈ filling h n → z ∈ ℍₒ := fun hz => o4 (subset_closure hz)
  have hb : birthTime d g (Ma d ζ) = b := by
    rw [birth_char]
    refine ⟨fun s hs => (P114.mem_dom_iff hd hg s (hH hζ)).2 (t1 s hs hζ).2, fun s hs hq => ?_⟩
    exact disjoint_left.1 t2 hζ ⟨hH hζ, (P114.mem_dom_iff hd hg b (hH hζ)).1 (target_anti d g hs.le hq)⟩
  have hcH : ContinuousOn (Ma d) {z : ℂ | 0 ≤ z.im} := fun z hz => (P114.ma_diff hd hz).continuousAt.continuousWithinAt
  have hsub : closure (filling h n) ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => show 0 ≤ z.im from le_of_lt (o4 hz)
  have hF := front_image o1 o3 hsub hcH (P114.ma_inj hd)
  have hin : Ma d '' filling h n ⊆ complementAt d g b := by
    rw [P114.compl_ma hd hg.tame]
    exact image_mono fun z hz => ⟨hH hz, by rintro ⟨r, -, rfl⟩; exact fill_free T L hn r hz⟩
  have hr : bornRegion d g (Ma d ζ) = Ma d '' filling h n := by
    unfold bornRegion
    rw [hb, ENNReal.toNNReal_coe]
    refine Subset.antisymm ?_ ((o2.isPreconnected.image _ (hcH.mono (subset_closure.trans hsub))).subset_connectedComponentIn
      (mem_image_of_mem _ hζ) hin)
    refine IGBlueprint.Lib.N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn
      ⟨_, mem_connectedComponentIn (hin (mem_image_of_mem _ hζ)), mem_image_of_mem _ hζ⟩ ?_
    rw [hF.2.2]
    refine disjoint_left.2 fun w hw hw' => (connectedComponentIn_subset _ _ hw).2 ?_
    obtain ⟨z, hz, rfl⟩ := hw'
    obtain ⟨r, hr, rfl⟩ := R.onto.symm.subset hz
    exact ⟨r, ⟨zero_le, hr.2⟩, P114.ma_trace hd hg.tame r⟩
  refine ⟨hb, hr, (P114.ma_bij hd).mapsTo (hH hζ), by rw [hb]; exact ENNReal.coe_lt_top, by rw [hr]; exact mem_image_of_mem _ hζ, ?_⟩
  intro e
  have h1 : Ma d ζ ∈ targetComponent d g (birthTime d g (Ma d ζ)).toNNReal := by rw [← e, hr]; exact mem_image_of_mem _ hζ
  rw [hb, ENNReal.toNNReal_coe] at h1
  exact disjoint_left.1 t2 hζ ⟨hH hζ, (P114.mem_dom_iff hd hg b (hH hζ)).1 h1⟩

open Classical in
/-- **Positive cuts go on for ever.** -/
theorem tour_late (hd : Marks d) (hf : Fine2 g) (hD : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v) : P230.Late d g := by
  intro s
  obtain ⟨n, hn, hu, -⟩ := hD (g.clock s) (g.clock s + 1) (lt_add_of_pos_right _ one_pos)
  obtain ⟨j, ⟨a, b, hj, R⟩, -⟩ := T.all n hn
  have ha : s < a := by
    by_contra hc
    have := T.clock.2.1 (not_lt.1 hc)
    rw [R.still a ⟨le_rfl, R.lt.le⟩] at this
    exact absurd hu (not_lt.2 this)
  obtain ⟨ζ, hζ⟩ := (L.op n hn).2.1.nonempty
  obtain ⟨h1, h2, c⟩ := tour_cut T L hd hf.gen hj hn R hζ
  have hp := c.probe hd hf.fair
  have hb := c.birth_eq hd hf.fair hp
  refine ⟨_, ⟨_, c.raw hd hf.fair 2, ?_⟩, ?_⟩
  · show decide (isPositiveBirth g (birthTime d g _).toNNReal) = true
    rw [hb, h1, ENNReal.toNNReal_coe]
    exact decide_eq_true ⟨j, a, b, hj, rfl⟩
  · show s < (birthTime d g _).toNNReal
    rw [hb, h1, ENNReal.toNNReal_coe]
    exact ha.trans R.lt
end Cut

theorem deriv_ne {S : Set ℂ} (hS : IsOpen S) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S) (hi : InjOn F S) {z : ℂ} (hz : z ∈ S) :
    deriv F z ≠ 0 := IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn hS hF hi hz

section Side
variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

theorem Par.cont (P : Par f φ d d' g g' x₀ X X') {a b : ℝ≥0} (ha : x₀ ≤ a) (hab : a ≤ b) (hb : (b : ℝ≥0∞) < X) :
    ContinuousOn φ (Icc a b) ∧ φ '' Icc a b = Icc (φ a) (φ b) := by
  have hX : ∀ t ∈ Icc a b, x₀ ≤ t ∧ (t : ℝ≥0∞) < X := fun t ht => ⟨ha.trans ht.1, (ENNReal.coe_le_coe.2 ht.2).trans_lt hb⟩
  have hs : StrictMonoOn φ (Icc a b) := fun s hs t ht h => P.mono s t (hX s hs).1 h (hX t ht).2
  have him : φ '' Icc a b = Icc (φ a) (φ b) := by
    refine Subset.antisymm ?_ fun t' ht' => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hs.monotoneOn ⟨le_rfl, hab⟩ ht ht.1, hs.monotoneOn ht ⟨hab, le_rfl⟩ ht.2⟩
    · obtain ⟨t, h1, h2, rfl⟩ := P.onto t' ((ENNReal.coe_le_coe.2 ht'.2).trans_lt (P.maps b (ha.trans hab) hb))
      refine ⟨t, ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩, rfl⟩
      · exact absurd (P.mono t a h1 h (hX a ⟨le_rfl, hab⟩).2) (not_lt.2 ht'.1)
      · exact absurd (P.mono b t (ha.trans hab) h h2) (not_lt.2 ht'.2)
  refine ⟨?_, him⟩
  have hc : OrdConnected (φ '' Icc a b) := him ▸ ordConnected_Icc
  have h1 := (hs.orderIso φ (Icc a b)).continuous
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp h1

/-- **Tours which correspond turn in the same direction.** -/
theorem tour_turn {h h' : HField} (P : Par f φ d d' g g' x₀ X X') (L : Lps h) (L' : Lps h')
    {n n' : ℕ} {a b : ℝ≥0} (ha : x₀ ≤ a) (hb : (b : ℝ≥0∞) < X) (hn : Met h n) (R : Tours h g n a b) (hn' : Met h' n')
    (R' : Tours h' g' n' (φ a) (φ b)) : turn h n = turn h' n' := by
  obtain ⟨o1, o2, o3, o4⟩ := L.op n hn
  obtain ⟨o1', o2', o3', o4'⟩ := L'.op n' hn'
  have hd := P.marks
  have hd' := P.marks'
  have hg := P.fin.gen.tame
  have hg' := P.fin'.gen.tame
  obtain ⟨φc, φi⟩ := P.cont ha R.lt.le hb
  have hcH : ∀ {d : MarkedD}, Marks d → ContinuousOn (Ma d) {z : ℂ | 0 ≤ z.im} := fun hd z hz =>
    (P114.ma_diff hd hz).continuousAt.continuousWithinAt
  have hsub : closure (filling h n) ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => show 0 ≤ z.im from le_of_lt (o4 hz)
  have hsub' : closure (filling h' n') ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => show 0 ≤ z.im from le_of_lt (o4' hz)
  obtain ⟨u1, u2, u3⟩ := front_image o1 o3 hsub (hcH hd) (P114.ma_inj hd)
  obtain ⟨v1, v2, v3⟩ := front_image o1' o3' hsub' (hcH hd') (P114.ma_inj hd')
  have hD : closure (Ma d' '' filling h' n') ⊆ IGBlueprint.D := by
    rw [v2]; rintro _ ⟨z, hz, rfl⟩; exact (P114.ma_bij hd').mapsTo (o4' hz)
  have hcD : ContinuousOn f IGBlueprint.D := P.cht.diff.continuousOn
  have hK : IsCompact (closure (Ma d' '' filling h' n')) := by
    rw [v2]; exact o3'.image_of_continuousOn ((hcH hd').mono hsub')
  obtain ⟨w1, w2, w3⟩ := front_image v1 hK hD hcD P.cht.bij.injOn
  -- both images are the inside of one closed curve
  have hc : Continuous (parentTrace d g) := P103.parentTrace_continuous d hg
  have ht : ∀ t, parentTrace d g t = Ma d (g.full t) := fun t => P114.ma_trace hd hg t
  have ht' : ∀ t, parentTrace d' g' t = Ma d' (g'.full t) := fun t => P114.ma_trace hd' hg' t
  have f1 : frontier (Ma d '' filling h n) = parentTrace d g '' Icc a b := by
    rw [u3]
    show Ma d '' ring h n = _
    rw [← R.onto, image_image]; exact image_congr fun t _ => (ht t).symm
  have f2 : frontier (f '' (Ma d' '' filling h' n')) = parentTrace d g '' Icc a b := by
    rw [w3, v3]
    show f '' (Ma d' '' ring h' n') = _
    rw [← R'.onto, ← φi, image_image, image_image, image_image]
    refine image_congr fun t h1 => ?_
    rw [P.trace t (ha.trans h1.1) ((ENNReal.coe_le_coe.2 h1.2).trans_lt hb), ht']
  have key := same_inside (γ := parentTrace d g) R.lt hc.continuousOn (by rw [ht, ht, R.closed])
    (fun s hs t h1 e => R.once hs h1 (P114.ma_inj hd (hg.2 s) (hg.2 t) (by rw [← ht, ← ht]; exact e)))
    u1 (o2.image _ ((hcH hd).mono (subset_closure.trans hsub))) (o3.image_of_continuousOn ((hcH hd).mono hsub) |>.isBounded.subset (image_mono subset_closure)) f1
    w1 ((o2'.image _ ((hcH hd').mono (subset_closure.trans hsub'))).image _ (hcD.mono (subset_closure.trans hD)))
    ((hK.image_of_continuousOn (hcD.mono hD)).isBounded.subset (image_mono subset_closure)) f2
  obtain ⟨ζ', hζ'⟩ := o2'.nonempty
  obtain ⟨ζ, hζ, e⟩ : f (Ma d' ζ') ∈ Ma d '' filling h n := by
    rw [key]; exact mem_image_of_mem _ (mem_image_of_mem _ hζ')
  have hconv : Convex ℝ {z : ℂ | 0 ≤ z.im} := convex_halfSpace_im_ge 0
  have hnb : ∀ {z : ℂ}, z ∈ ℍₒ → {z : ℂ | 0 ≤ z.im} ∈ 𝓝 z := fun hz =>
    mem_of_superset (QuantumZipper.isOpen_H.mem_nhds hz) fun w hw => show 0 ≤ w.im from le_of_lt hw
  have hder : ∀ {d : MarkedD}, Marks d → ∀ {z : ℂ}, z ∈ ℍₒ → deriv (Ma d) z ≠ 0 := fun hd z hz =>
    deriv_ne QuantumZipper.isOpen_H (fun w hw => (P114.ma_diff hd (le_of_lt hw)).differentiableWithinAt) (P114.ma_bij hd).injOn hz
  have hz := o4 (subset_closure hζ)
  have hz' := o4' (subset_closure hζ')
  have W1 := wind_map hconv (hcH hd) (hnb hz) (P114.ma_diff hd (le_of_lt hz)) (hder hd hz)
    (fun w hw e => P114.ma_inj hd hw (show 0 ≤ ζ.im from le_of_lt hz) e) R.lt.le hg.1.continuousOn (fun t _ => hg.2 t) R.closed (R.winds ζ hζ)
  have W2 := wind_map hconv (hcH hd') (hnb hz') (P114.ma_diff hd' (le_of_lt hz')) (hder hd' hz')
    (fun w hw e => P114.ma_inj hd' hw (show 0 ≤ ζ'.im from le_of_lt hz') e) R'.lt.le hg'.1.continuousOn (fun t _ => hg'.2 t) R'.closed (R'.winds ζ' hζ')
  have hm' : Ma d' ζ' ∈ Metric.ball (0 : ℂ) 1 := (P114.ma_bij hd').mapsTo hz'
  have W3 := wind_map (F := f) (convex_closedBall (0 : ℂ) 1) P.cht.cont
    (mem_of_superset (Metric.isOpen_ball.mem_nhds hm') Metric.ball_subset_closedBall)
    (P.cht.diff.differentiableAt (Metric.isOpen_ball.mem_nhds hm')) (deriv_ne Metric.isOpen_ball P.cht.diff P.cht.bij.injOn hm')
    (fun w hw e => (P.injD hm' (mem_closedBall_zero_iff.1 hw) e.symm).symm) R'.lt.le
    ((P103.parentTrace_continuous d' hg').congr fun t => (ht' t).symm |>.symm).continuousOn
    (fun t _ => mem_closedBall_zero_iff.2 (by show ‖Ma d' (g'.full t)‖ ≤ 1; rw [← ht']; exact P100.trace_le P.fin'.fair hd' t)) (congrArg (Ma d') R'.closed) W2
  have W4 := wind_time φc (fun t ht => φi ▸ mem_image_of_mem _ ht) W3
  have W5 := wind_congr (γ' := fun t => Ma d (g.full t)) (fun t h1 => by
    show f (Ma d' (g'.full (φ t))) = Ma d (g.full t)
    rw [← ht, ← ht', P.trace t (ha.trans h1.1) ((ENNReal.coe_le_coe.2 h1.2).trans_lt hb)]) W4
  rw [← e] at W5
  exact wind_unique R.lt.le W1 W5
end Side

end CriticalFK.P470
