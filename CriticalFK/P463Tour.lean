import CriticalFK.S44StatementsMap
import CriticalFK.P88Fields
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N17_2Window

/-! P463: elementary facts of a tour (`S44.IsTour`) for `S44.Line_trace`: the trunk clock takes each value at a time which is not inside an excursion;
two excursions run around different loops; the open tour is disjoint from the past; loops under charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open S44 (IsTour Tours InTour Met trunkAt contact ring filling loopLayer toHalf)

/-! ## Frontier and image -/

theorem frontier_image {φ : ℂ → ℂ} {C : Window} (hK : IsCompact (closure (points C))) (hc : ContinuousOn φ (closure (points C)))
    (hd : DifferentiableOn ℂ φ (points C)) (hi : InjOn φ (closure (points C))) :
    IsOpen (φ '' points C) ∧ closure (φ '' points C) = φ '' closure (points C) ∧
      frontier (φ '' points C) = φ '' frontier (points C) := by
  have h1 : IsOpen (φ '' points C) := (IGBlueprint.Lib.N4_1.imgWin C φ hd (hi.mono subset_closure)).isOpen
  have h2 : closure (φ '' points C) = φ '' closure (points C) :=
    (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hc).isClosed).antisymm hc.image_closure
  refine ⟨h1, h2, ?_⟩
  have h3 : IsOpen (points C) := C.isOpen
  rw [h1.frontier_eq, h2, h3.frontier_eq, hi.image_sdiff_subset subset_closure]

/-! ## Loops in the half-plane -/

/-- What `S44.Q13_loops` gives for one field, as far as it is used here. -/
def Loops (h : HField) : Prop :=
  (∀ n, S10.CellIndex dWin (loopLayer h) n → closure (points (S10.cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D) ∧
  ∀ n m, S10.CellIndex dWin (loopLayer h) n → S10.CellIndex dWin (loopLayer h) m → n ≠ m →
    Disjoint (closure (points (S10.cell dWin (loopLayer h) n))) (closure (points (S10.cell dWin (loopLayer h) m)))

theorem pointsD : points dWin = IGBlueprint.D := IGBlueprint.Lib.N21_1Pair.points_diskWin

theorem half_conf : DifferentiableOn ℂ toHalf IGBlueprint.D ∧ InjOn toHalf IGBlueprint.D ∧ MapsTo toHalf IGBlueprint.D (points hWin) := by
  have c1 := P88.conf_uncayley
  have e : ∀ w, toHalf w = 2 * S04.uncayley w := fun w => by unfold S44.toHalf S04.uncayley; ring
  have a := c1.diff; have b := c1.inj; have c := c1.maps
  rw [pointsD] at a b c
  rw [show toHalf = fun w => 2 * S04.uncayley w from funext e]
  refine ⟨a.const_mul 2, fun z hz w hw h => b hz hw (mul_left_cancel₀ two_ne_zero h), fun z hz => ?_⟩
  have h1 : 0 < (S04.uncayley z).im := c hz
  show 0 < (2 * S04.uncayley z).im
  simpa using h1

theorem ring_eq {h : HField} (H : Loops h) {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) :
    IsOpen (filling h n) ∧ closure (filling h n) = toHalf '' closure (points (S10.cell dWin (loopLayer h) n)) ∧
      ring h n = toHalf '' frontier (points (S10.cell dWin (loopLayer h) n)) := by
  obtain ⟨d, i, -⟩ := half_conf
  have hs := H.1 n hn
  have hK : IsCompact (closure (points (S10.cell dWin (loopLayer h) n))) :=
    (Metric.isBounded_ball.subset (subset_closure.trans hs)).isCompact_closure
  exact frontier_image hK (d.continuousOn.mono hs) (d.mono (subset_closure.trans hs)) (i.mono hs)

theorem closure_filling {h : HField} (H : Loops h) {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) :
    closure (filling h n) ⊆ points hWin ∧ IsCompact (closure (filling h n)) := by
  obtain ⟨d, i, m⟩ := half_conf
  have hs := H.1 n hn
  rw [(ring_eq H hn).2.1]
  refine ⟨image_subset_iff.2 fun z hz => m (hs hz), ?_⟩
  exact ((Metric.isBounded_ball.subset (subset_closure.trans hs)).isCompact_closure).image_of_continuousOn (d.continuousOn.mono hs)

theorem ring_half {h : HField} (H : Loops h) {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) : ring h n ⊆ points hWin :=
  frontier_subset_closure.trans (closure_filling H hn).1

theorem ring_unique {h : HField} (H : Loops h) {n m : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n)
    (hm : S10.CellIndex dWin (loopLayer h) m) {z : ℂ} (h1 : z ∈ ring h n) (h2 : z ∈ ring h m) : n = m := by
  by_contra hne
  rw [(ring_eq H hn).2.2] at h1
  rw [(ring_eq H hm).2.2] at h2
  obtain ⟨u, hu, rfl⟩ := h1
  obtain ⟨v, hv, e⟩ := h2
  have hu' := frontier_subset_closure hu
  have hv' := frontier_subset_closure hv
  have : v = u := half_conf.2.1 (H.1 m hm hv') (H.1 n hn hu') e
  exact disjoint_left.1 (H.2 n m hn hm hne) hu' (this ▸ hv')

/-! ## The clock -/

variable {h : HField} {g : S05.Geometry} (H : IsTour h g)
include H

theorem free_time (u : ℝ≥0) : ∃ t, g.clock t = u ∧ ¬ InTour g t := by
  obtain ⟨c1, c2, c3, c4⟩ := H.clock
  have hne : {t | g.clock t = u}.Nonempty := by
    obtain ⟨t, ht⟩ := (c4.eventually_ge_atTop u).exists
    exact mem_range_of_exists_le_of_exists_ge c1 ⟨0, by rw [c3]; exact zero_le⟩ ⟨t, ht⟩
  have hcl : IsClosed {t | g.clock t = u} := isClosed_eq c1 continuous_const
  have hm : g.clock (sInf {t | g.clock t = u}) = u := hcl.csInf_mem hne (OrderBot.bddBelow _)
  refine ⟨_, hm, ?_⟩
  rintro ⟨j, a, b, hj, ht⟩
  obtain ⟨n, -, hT⟩ := H.tours j a b hj
  have ha : g.clock a = u := by
    rw [hT.still a ⟨le_rfl, hT.lt.le⟩, ← hT.still _ ⟨ht.1.le, ht.2.le⟩, hm]
  have h1 : sInf {t | g.clock t = u} ≤ a := csInf_le (OrderBot.bddBelow _) (show a ∈ {t | g.clock t = u} from ha)
  exact absurd h1 (not_le.2 ht.1)

/-- The points of the path off the excursions are the points of the trunk. -/
theorem image_free : g.full '' {t | InTour g t}ᶜ = range (trunkAt h) := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨g.clock t, by rw [(H.off t ht).1, H.trunk]⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨t, h1, h2⟩ := free_time H u
    exact ⟨t, h2, by rw [(H.off t h2).1, H.trunk, h1]⟩

theorem same_exc {i j n : ℕ} {a b a' b' : ℝ≥0} (hi : g.excursion i = some (a, b)) (hj : g.excursion j = some (a', b')) (hn : Met h n)
    (h1 : Tours h g n a b) (h2 : Tours h g n a' b') : a = a' ∧ b = b' := by
  obtain ⟨k, -, hk⟩ := H.all n hn
  have e1 := hk i ⟨a, b, hi, h1⟩
  have e2 := hk j ⟨a', b', hj, h2⟩
  rw [e1] at hi; rw [e2, hi] at hj
  have := Option.some.inj hj
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- A point of the loop `n` at a time not later than its tour is the first contact, at the beginning of the tour. -/
theorem past_point (L : Loops h) {j n : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) (hn : Met h n) (hT : Tours h g n a b)
    {t : ℝ≥0} (ht : t ≤ a) (hz : g.full t ∈ ring h n) : g.full t = trunkAt h (contact h n) := by
  by_cases hI : InTour g t
  · exfalso
    obtain ⟨i, a', b', hi, ht'⟩ := hI
    obtain ⟨m, hm, hS⟩ := H.tours i a' b' hi
    have h1 : g.full t ∈ ring h m := hS.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ht')
    have : m = n := ring_unique L hm.1 hn.1 h1 hz
    subst this
    have := (same_exc H hi hj hm hS hT).1
    exact absurd ht (not_le.2 (this ▸ ht'.1))
  · have e : g.full t = trunkAt h (g.clock t) := by rw [(H.off t hI).1, H.trunk]
    have h1 : contact h n ≤ g.clock t := csInf_le (OrderBot.bddBelow _) (show trunkAt h (g.clock t) ∈ ring h n from e ▸ hz)
    have h2 : g.clock t ≤ contact h n := (H.clock.2.1 ht).trans (hT.still a ⟨le_rfl, hT.lt.le⟩).le
    rw [e, le_antisymm h2 h1]

/-- **The open tour is disjoint from the past.** -/
theorem tour_new (L : Loops h) {j n : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) (hn : Met h n) (hT : Tours h g n a b) :
    Disjoint (g.full '' Ioo a b) (g.full '' Icc 0 a) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  have h1 : ∀ r ∈ Icc a b, g.full r ∈ ring h n := fun r hr => hT.onto ▸ mem_image_of_mem _ hr
  have h2 := past_point H L hj hn hT ht.2 (e ▸ h1 s (Ioo_subset_Icc_self hs))
  have h3 := past_point H L hj hn hT le_rfl (h1 a ⟨le_rfl, hT.lt.le⟩)
  have h4 : a = s := hT.once ⟨le_rfl, hT.lt⟩ ⟨hs.1.le, hs.2⟩ (by rw [h3, ← h2, e])
  exact hs.1.ne h4

end CriticalFK.P463
