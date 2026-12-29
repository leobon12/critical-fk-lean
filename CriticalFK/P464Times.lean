import CriticalFK.P464Same
import CriticalFK.P466Ae
import CriticalFK.P462Capacity

/-! P464, `Q13_grid`, 30: **the times of the grid** `zet h g s`: the last time at which the trunk has the capacity `s`. Strictly increasing, right
continuous, without a loop, and dense from the right at every free time. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open S44
open P465 (Ex)

def zet (h : HField) (g : S05.Geometry) (s : ℝ≥0) : ℝ≥0 := g.complete (kap h s)

/-- The capacity `s` is not reached at the first contact with a loop. -/
def Nb (s : ℝ≥0) (h : HField) : Prop := ∀ n, Met h n → contact h n ≠ kap h s

variable {h h' : HField} {g g' : S05.Geometry} {a b r r' s s' t : ℝ≥0} {n : ℕ}

namespace Sd

theorem complete_spec (G : IsTour h g) (u : ℝ≥0) : (∀ t, t ≤ g.complete u ↔ g.clock t ≤ u) ∧ g.clock (g.complete u) = u := by
  obtain ⟨c1, c2, c3, c4⟩ := G.clock
  have hne : {t | u < g.clock t}.Nonempty := (c4.eventually_gt_atTop u).exists
  have ho : IsOpen {t | u < g.clock t} := isOpen_lt continuous_const c1
  have hle : ∀ t, u < g.clock t → g.complete u < t := fun t ht => by
    rw [G.complete]
    refine lt_of_le_of_ne (csInf_le (OrderBot.bddBelow _) ht) fun e => ?_
    have h0 : 0 < t := pos_iff_ne_zero.2 fun k => by rw [k, c3] at ht; exact not_lt_zero ht
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 (show t ∈ closure (Iio t) by
      have := closure_Iio' (a := t) ⟨0, h0⟩; rw [this]; exact mem_Iic.2 le_rfl) _ ho ht
    exact absurd (csInf_le (OrderBot.bddBelow _) hv) (not_le.2 (e ▸ hv'))
  have h1 : g.clock (g.complete u) ≤ u := not_lt.1 fun k => lt_irrefl _ (hle _ k)
  refine ⟨fun t => ⟨fun k => (c2 k).trans h1, fun k => ?_⟩, le_antisymm h1 ?_⟩
  · rw [G.complete]
    refine le_csInf hne fun v hv => ?_
    by_contra k'
    exact absurd (c2 (not_le.1 k').le) (not_le.2 (k.trans_lt hv))
  · rw [G.complete]
    have := csInf_mem_closure hne (OrderBot.bddBelow _)
    exact closure_minimal (fun v hv => le_of_lt hv) (isClosed_le continuous_const c1) this

variable (S : Sd h g)
include S

theorem le_zet : t ≤ zet h g s ↔ g.clock t ≤ kap h s := (complete_spec S.tour _).1 t
theorem clock_zet (s : ℝ≥0) : g.clock (zet h g s) = kap h s := (complete_spec S.tour _).2

theorem zet_mono : StrictMono (zet h g) := fun s s' hs => by
  by_contra k
  have := S.le_zet.1 (not_lt.1 k)
  rw [S.clock_zet] at this
  exact absurd ((kap_spec S.nice S.whole).1 hs) (not_lt.2 this)

theorem zet_right (s : ℝ≥0) : ContinuousWithinAt (zet h g) (Ici s) s := by
  have m := S.zet_mono
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv using ha.trans_le (m.monotone hv)
  · have h1 : kap h s < g.clock a := by
      by_contra k
      exact absurd (S.le_zet.2 (not_lt.1 k)) (not_le.2 ha)
    have h2 : ∀ᶠ v in 𝓝 s, kap h v < g.clock a := (kap_cont S.nice S.whole).continuousAt.eventually_lt continuousAt_const h1
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with v hv
    by_contra k
    exact absurd (S.le_zet.1 (not_lt.1 k)) (not_le.2 hv)

theorem zet_free (s : ℝ≥0) : ¬ InTour g (zet h g s) := by
  rintro ⟨j, a, b, hj, hI⟩
  obtain ⟨n, hn, T⟩ := S.tour.tours j a b hj
  have h1 := T.still b ⟨T.lt.le, le_rfl⟩
  rw [← T.still _ (Ioo_subset_Icc_self hI), S.clock_zet] at h1
  exact absurd (S.le_zet.2 h1.le) (not_le.2 hI.2)

/-- **The times are dense from the right at each free time.** -/
theorem zet_near (h1 : ¬ InTour g t) (h2 : ¬ StartsTour g t) {ε : ℝ≥0} (hε : 0 < ε) : ∃ s, t < zet h g s ∧ zet h g s < t + ε := by
  have h3 : g.clock t < g.clock (t + ε) := by
    refine lt_of_le_of_ne (S.tour.clock.2.1 le_self_add) fun k => ?_
    obtain ⟨j, a, b, hj, ha, hb⟩ := S.tour.pause t (t + ε) (lt_add_of_pos_right t hε) k
    rcases ha.lt_or_eq with e | rfl
    · exact h1 ⟨j, a, b, hj, e, (lt_add_of_pos_right t hε).trans_le hb⟩
    · exact h2 ⟨j, b, hj⟩
  obtain ⟨u, hu1, hu2⟩ := exists_between h3
  obtain ⟨s, rfl⟩ := (kap_spec S.nice S.whole).2.1 u
  refine ⟨s, ?_, ?_⟩
  · refine lt_of_le_of_ne (S.le_zet.2 hu1.le) fun e => ?_
    rw [e, S.clock_zet] at hu1; exact lt_irrefl _ hu1
  · by_contra k
    exact absurd (S.le_zet.1 (not_lt.1 k)) (not_le.2 hu2)

/-- Off the contacts the clock takes the value once. -/
theorem zet_le (H : Nb s h) : zet h g s ≤ t ↔ kap h s ≤ g.clock t := by
  refine ⟨fun k => (S.clock_zet s).symm.le.trans (S.tour.clock.2.1 k), fun k => ?_⟩
  by_contra k'
  have k' := not_le.1 k'
  have e : g.clock t = g.clock (zet h g s) := le_antisymm (S.tour.clock.2.1 k'.le) (by rw [S.clock_zet]; exact k)
  obtain ⟨j, a, b, hj, ha, hb⟩ := S.tour.pause _ _ k' e
  obtain ⟨n, hn, T⟩ := S.tour.tours j a b hj
  exact H n hn (by rw [← S.clock_zet s, ← T.still _ ⟨ha.trans k'.le, hb⟩])

/-! ### The path is a walk -/

/-- The loops as open sets with a direction. -/
def _root_.CriticalFK.P464.Lo (h : HField) (V : Set ℂ) (k : ℤ) : Prop :=
  ∃ n, S10.CellIndex dWin (loopLayer h) n ∧ V = filling h n ∧ k = turn h n

theorem walk : P466.Walk g.full (trunkAt h) g.clock (Ex g) (Lo h) where
  path := S.tour.full.1
  trunk := S.nice.cont
  inj := S.nice.inj
  clock := S.tour.clock
  off t ht := by
    rw [(S.tour.off t fun ⟨j, a, b, hj, hI⟩ => ht ⟨a, b, ⟨j, hj⟩, hI⟩).1, S.tour.trunk]
  pause s t hst e := by
    obtain ⟨j, a, b, hj, ha, hb⟩ := S.tour.pause s t hst e
    exact ⟨a, b, ⟨j, hj⟩, ha, hb⟩
  tour a b hE := by
    obtain ⟨n, hn, T⟩ := P465.ex_tour S.tour hE
    exact ⟨filling h n, turn h n, ⟨n, hn.1, rfl, rfl⟩, hn.2, ⟨T.lt, T.still, T.closed, T.once, T.onto, T.winds⟩⟩
  all V k hV hc := by
    obtain ⟨n, hn, rfl, rfl⟩ := hV
    obtain ⟨j, ⟨a, b, hj, T⟩, -⟩ := S.tour.all n ⟨hn, hc⟩
    exact ⟨a, b, ⟨j, hj⟩, ⟨T.lt, T.still, T.closed, T.once, T.onto, T.winds⟩⟩
  good V k hV := by
    obtain ⟨n, hn, rfl, rfl⟩ := hV
    refine ⟨(S.nice.conn n hn).nonempty.image _, ?_⟩
    rcases turn_eq h n with k | k <;> rw [k] <;> norm_num

end Sd

/-- **The head and the loops which it meets determine the path up to the time of the grid.** -/
theorem state_same {x : X2} (S : Sd h g) (S' : Sd h' g') (H : KG s x h) (H' : KG s x h') :
    zet h g s = zet h' g' s ∧ Sd.Upto g g' (zet h g s) := by
  have hhead : ∀ {h : HField}, Whole w1 (S44.line h) → (sg w1 s (S44.line h)).finiteTrace = (sW (S44.line h)).η '' Icc 0 s := fun W => head_trace W s
  have e1 : trunkAt h '' Icc 0 (kap h s) = trunkAt h' '' Icc 0 (kap h' s) := by
    rw [trunk_image S.nice S.whole, trunk_image S'.nice S'.whole, ← hhead S.whole, ← hhead S'.whole, ← H.line, ← H'.line]
  have hpt : ∀ {h : HField} {g : S05.Geometry}, Sd h g → ∀ {V : Set ℂ} {n : ℕ}, S10.CellIndex dWin (loopLayer h) n → V = filling h n →
      (∃ u, trunkAt h u ∈ frontier V) → P466.first (trunkAt h) V ≤ kap h s → closure (filling h n) ⊆ IGBlueprint.H → Tc s h n := by
    intro h g S V n hn hV hu hle hH
    subst hV
    have h1 := P466.first_mem S.nice.cont hu
    refine ⟨hn, trunkAt h (P466.first (trunkAt h) (filling h n)), frontier_subset_closure h1, hH (frontier_subset_closure h1), ?_⟩
    rw [hhead S.whole, ← trunk_image S.nice S.whole]
    exact mem_image_of_mem _ ⟨zero_le, hle⟩
  have hmove : ∀ {h h' : HField}, KG s x h → KG s x h' → ∀ {n : ℕ}, Tc s h n → Lo h' (filling h n) (turn h n) := by
    intro h h' H H' n hn
    obtain ⟨q, h1, h2, h3, h4⟩ := H.tc n hn
    obtain ⟨m, h5, h6, h7⟩ := H'.cel q h1 h2
    exact ⟨m, h5.1, h3.trans h6.symm, by unfold turn; rw [h4, h7]⟩
  obtain ⟨ψ, Tr, hψ⟩ := track_of S.nice.cont S.nice.inj S'.nice.cont S'.nice.inj
    ((trunk_zero S.nice S.whole).trans (trunk_zero S'.nice S'.whole).symm) e1
  have hΛ : ∀ V k, (∃ u, trunkAt h u ∈ frontier V) → P466.first (trunkAt h) V ≤ kap h s → (Lo h V k ↔ Lo h' V k) := by
    intro V k hu hle
    constructor
    · rintro ⟨n, hn, rfl, rfl⟩
      exact hmove H H' (hpt S hn rfl hu hle (H.inn n hn).2)
    · rintro ⟨n, hn, rfl, rfl⟩
      obtain ⟨hu', e⟩ := Tr.first_eq S.nice.cont S'.nice.cont hu hle
      refine hmove H' H (hpt S' hn rfl hu' ?_ (H'.inn n hn).2)
      rw [e, ← hψ]
      exact Tr.mono.monotoneOn ⟨zero_le, hle⟩ ⟨zero_le, le_rfl⟩ hle
  have key : ∀ {h h' : HField} {g g' : S05.Geometry} {ψ : ℝ≥0 → ℝ≥0}, Sd h g → Sd h' g' → P466.Track (trunkAt h) (trunkAt h') ψ (kap h s) →
      ψ (kap h s) = kap h' s → (∀ V k, (∃ u, trunkAt h u ∈ frontier V) → P466.first (trunkAt h) V ≤ kap h s → (Lo h V k ↔ Lo h' V k)) →
      zet h g s ≤ zet h' g' s ∧ Sd.Upto g g' (zet h g s) := by
    intro h h' g g' ψ S S' Tr hψ hΛ
    obtain ⟨φ, p1, p2, p3, p4⟩ := walk_match' S.walk S'.walk hΛ Tr (S.clock_zet s).le
    have hφ : ∀ r ≤ zet h g s, φ r = r := fun r hr => by
      have hi : φ '' Icc 0 r = Icc 0 (φ r) := by
        have hs : Icc 0 r ⊆ Icc 0 (zet h g s) := Icc_subset_Icc_right hr
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          exact ⟨zero_le, p2.monotoneOn (hs hu) (hs ⟨zero_le, le_rfl⟩) hu.2⟩
        · have := intermediate_value_Icc (zero_le : 0 ≤ r) (p1.mono hs)
          rwa [p3] at this
      have e : g.full '' Icc 0 r = g'.full '' Icc 0 (φ r) := by
        rw [← hi, image_image]
        exact image_congr fun u hu => ((p4 u (hu.2.trans hr)).1).symm
      refine (Lib.N37_3Ed.time_eq_of_hull (a := P462.stage g.full id g.driver) (b := P462.stage g'.full id g'.driver) S.tour.driver.1 S'.tour.driver.1
        S.tour.driver.2 S'.tour.driver.2 (Lib.N37_3Ed.hull_eq_of_image S.tour.full.1 (S.tour.trace.2.2 r ENNReal.coe_lt_top)
          (S'.tour.trace.2.2 (φ r) ENNReal.coe_lt_top) e)).symm
    refine ⟨S'.le_zet.2 ?_, fun r hr => ?_⟩
    · have := (p4 _ le_rfl).2
      rw [hφ _ le_rfl, S.clock_zet, hψ] at this
      exact this.le
    · have := (p4 r hr).1
      rw [hφ r hr] at this; exact this.symm
  obtain ⟨k1, k2⟩ := key S S' Tr hψ hΛ
  obtain ⟨ψ', Tr', hψ'⟩ := track_of S'.nice.cont S'.nice.inj S.nice.cont S.nice.inj
    ((trunk_zero S'.nice S'.whole).trans (trunk_zero S.nice S.whole).symm) e1.symm
  have k3 := (key S' S Tr' hψ' fun V k hu hle => by
    obtain ⟨hu', e⟩ := Tr'.first_eq S'.nice.cont S.nice.cont hu hle
    refine (hΛ V k hu' ?_).symm
    rw [e, ← hψ']
    exact Tr'.mono.monotoneOn ⟨zero_le, hle⟩ ⟨zero_le, le_rfl⟩ hle).1
  exact ⟨le_antisymm k1 k3, k2⟩

end CriticalFK.P464
