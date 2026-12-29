import CriticalFK.S44StatementsMap
import CriticalFK.P212Local
import IGBlueprint.Lib.N14_3Recovery
import IGBlueprint.Lib.N79_1RulNulJor

/-! P465, the full path determines the exploration, 1: the tours. Two fields whose explorations have the same full path have the same
excursions. Reason: before a loop is traced, the full path is never on this loop (`never_before`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44

/-- What is used of one sample: `Q13_trunk` and `Q13_loops`. -/
structure Nice (h : HField) : Prop where
  cont : Continuous (trunkAt h)
  inj : Function.Injective (trunkAt h)
  simple : (line h).Simple
  fin : (line h).finish = pole
  conn : ∀ n, S10.CellIndex dWin (loopLayer h) n → IsConnected (points (S10.cell dWin (loopLayer h) n))
  inside : ∀ n, S10.CellIndex dWin (loopLayer h) n → closure (points (S10.cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D
  sep : ∀ n m, S10.CellIndex dWin (loopLayer h) n → S10.CellIndex dWin (loopLayer h) m → n ≠ m →
    Disjoint (closure (points (S10.cell dWin (loopLayer h) n))) (closure (points (S10.cell dWin (loopLayer h) m)))

theorem ae_nice (h1 : Q13_trunk) (h2 : Q13_loops) : ∀ᵐ h ∂zeroLaw, Nice h := by
  filter_upwards [h1.2.2.2, h2.2] with h a b
  exact ⟨a.2.2.1, a.2.2.2.1, a.1.1, a.1.2.1.2.1, b.1.2.2.1, fun n hn => (b.2.1 n hn).2.2, b.2.2.1⟩

/-! ## The chart -/

theorem ne_one {w : ℂ} (hw : w ∈ IGBlueprint.D) : (1 : ℂ) - w ≠ 0 := by
  intro e
  have : w = 1 := (sub_eq_zero.1 e).symm
  subst this
  simp [IGBlueprint.D] at hw

theorem toHalf_cont : ContinuousOn toHalf IGBlueprint.D := by
  unfold toHalf
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ne_one hw

theorem back_toHalf {w : ℂ} (hw : w ∈ IGBlueprint.D) : toHalf w + 2 * Complex.I ≠ 0 ∧
    (toHalf w - 2 * Complex.I) / (toHalf w + 2 * Complex.I) = w := by
  have h1 := ne_one hw
  have hI := Complex.I_ne_zero
  have e : toHalf w + 2 * Complex.I = 4 * Complex.I / (1 - w) := by unfold toHalf; field_simp; ring
  have e' : toHalf w - 2 * Complex.I = 4 * Complex.I * w / (1 - w) := by unfold toHalf; field_simp; ring
  have h2 : toHalf w + 2 * Complex.I ≠ 0 := by rw [e]; exact div_ne_zero (by simp) h1
  refine ⟨h2, ?_⟩
  rw [div_eq_iff h2, e, e']; ring

theorem toHalf_inj : InjOn toHalf IGBlueprint.D := fun w hw w' hw' e => by
  rw [← (back_toHalf hw).2, ← (back_toHalf hw').2, e]

theorem open_half {U : Set ℂ} (hU : IsOpen U) (hD : U ⊆ IGBlueprint.D) : IsOpen (toHalf '' U) := by
  have e : toHalf '' U = {z | z + 2 * Complex.I ≠ 0} ∩ (fun z => (z - 2 * Complex.I) / (z + 2 * Complex.I)) ⁻¹' U := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := back_toHalf (hD hw)
      exact ⟨h1, by rw [mem_preimage, h2]; exact hw⟩
    · rintro ⟨h1, h2⟩; exact ⟨_, h2, toHalf_inv h1⟩
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun (by fun_prop) (by fun_prop)) hU
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hz

/-! ## Rings -/

variable {h h' : HField} {g g' : S05.Geometry} {n m : ℕ} {a b a' b' s t : ℝ≥0}

theorem Nice.clos (H : Nice h) (hn : S10.CellIndex dWin (loopLayer h) n) :
    closure (filling h n) = toHalf '' closure (points (S10.cell dWin (loopLayer h) n)) ∧
      Bornology.IsBounded (filling h n) := by
  have hD := H.inside n hn
  have hb : Bornology.IsBounded (points (S10.cell dWin (loopLayer h) n)) :=
    Metric.isBounded_ball.subset (subset_closure.trans hD)
  have hc := hb.isCompact_closure.image_of_continuousOn (toHalf_cont.mono hD)
  refine ⟨subset_antisymm (closure_minimal (image_mono subset_closure) hc.isClosed) (toHalf_cont.mono hD).image_closure,
    hc.isBounded.subset (image_mono subset_closure)⟩

theorem Nice.same (H : Nice h) (hn : Met h n) (hm : Met h m) {z : ℂ} (h1 : z ∈ ring h n) (h2 : z ∈ ring h m) :
    n = m := by
  by_contra hne
  have a1 : z ∈ closure (filling h n) := frontier_subset_closure h1
  have a2 : z ∈ closure (filling h m) := frontier_subset_closure h2
  rw [(H.clos hn.1).1] at a1
  rw [(H.clos hm.1).1] at a2
  obtain ⟨w, hw, e⟩ := a1
  obtain ⟨w', hw', e'⟩ := a2
  have : w = w' := toHalf_inj (H.inside n hn.1 hw) (H.inside m hm.1 hw') (e.trans e'.symm)
  exact disjoint_left.1 (H.sep n m hn.1 hm.1 hne) hw (this ▸ hw')

theorem Nice.contact_mem (H : Nice h) (hn : Met h n) : trunkAt h (contact h n) ∈ ring h n :=
  (isClosed_frontier.preimage H.cont).csInf_mem hn.2 (OrderBot.bddBelow _)

/-! ## Tours of one geometry -/

/-- `(a,b)` is an excursion. -/
def Ex (g : S05.Geometry) (a b : ℝ≥0) : Prop := ∃ j, g.excursion j = some (a, b)

theorem ex_tour (G : IsTour h g) (e : Ex g a b) : ∃ n, Met h n ∧ Tours h g n a b := G.tours _ a b e.choose_spec

theorem on_ring (T : Tours h g n a b) (ht : t ∈ Icc a b) : g.full t ∈ ring h n := T.onto ▸ mem_image_of_mem _ ht

theorem ex_unique (H : Nice h) (G : IsTour h g) (e : Ex g a b) (e' : Ex g a' b') (hn : Met h n) (hm : Met h m)
    (T : Tours h g n a b) (T' : Tours h g m a' b') {z : ℂ} (h1 : z ∈ ring h n) (h2 : z ∈ ring h m) : a = a' ∧ b = b' := by
  obtain rfl := H.same hn hm h1 h2
  obtain ⟨i, hi⟩ := e
  obtain ⟨j, hj⟩ := e'
  have : i = j := (G.all n hn).unique ⟨a, b, hi, T⟩ ⟨a', b', hj, T'⟩
  subst this
  rw [hi] at hj
  simpa using hj

/-- An excursion which has a time in common with the closed excursion `[a,b]` is this one. -/
theorem ex_same (H : Nice h) (G : IsTour h g) (e : Ex g a b) (e' : Ex g a' b') (h1 : t ∈ Icc a b) (h2 : t ∈ Icc a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨n, hn, T⟩ := ex_tour G e
  obtain ⟨m, hm, T'⟩ := ex_tour G e'
  exact ex_unique H G e e' hn hm T T' (on_ring T h1) (on_ring T' h2)

theorem start_off (H : Nice h) (G : IsTour h g) (e : Ex g a b) : ¬ InTour g a := by
  rintro ⟨j, a', b', hj, hI⟩
  obtain ⟨n, hn, T⟩ := ex_tour G e
  exact hI.1.ne (ex_same H G e ⟨j, hj⟩ ⟨le_rfl, T.lt.le⟩ (Ioo_subset_Icc_self hI)).1.symm

/-- **Before the tour the full path is not on the loop.** -/
theorem never_before (H : Nice h) (G : IsTour h g) (e : Ex g a b) (hn : Met h n) (T : Tours h g n a b) (hs : s < a) :
    g.full s ∉ ring h n := by
  intro hm
  by_cases hI : InTour g s
  · obtain ⟨j, a', b', hj, hI⟩ := hI
    obtain ⟨m, hm', T'⟩ := G.tours j a' b' hj
    obtain ⟨rfl, -⟩ := ex_unique H G e ⟨j, hj⟩ hn hm' T T' hm (on_ring T' (Ioo_subset_Icc_self hI))
    exact lt_asymm hs hI.1
  · have e1 := (G.off s hI).1
    rw [G.trunk] at e1
    rw [e1] at hm
    have h1 : contact h n ≤ g.clock s := csInf_le (OrderBot.bddBelow _) hm
    have h2 : g.clock s ≤ g.clock a := G.clock.2.1 hs.le
    have h3 := T.still a ⟨le_rfl, T.lt.le⟩
    obtain ⟨j, a', b', hj, k1, k2⟩ := G.pause s a hs (le_antisymm h2 (h3 ▸ h1))
    obtain ⟨rfl, -⟩ := ex_same H G e ⟨j, hj⟩ (t := a) ⟨le_rfl, T.lt.le⟩ ⟨k1.trans hs.le, k2⟩
    exact absurd hs (not_lt.2 k1)

/-! ## Two geometries with the same path -/

theorem ex_sub (H : Nice h) (G : IsTour h g) (H' : Nice h') (G' : IsTour h' g') (ef : g.full = g'.full) (e : Ex g a b) :
    Ex g' a b := by
  obtain ⟨n, hn, T⟩ := ex_tour G e
  have hab := T.lt
  have hc := T.closed
  -- inside one tour of `g'` the two ends must be its ends
  have key : ∀ {a' b' : ℝ≥0}, Ex g' a' b' → a' ≤ a → b ≤ b' → a = a' ∧ b = b' := by
    intro a' b' e' h1 h2
    obtain ⟨m, hm, T'⟩ := ex_tour G' e'
    rw [ef] at hc
    rcases h2.lt_or_eq with k | k
    · exact absurd (T'.once ⟨h1, hab.trans k⟩ ⟨h1.trans hab.le, k⟩ hc) hab.ne
    · refine ⟨?_, k⟩
      rw [k, ← T'.closed] at hc
      exact T'.once ⟨h1, hab.trans_le h2⟩ ⟨le_rfl, T'.lt⟩ hc
  by_cases ha : InTour g' a
  · exfalso
    obtain ⟨j, a', b', hj, hI⟩ := ha
    obtain ⟨m, hm, T'⟩ := G'.tours j a' b' hj
    rcases le_or_gt b b' with k | k
    · exact hI.1.ne (key ⟨j, hj⟩ hI.1.le k).1.symm
    · refine never_before H G e hn T hI.1 ?_
      rw [ef, T'.closed, ← ef]
      exact on_ring T ⟨hI.2.le, k.le⟩
  by_cases hb : InTour g' b
  · exfalso
    obtain ⟨j, a', b', hj, hI⟩ := hb
    obtain ⟨m, hm, T'⟩ := G'.tours j a' b' hj
    rcases le_or_gt a' a with k | k
    · exact hI.2.ne (key ⟨j, hj⟩ k hI.2.le).2
    · refine never_before H' G' ⟨j, hj⟩ hm T' k ?_
      rw [← ef, hc, ef]
      exact on_ring T' (Ioo_subset_Icc_self hI)
  · have e1 := (G'.off a ha).1
    have e2 := (G'.off b hb).1
    rw [G'.trunk] at e1 e2
    have e3 : g'.clock a = g'.clock b := H'.inj (by rw [← e1, ← e2, ← ef]; exact hc)
    obtain ⟨j, a', b', hj, k1, k2⟩ := G'.pause a b hab e3
    obtain ⟨rfl, rfl⟩ := key ⟨j, hj⟩ k1 k2
    exact ⟨j, hj⟩

theorem exc_sub (H : Nice h) (G : IsTour h g) (H' : Nice h') (G' : IsTour h' g') (ef : g.full = g'.full) {j : ℕ}
    {p : ℝ≥0 × ℝ≥0} (e : g.excursion j = some p) : g'.excursion j = some p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨i, hi⟩ := ex_sub H G H' G' ef ⟨j, e⟩
  obtain ⟨h1, h2⟩ := G.names j a b e
  obtain ⟨h3, h4⟩ := G'.names i a b hi
  rcases lt_trichotomy i j with l | rfl | l
  · exact absurd h3 (h2 i l)
  · exact hi
  · exact absurd h1 (h4 j l)

theorem exc_eq (H : Nice h) (G : IsTour h g) (H' : Nice h') (G' : IsTour h' g') (ef : g.full = g'.full) :
    g.excursion = g'.excursion := by
  funext j
  exact Option.ext fun p => ⟨exc_sub H G H' G' ef, exc_sub H' G' H G ef.symm⟩

theorem inTour_congr (e : g.excursion = g'.excursion) (t : ℝ≥0) : InTour g t ↔ InTour g' t := by
  unfold InTour; rw [e]

/-- The true driver is a function of the path. -/
theorem driver_eq (G : IsTour h g) (G' : IsTour h' g') (ef : g.full = g'.full) : g.driver = g'.driver := by
  let S : S05.Geometry → Stage := fun g => ⟨⟨g.driver, fun _ _ _ => 0, ⊤⟩, g.full⟩
  have gen : ∀ {h g}, IsTour h g → (S g).generated := fun {h g} G =>
    ⟨G.trace, fun t _ => G.full.2 t, fun t ht => absurd ht (by simp [S]), fun _ => G.far⟩
  refine Lib.N14_3.driver_eq_of_path_eq (a := S g) (b := S g') (gen G) (gen G') rfl rfl G.driver.1 G'.driver.1
    G.driver.2 G'.driver.2 ?_
  have : (S g).fromTime = (S g').fromTime := by
    funext u; simp only [Stage.fromTime, Stage.endPoint, S, ef]
  unfold Stage.path; rw [this]

end CriticalFK.P465
