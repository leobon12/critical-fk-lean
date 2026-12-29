import CriticalFK.P465Stage
import CriticalFK.P465Same2
import CriticalFK.P106Gen
import CriticalFK.S43Statements

/-! P465: **the exploration is a function of the signed loops** (`S44.Q13_layer`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (SignedRecord signedStopPast signedPast CompletedPositive)

variable {h : HField} {g : S05.Geometry} {c : ℝ} {x y : ℂ}

/-- Free times are unbounded. -/
theorem free_large (G : Good h g) (M : ℝ≥0) : ∃ t, M < t ∧ S05.ZeroGap g t ∧ ¬ StartsTour g t := by
  -- the values of the clock at the excursions are countable
  have hc : (range fun j : ℕ => (g.excursion j).elim 0 fun p => g.clock p.1).Countable := countable_range _
  have hu : ¬ (Ioi (g.clock M)).Countable := by
    intro h1
    have h2 : (Ioo ((g.clock M : ℝ≥0) : ℝ) (g.clock M + 1)).Countable := by
      refine (h1.image ((↑) : ℝ≥0 → ℝ)).mono fun r hr => ?_
      exact ⟨⟨r, (g.clock M).2.trans hr.1.le⟩, NNReal.coe_lt_coe.1 hr.1, rfl⟩
    exact absurd h2 (Cardinal.not_countable_real.elim ∘ fun _ => by
      have := (Cardinal.Real.Ioo_countable_iff (x := ((g.clock M : ℝ≥0) : ℝ)) (y := g.clock M + 1)).1 h2
      linarith)
  obtain ⟨u, hu1, hu2⟩ := not_subset.1 fun hs => hu (hc.mono hs)
  obtain ⟨t, ht, e⟩ := clock_onto G.nice G.tour u
  refine ⟨t, ?_, (G.tour.zeroGap_iff t).2 ht, ?_⟩
  · by_contra hn
    have := G.tour.clock.2.1 (not_lt.1 hn)
    rw [e] at this
    exact absurd hu1 (not_lt.2 this)
  · rintro ⟨j, b, hj⟩
    refine hu2 ⟨j, ?_⟩
    simp only [hj, Option.elim]
    exact e

/-- The record of the path up to the time `τ`. -/
def pathUpTo (τ : SignedRecord → ℝ≥0) (e : SignedRecord) : (ℕ → ℂ) × ℝ≥0 :=
  (fun q => e.geometry.full (min (S05.rationalTime q) (τ e)), τ e)

theorem pathUpTo_past (τ : SignedRecord → ℝ≥0) : Measurable[signedStopPast τ] (pathUpTo τ) := by
  let φ : ℝ≥0 × (ℝ≥0 → ℂ × Layer) → (ℕ → ℂ) × ℝ≥0 := fun p => (fun q => (p.2 (S05.rationalTime q)).1, p.1)
  have hφ : Measurable φ := (measurable_pi_iff.2 fun q => ((measurable_pi_apply (S05.rationalTime q)).comp measurable_snd).fst).prodMk
    measurable_fst
  exact fun B hB => ⟨φ ⁻¹' B, hφ hB, rfl⟩

theorem pathUpTo_gen {Ω : Type} [MeasurableSpace Ω] {F : Ω → SignedRecord} (mF : Measurable F)
    (hc : ∀ ω, Continuous (F ω).geometry.full) {τ : SignedRecord → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun ω => pathUpTo τ (F ω) := by
  have mg : Measurable fun ω => (F ω).geometry :=
    (measurable_fst.comp (comap_measurable (fun e : SignedRecord => (e.geometry, e.revealed)))).comp mF
  have mj : Measurable fun p : Ω × ℝ≥0 => (F p.1).geometry.full p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t ω => (F ω).geometry.full t)
      hc (fun t => (P106.measurable_full t).comp mg) |>.comp measurable_swap
  have ht : Measurable fun ω => τ (F ω) := hτ.comp mF
  refine Measurable.prodMk (measurable_pi_iff.2 fun q => ?_) ht
  exact mj.comp (measurable_id.prodMk (measurable_const.min ht))

theorem pathUpTo_meas (hT : Q13_transport) {τ : SignedRecord → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun J => pathUpTo τ (signedExploration c x y J) :=
  pathUpTo_gen (meas_sig hT c x y) (fun J => (steady_signed c x y J).1) hτ

theorem rational_dense : DenseRange S05.rationalTime := by
  refine dense_iff_inter_open.2 fun U hU ⟨t, ht⟩ => ?_
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU t ht
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) < t + ε by linarith)
  have hq : (0 : ℝ) ≤ q := t.2.trans h1.le
  have e : ((S05.rationalTime (Encodable.encode q) : ℝ≥0) : ℝ) = q := by
    unfold S05.rationalTime; rw [Encodable.encodek]; exact Real.coe_toNNReal _ hq
  refine ⟨_, hb ?_, mem_range_self (Encodable.encode q)⟩
  rw [Metric.mem_ball, NNReal.dist_eq, e, abs_lt]
  constructor <;> linarith

/-- A sample at which the times of the grid are unbounded. -/
def Long (ς : ℝ≥0 → SignedRecord → ℝ≥0) (F : SignedRecord) : Prop := ∀ M : ℝ≥0, ∃ n : ℕ, M < ς n F

/-- **The paths up to all times of the grid determine the exploration.** -/
theorem record_determined (hd : GoodMarks x y) {ς : ℝ≥0 → SignedRecord → ℝ≥0} {J J' : Fld dWin}
    (G : Good (chordField c x y J) (signedExploration c x y J).geometry)
    (G' : Good (chordField c x y J') (signedExploration c x y J').geometry) (H : Long ς (signedExploration c x y J))
    (e : ∀ n : ℕ, pathUpTo (ς n) (signedExploration c x y J) = pathUpTo (ς n) (signedExploration c x y J')) :
    signedExploration c x y J = signedExploration c x y J' := by
  have ef : (signedExploration c x y J).geometry.full = (signedExploration c x y J').geometry.full := by
    refine Continuous.ext_on rational_dense G.steady.1 G'.steady.1 ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨n, hn⟩ := H (S05.rationalTime q)
    have e2 : ς n (signedExploration c x y J) = ς n (signedExploration c x y J') := congrArg Prod.snd (e n)
    have e1 := congrFun (congrArg Prod.fst (e n)) q
    simp only [pathUpTo] at e1
    rwa [← e2, min_eq_left hn.le] at e1
  have eg := geometry_determined G.nice G.tour G'.nice G'.tour ef
  have er : (signedExploration c x y J).revealed = (signedExploration c x y J').revealed := by
    rw [revealed_eq hd, revealed_eq hd, eg]
  cases h1 : signedExploration c x y J
  cases h2 : signedExploration c x y J'
  rw [h1, h2] at eg er
  simp_all

/-- Events of countably many observables. -/
theorem pi_events {Ω S E : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E] {P : Measure Ω} {L : Ω → S}
    {X : Ω → ℕ → E} (h : ∀ n, ∀ B : Set E, MeasurableSet B → ∃ C : Set S, MeasurableSet C ∧ ∀ᵐ ω ∂P, X ω n ∈ B ↔ L ω ∈ C)
    (B : Set (ℕ → E)) (hB : MeasurableSet B) : ∃ C : Set S, MeasurableSet C ∧ ∀ᵐ ω ∂P, X ω ∈ B ↔ L ω ∈ C := by
  have hB' := MeasurableSpace.measurableSet_iSup.1 hB
  clear hB
  induction hB' with
  | basic t ht =>
    obtain ⟨n, s, hs, rfl⟩ := ht
    exact h n s hs
  | empty => exact ⟨∅, MeasurableSet.empty, ae_of_all _ fun _ => Iff.rfl⟩
  | compl t _ ih =>
    obtain ⟨C, hC, e⟩ := ih
    exact ⟨Cᶜ, hC.compl, e.mono fun ω h => not_congr h⟩
  | iUnion f _ ih =>
    choose C hC e using ih
    refine ⟨⋃ n, C n, MeasurableSet.iUnion hC, (ae_all_iff.2 e).mono fun ω h => ?_⟩
    simp only [mem_iUnion, h]

theorem ae_long {ς : ℝ≥0 → SignedRecord → ℝ≥0} {P : Measure (Fld dWin)}
    (h1 : ∀ᵐ J ∂P, Good (chordField c x y J) (signedExploration c x y J).geometry)
    (h2 : ∀ᵐ h ∂P, let F := signedExploration c x y h
      StrictMono (fun s => ς s F) ∧ (∀ s, ContinuousWithinAt (fun s => ς s F) (Ici s) s) ∧
      (∀ s, S05.ZeroGap F.geometry (ς s F)) ∧ ∀ t, Free F t → ∀ ε > 0, ∃ s, t < ς s F ∧ ς s F < t + ε) :
    ∀ᵐ J ∂P, Long ς (signedExploration c x y J) := by
  filter_upwards [h1, h2] with J G k M
  obtain ⟨t, h3, h4⟩ := free_large G M
  obtain ⟨s, h5, -⟩ := k.2.2.2 t h4 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge s
  exact ⟨n, h3.trans (h5.trans_le (k.1.monotone hn))⟩

/-- **Every event of the exploration is an event of the two-valued layer**, and the exploration is a Borel function of it.
`Q13_fresh` is not used. -/
theorem Q13_layer_of (h1 : CriticalFK.S44.Q13_transport) (h2 : CriticalFK.S44.CritMap_exists) (h3 : CriticalFK.S44.Q13_trunk)
    (h4 : CriticalFK.S44.Q13_loops) (h5 : CriticalFK.S44.Q13_grid) (h6 : CriticalFK.S43.U6_1a) : CriticalFK.S44.Q13_layer := by
  intro c x y hd
  have hTV : P201.TV := ⟨h6.1, h6.2.1⟩
  obtain ⟨ς, k1, k2⟩ := h5 c x y hd
  have hg := P201.gap_pos
  have i1 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have mL : Measurable (twoValued dWin c (2 * heightGap) (2 * heightGap)) :=
    (hTV.2 dWin round_isDirichletDomain c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).1.1
  have aG := ae_disk (c := c) hTV h1 h2 h3 h4 hd
  obtain ⟨σ, hσ, e⟩ := selection (P := levelLaw c) mL
    (X := fun J (n : ℕ) => pathUpTo (ς n) (signedExploration c x y J))
    (measurable_pi_iff.2 fun n => pathUpTo_meas h1 (k1 n).1.1)
    (pi_events fun n B hB => past_event hTV h1 h2 h3 h4 hd (k1 n).1 (k1 n).2 (pathUpTo_past (ς n))
      (pathUpTo_meas h1 (k1 n).1.1) hB)
    (R := signedExploration c x y) (aG.and (ae_long aG k2))
    (fun J J' p p' e => record_determined hd p.1 p'.1 p.2 fun n => congrFun e n)
  exact ⟨signedExploration c x y ∘ σ, (meas_sig h1 c x y).comp hσ, e⟩

end CriticalFK.P465
