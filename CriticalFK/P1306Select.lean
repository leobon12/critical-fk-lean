import CriticalFK.P1306Count
import CriticalFK.P1305Small

/-! P1306: the event of the selected cell as a null measurable set of triples, and the facts which
hold at almost every triple. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1306
open S10 P801 P1080 P202 P1171 P1304
open P1081 (countedKernel)

variable {p : Bool} {Q R : Measure WallSample} {K L : Kernel AuxiliaryField WallSystem}

theorem sigmaFinite_mark (hP : Pair p Q R K L) : SigmaFinite (pairMark K L) := by
  have := sigmaFinite_shape hP
  exact SigmaFinite.of_map (pairMark K L) measurable_snd.aemeasurable this

/-- What is used of a triple. -/
structure Nice (s : Side) (φ : PlaneTest) (x : Triple) : Prop where
  inner : x.2.1.Valid
  outer : x.2.2.Valid
  innerLift : LiftAtWall x.1 x.2.1 (liftAtWall x.1 x.2.1)
  outerLift : LiftAtWall x.1 x.2.2 (liftAtWall x.1 x.2.2)
  tends : tsupport φ ⊆ points (sw s x.2.1) →
    Tendsto (fun j => cis ((liftAtWall x.1 x.2.1 -
      (proj (num s φ j x.2.1)).map (liftAtWall x.1 x.2.1)) φ)) atTop
      (𝓝 (cis (x.2.1.datum s * mass φ)))

theorem occurs_inn {y : Marked} {n : ℕ} (hn : (y.1.2.1 n).isSome) : Occurs y.1.2.1 (inn n y) :=
  ⟨n, P203.occupied_selectedWall hn⟩

theorem ae_nice (hF : S43.U6_1a) (hP : Pair p Q R K L) (s : Side) (φ : PlaneTest) :
    ∀ᵐ x ∂pairInt K L, Nice s φ x := by
  have := hP.markovK
  have := hP.markovL
  have := sigmaFinite_mark hP
  obtain ⟨A, hA, heA⟩ := P1013.exists_measurable_lift hP.prelimQ
  have h1 := ae_inner hP (A := fun x => ValidSystem p x.2) (hP.prelimQ.2.2.1.mono fun _ h => h.1)
  have h2 := ae_inner hP (P1013.ae_wallCampbell_iff.1 (heA.and
    (hP.prelimQ.2.2.2.2.2.2.1.and (ae_kept_tends hP.prelimQ hA heA
      (P1305.small_loops hF hP.prelimQ hP.gibbsQ) s φ))))
  have h3 := ae_outer hP (A := fun x => LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2))
    hP.prelimR.2.2.2.2.2.2.1
  refine ae_pairInt ?_
  filter_upwards [h1, h2, h3, outer_facts hF hP] with y a b c d n hn
  obtain ⟨b1, b2, b3⟩ := b _ (occurs_inn hn)
  refine ⟨valid_of a (occurs_inn hn), valid_of d.1 d.2.1, b2, c, fun hφ => ?_⟩
  have b4 := b3 hφ
  rwa [b1] at b4

/-- The set of triples. -/
def Sel (φ₁ : PlaneTest) (i : Idx) (B : Set (S10.Wall × Window)) : Set Triple :=
  {x | Ev φ₁ i x.2.1 x.2.2 (liftAtWall x.1 x.2.1) (liftAtWall x.1 x.2.2) ∧
    (x.2.2, sw i.2.1 x.2.1) ∈ B}

/-- The slot `n` holds the inner wall of the cell. -/
def Slot (E : Marked → Window) (s : Side) (B : Set (S10.Wall × Window)) (n : ℕ) : Set Marked :=
  {y | (y.1.2.1 n).isSome ∧ (y.2, E y) ∈ B ∧ E y ≤ sw s (inn n y) ∧ sw s (inn n y) ≤ E y}

theorem measurableSet_slotE {E : Marked → Window} (hE : Measurable E) (s : Side)
    {B : Set (S10.Wall × Window)} (hB : MeasurableSet B) (n : ℕ) : MeasurableSet (Slot E s B n) :=
  (measurableSet_occ n).inter (((measurable_snd.prodMk hE) hB).inter
    ((measurableSet_le hE (measurable_swInn s n)).inter (measurableSet_le (measurable_swInn s n) hE)))

/-- At almost every sample: membership in slots, uniqueness of the slot, and existence. -/
theorem ae_slot (hF : S43.U6_1a) (hP : Pair p Q R K L) {φ₁ : PlaneTest} (hφ₁ : mass φ₁ = 1)
    (i : Idx) {E : Marked → Window} (hEe : ∀ᵐ y ∂pairMark K L, E y = selCell i y)
    (B : Set (S10.Wall × Window)) :
    ∀ᵐ y ∂pairMark K L,
      (∀ n, (y.1.2.1 n).isSome → (y ∈ Slot E i.2.1 B n ↔ tri n y ∈ Sel φ₁ i B)) ∧
      (∀ n m, y ∈ Slot E i.2.1 B n → y ∈ Slot E i.2.1 B m → n = m) ∧
      ((y.2, E y) ∈ B → (points (E y)).Nonempty → ∃ n, y ∈ Slot E i.2.1 B n) := by
  obtain ⟨LQ, hLQ, heQ, hTQ, -⟩ := hP.gibbsQ.2
  have h1 := ae_inner hP (A := fun x => ValidSystem p x.2) (hP.prelimQ.2.2.1.mono fun _ h => h.1)
  have h2 := ae_inner hP (P1013.ae_wallCampbell_iff.1 (heQ.and
    (hP.prelimQ.2.2.2.2.2.2.1.and hTQ)))
  have h3 := ae_outer hP (A := fun x => LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2))
    hP.prelimR.2.2.2.2.2.2.1
  filter_upwards [h1, h2, h3, outer_facts hF hP, hEe] with y hS b c d he
  have hV := valid_of d.1 d.2.1
  have hsel : ∀ n, (y.1.2.1 n).isSome → (Selects i y (inn n y) ↔
      Ev φ₁ i (inn n y) y.2 (liftAtWall y.1.1 (inn n y)) (liftAtWall y.1.1 y.2)) := fun n hn => by
    obtain ⟨b1, b2, b3⟩ := b _ (occurs_inn hn)
    refine selects_iff hφ₁ hS hV (occurs_inn hn) b2 c (fun s => ?_) i
    have b4 := b3 s
    rwa [b1] at b4
  have hcell : ∀ n, (y.1.2.1 n).isSome → Selects i y (inn n y) → E y = sw i.2.1 (inn n y) := by
    intro n hn hs
    rw [he]
    rcases selCell_cases i y with h0 | ⟨W, hW, h0⟩
    · exfalso
      have hex : ∃ W, Selects i y W := ⟨_, hs⟩
      rw [selCell, dite_eq_left hex] at h0
      obtain ⟨z, hz⟩ := sideWindow_nonempty (valid_of hS hex.choose_spec.1) i.2.1
      have hz' : z ∈ points (⊥ : Window) := h0 ▸ hz
      exact hz'
    · rw [h0, sw_eq (valid_of hS hs.1)]
      exact sideWindow_congr (side_unique hS hV hW.1 hs.1 hW.2.1 hs.2.1 hW.2.2.1 hs.2.2.1
        (hW.2.2.2.1.trans hs.2.2.2.1.symm))
  have hsame : ∀ n m, (y.1.2.1 n).isSome → (y.1.2.1 m).isSome →
      sw i.2.1 (inn n y) = sw i.2.1 (inn m y) → n = m := fun n m hn hm h => by
    have a1 := valid_of hS (occurs_inn hn)
    have a2 := valid_of hS (occurs_inn hm)
    exact (slot_injective hS (P203.occupied_selectedWall hn) (P203.occupied_selectedWall hm)
      (((sw_le_iff a1 a2 _ _).1 h.le).antisymm ((sw_le_iff a2 a1 _ _).1 h.ge))).1
  refine ⟨fun n hn => ⟨fun h => ?_, fun h => ?_⟩, fun n m hn hm => ?_, fun hB hne => ?_⟩
  · have hEq : E y = sw i.2.1 (inn n y) := le_antisymm h.2.2.1 h.2.2.2
    refine ⟨(hsel n hn).1 ?_, by show (y.2, sw i.2.1 (inn n y)) ∈ B; rw [← hEq]; exact h.2.1⟩
    rcases selCell_cases i y with h0 | ⟨W, hW, h0⟩
    · exfalso
      obtain ⟨z, hz⟩ := sideWindow_nonempty (valid_of hS (occurs_inn hn)) i.2.1
      rw [← sw_eq (valid_of hS (occurs_inn hn)), ← hEq, he, h0] at hz
      exact hz
    · obtain ⟨m, hm⟩ := hW.1
      have hms : (y.1.2.1 m).isSome := by simp [hm]
      have hX : inn m y = W := by simp [inn, selectedWall, hm]
      have : n = m := hsame n m hn hms (by
        rw [← hEq, he, h0, hX, sw_eq (valid_of hS hW.1)])
      rw [this, hX]; exact hW
  · have hEq := hcell n hn ((hsel n hn).2 h.1)
    refine ⟨hn, ?_, hEq.le, hEq.ge⟩
    rw [hEq]; exact h.2
  · exact hsame n m hn.1 hm.1 ((le_antisymm hn.2.2.2 hn.2.2.1).trans (le_antisymm hm.2.2.1 hm.2.2.2))
  · rcases selCell_cases i y with h0 | ⟨W, hW, h0⟩
    · rw [he, h0] at hne
      obtain ⟨z, hz⟩ := hne
      exact (hz : z ∈ points (⊥ : Window)).elim
    · obtain ⟨m, hm⟩ := hW.1
      have hms : (y.1.2.1 m).isSome := by simp [hm]
      have hX : inn m y = W := by simp [inn, selectedWall, hm]
      have hEq := hcell m hms (hX.symm ▸ hW)
      exact ⟨m, hms, hB, hEq.le, hEq.ge⟩

/-- **The counted samples of the cell, read as triples.** -/
theorem exists_readout (hF : S43.U6_1a) (hP : Pair p Q R K L) {φ₁ : PlaneTest} (hφ₁ : mass φ₁ = 1)
    (i : Idx) {E : Marked → Window} (hE : Measurable E)
    (hEe : ∀ᵐ y ∂pairMark K L, E y = selCell i y) {B : Set (S10.Wall × Window)}
    (hB : MeasurableSet B) (hne : ∀ y : Marked, (y.2, E y) ∈ B → (points (E y)).Nonempty) :
    NullMeasurableSet (Sel φ₁ i B) (pairInt K L) ∧
    ∃ r : Marked → Triple, Measurable r ∧
      ((pairMark K L).restrict {y | (y.2, E y) ∈ B}).map r = (pairInt K L).restrict (Sel φ₁ i B) ∧
      ∀ᵐ y ∂(pairMark K L).restrict {y | (y.2, E y) ∈ B},
        (r y).1 = y.1.1 ∧ (r y).2.2 = y.2 ∧ sw i.2.1 (r y).2.1 = E y := by
  have := hP.markovK
  have := hP.markovL
  have := sigmaFinite_mark hP
  let := marked_standardBorel
  let := P204.wall_measurableEq
  have := marked_nonempty
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have hsl := ae_slot hF hP hφ₁ i hEe B
  have hG := measurableSet_slotE hE i.2.1 hB
  have hA : MeasurableSet {y : Marked | (y.2, E y) ∈ B} := (measurable_snd.prodMk hE) hB
  have hnull : NullMeasurableSet (Sel φ₁ i B) (pairInt K L) := by
    rw [pairInt_eq, ← aemeasurable_indicator_const_iff (1 : ℝ≥0∞), aemeasurable_sum_measure_iff]
    intro n
    rw [aemeasurable_indicator_const_iff]
    refine null_of_factor (measurable_tri n) (hG n) ?_
    rw [ae_restrict_iff' (measurableSet_occ n)]
    exact hsl.mono fun y hy hn => hy.1 n hn
  have hex : ∀ y, ∃ n, y ∈ Slot E i.2.1 B n ∨ ∀ m, y ∉ Slot E i.2.1 B m := pick _
  have h0 : MeasurableSet {y | ∀ m, y ∉ Slot E i.2.1 B m} := by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun m => (hG m).compl
  let r : Marked → Triple := fun y => tri (Nat.find (hex y)) y
  have hr : Measurable r := Measurable.find (f := fun n y => tri n y)
    (p := fun n y => y ∈ Slot E i.2.1 B n ∨ ∀ m, y ∉ Slot E i.2.1 B m) measurable_tri
    (fun n => (hG n).union h0) hex
  have hrn : ∀ᵐ y ∂pairMark K L, ∀ n, y ∈ Slot E i.2.1 B n → r y = tri n y := by
    filter_upwards [hsl] with y hy n hn
    have h1 := (Nat.find_spec (hex y)).resolve_right fun h => h n hn
    exact congrArg (fun m => tri m y) (hy.2.1 _ _ h1 hn)
  refine ⟨hnull, r, hr, Measure.ext_of_lintegral _ fun F hFm => ?_, ?_⟩
  · have hcov : ({y : Marked | (y.2, E y) ∈ B} : Set Marked) =ᵐ[pairMark K L] ⋃ n, Slot E i.2.1 B n := by
      filter_upwards [hsl] with y hy
      refine propext ⟨fun h => mem_iUnion.2 (hy.2.2 h (hne y h)), fun h => ?_⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 h
      exact hn.2.1
    have hd : Pairwise (Function.onFun (AEDisjoint (pairMark K L)) (Slot E i.2.1 B)) := fun n m hnm => by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hsl] with y hy h
      exact hnm (hy.2.1 n m h.1 h.2)
    rw [lintegral_map hFm hr, setLIntegral_congr hcov,
      lintegral_iUnion₀ (fun n => (hG n).nullMeasurableSet) hd, ← lintegral_indicator₀ hnull]
    have hi : AEMeasurable ((Sel φ₁ i B).indicator F) (pairInt K L) := hFm.aemeasurable.indicator₀ hnull
    rw [pairInt_eq] at hi ⊢
    rw [lintegral_sum_measure]
    congr 1
    funext n
    rw [lintegral_map' (aemeasurable_sum_measure_iff.1 hi n) (measurable_tri n).aemeasurable,
      ← lintegral_indicator (measurableSet_occ n), ← lintegral_indicator (hG n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hsl, hrn] with y hy hy'
    by_cases hn : (y.1.2.1 n).isSome
    · rw [indicator_of_mem (show y ∈ {y : Marked | (y.1.2.1 n).isSome} from hn)]
      by_cases hs : y ∈ Slot E i.2.1 B n
      · rw [indicator_of_mem hs, indicator_of_mem ((hy.1 n hn).1 hs), hy' n hs]
      · rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs ((hy.1 n hn).2 h)]
    · rw [indicator_of_notMem (show y ∉ {y : Marked | (y.1.2.1 n).isSome} from hn),
        indicator_of_notMem fun h => hn h.1]
  · rw [ae_restrict_iff' hA]
    filter_upwards [hsl, hrn] with y hy hy' h
    obtain ⟨n, hn⟩ := hy.2.2 h (hne y h)
    rw [hy' n hn]
    exact ⟨rfl, rfl, le_antisymm hn.2.2.2 hn.2.2.1⟩

end CriticalFK.P1306
