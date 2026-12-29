import CriticalFK.P1171Plan

/-! P1304: `P1171.Gap1`. The selected cell is a.e. a Borel function of the marked sample. For
every slot of the inner system the selection is an explicit Borel event: sides are compared through
the Borel side windows `P202.sw`, the rank is the number of slots and sides, and the height step is
read from the two normalized lifts at one test of mass one. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1304
open S10 P801 P1080 P202 P1171

/-- The inner wall in slot `n`. -/
def inn (n : ℕ) (y : Marked) : S10.Wall := selectedWall y.1.2.1 n

theorem measurable_inn (n : ℕ) : Measurable (inn n) :=
  (P203.measurable_selectedWall n).comp measurable_fst.snd.fst

/-- The inner sample marked at slot `n`. -/
def innPalm (n : ℕ) (y : Marked) : PalmSample := ((y.1.1, y.1.2.1), inn n y)

theorem measurable_innPalm (n : ℕ) : Measurable (innPalm n) :=
  (measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk (measurable_inn n)

theorem measurableSet_occ (n : ℕ) : MeasurableSet {y : Marked | (y.1.2.1 n).isSome} :=
  (P203.measurableSet_wallSlot n).preimage measurable_fst.snd.fst

/-- Slots and sides strictly between the side `s` of slot `n` and the marked side. -/
def btw (t s : Side) (n : ℕ) (y : Marked) : Set (ℕ × Side) :=
  {q | (y.1.2.1 q.1).isSome ∧ sw s (inn n y) ≤ sw q.2 (inn q.1 y) ∧
    ¬ sw q.2 (inn q.1 y) ≤ sw s (inn n y) ∧ sw q.2 (inn q.1 y) ≤ sw t y.2}

theorem measurable_swInn (s : Side) (n : ℕ) : Measurable fun y => sw s (inn n y) :=
  (measurable_sw s).comp (measurable_inn n)

theorem measurable_swOut (t : Side) : Measurable fun y : Marked => sw t y.2 :=
  (measurable_sw t).comp measurable_snd

theorem countable_side : Countable Side :=
  Function.Injective.countable (f := fun s : Side => match s with | .left => 0 | .right => 1)
    (by intro a b h; cases a <;> cases b <;> simp_all)

theorem measurable_btw (t s : Side) (n : ℕ) : Measurable (btw t s n) := by
  refine measurable_set_iff.2 fun q => measurable_mem.2 ?_
  exact (measurableSet_occ q.1).inter
    ((measurableSet_le (measurable_swInn s n) (measurable_swInn q.2 q.1)).inter
      ((measurableSet_le (measurable_swInn q.2 q.1) (measurable_swInn s n)).compl.inter
        (measurableSet_le (measurable_swInn q.2 q.1) (measurable_swOut t))))

/-- The Borel form of "slot `n` is selected". -/
def Good (φ : PlaneTest) (A B : PalmSample → PlaneField) (i : Idx) (n : ℕ) : Set Marked :=
  {y | (y.1.2.1 n).isSome ∧ P209.rp i.2.2.1 ∈ (inn n y).side i.2.1 ∧
    sw i.2.1 (inn n y) ≤ sw i.1 y.2 ∧ (btw i.1 i.2.1 n y).encard = i.2.2.2.1 ∧
    ((inn n y).datum i.2.1 - A (innPalm n y) φ) - (y.2.datum i.1 - B (outerPalm y) φ) =
      (i.2.2.2.2 : ℝ) * (2 * heightGap)}

theorem measurableSet_good (φ : PlaneTest) {A B : PalmSample → PlaneField} (hA : Measurable A)
    (hB : Measurable B) (i : Idx) (n : ℕ) : MeasurableSet (Good φ A B i n) := by
  have := countable_side
  have hφ : Measurable fun h : PlaneField => h φ := LQGMetric.measurable_distOn_apply φ
  have h1 : Measurable fun y => (btw i.1 i.2.1 n y).encard :=
    measurable_encard.comp (measurable_btw i.1 i.2.1 n)
  have h2 : Measurable fun y : Marked =>
      ((inn n y).datum i.2.1 - A (innPalm n y) φ) - (y.2.datum i.1 - B (outerPalm y) φ) :=
    (((P202.measurable_datum i.2.1).comp (measurable_inn n)).sub
      (hφ.comp (hA.comp (measurable_innPalm n)))).sub
    (((P202.measurable_datum i.1).comp measurable_snd).sub
      (hφ.comp (hB.comp measurable_outerPalm)))
  exact (measurableSet_occ n).inter
    (((P209.measurableSet_side _ _).preimage (measurable_inn n)).inter
      ((measurableSet_le (measurable_swInn i.2.1 n) (measurable_swOut i.1)).inter
        ((h1 (measurableSet_singleton _)).inter (h2 (measurableSet_singleton _)))))

variable {p : Bool} {W V : S10.Wall}

theorem sw_le_iff (hW : W.Valid) (hV : V.Valid) (s t : Side) :
    sw s W ≤ sw t V ↔ W.side s ⊆ V.side t := by
  rw [side_subset_iff_plane hW hV, sw_eq hW, sw_eq hV, ← P209.points_sideWindow hW,
    ← P209.points_sideWindow hV]
  rfl

/-- In a valid system a side determines its slot and its name. -/
theorem slot_injective {S : WallSystem} (hS : ValidSystem p S) {n m : ℕ} {s r : Side}
    (hn : S n = some W) (hm : S m = some V) (h : W.side s = V.side r) : n = m ∧ s = r := by
  have hW := valid_of hS ⟨n, hn⟩
  have hV := valid_of hS ⟨m, hm⟩
  have hl : W.loop = V.loop := by
    by_contra hne
    obtain ⟨z, hz⟩ := (trace_connected hW).nonempty
    have h1 : z ∈ closure (V.side r) := h ▸ (P209.sides hW s).clA hz
    have h2 := hS.2.2.2 W V ⟨n, hn⟩ ⟨m, hm⟩ hne
    have h3 : z ∈ V.side r := by
      rcases P1087.univ_of_side hV r z with h3 | h3 | h3
      · exact h3
      · exfalso
        obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 h1 _ (P209.side_open hV r.opp) h3
        exact (P209.sides hV r).disj.le_bot ⟨hx', hx⟩
      · exact (h2.le_bot ⟨hz, h3⟩).elim
    exact (side_disj hW s).le_bot ⟨h.symm ▸ h3, hz⟩
  have hnm := hS.2.1 n m W V hn hm hl
  refine ⟨hnm, ?_⟩
  subst hnm
  obtain rfl : W = V := Option.some.inj (hn.symm.trans hm)
  rcases P209.side_cases r s with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨z, hz⟩ := (P209.sides hW r).connA.nonempty
    exact (P209.sides hW r).disj.le_bot ⟨hz, h1 ▸ h ▸ hz⟩

/-- The rank is the number of slots and sides. -/
theorem encard_btw {y : Marked} (hS : ValidSystem p y.1.2.1) (hV : y.2.Valid) {n : ℕ}
    (hn : (y.1.2.1 n).isSome) (t s : Side) :
    (strictBetween y.1.2.1 y.2 t (inn n y) s).encard = (btw t s n y).encard := by
  have hv : ∀ {m}, (y.1.2.1 m).isSome → (inn m y).Valid := fun hm =>
    valid_of hS ⟨_, P203.occupied_selectedWall hm⟩
  have he : strictBetween y.1.2.1 y.2 t (inn n y) s =
      (fun q : ℕ × Side => (inn q.1 y).side q.2) '' btw t s n y := by
    ext A
    constructor
    · rintro ⟨X, r, ⟨m, hm⟩, rfl, h1, h2⟩
      have hs : (y.1.2.1 m).isSome := by simp [hm]
      have hX : inn m y = X := by simp [inn, selectedWall, hm]
      refine ⟨(m, r), ⟨hs, ?_, ?_, ?_⟩, by simp only [hX]⟩
      · exact (sw_le_iff (hv hn) (hv hs) _ _).2 (hX ▸ h1.subset)
      · exact fun h => h1.not_subset (hX ▸ (sw_le_iff (hv hs) (hv hn) _ _).1 h)
      · exact (sw_le_iff (hv hs) hV _ _).2 (hX ▸ h2)
    · rintro ⟨⟨m, r⟩, ⟨hs, h1, h2, h3⟩, rfl⟩
      exact ⟨inn m y, r, ⟨m, P203.occupied_selectedWall hs⟩, rfl,
        ⟨(sw_le_iff (hv hn) (hv hs) _ _).1 h1,
          fun h => h2 ((sw_le_iff (hv hs) (hv hn) _ _).2 h)⟩,
        (sw_le_iff (hv hs) hV _ _).1 h3⟩
  rw [he]
  refine InjOn.encard_image ?_
  rintro ⟨m, r⟩ hq ⟨m', r'⟩ hq' h
  obtain ⟨h1, h2⟩ := slot_injective hS (P203.occupied_selectedWall hq.1)
    (P203.occupied_selectedWall hq'.1) h
  exact Prod.ext h1 h2

/-- The mean on a side in the canonical lift, from the normalized lift at the wall. -/
theorem realSideMean_rep {J : AuxiliaryField} (hW : W.Valid)
    (hk : LiftAtWall J W (liftAtWall J W)) {φ : PlaneTest} (hφ : mass φ = 1) (s : Side) :
    realSideMean J.rep W s = W.datum s + (J.rep φ - liftAtWall J W φ) := by
  have h := (P205.actualLevel_eq hW (Lib.N21_2.reduce_rep commonPeriod_pos J) hk hφ).2
  unfold realSideMean S10.Wall.datum
  rw [h]
  simp only [sideHeight]
  ring

/-- On good samples the Borel event is the selection of slot `n`. -/
theorem good_iff {y : Marked} {φ : PlaneTest} (hφ : mass φ = 1) {A B : PalmSample → PlaneField}
    (hS : ValidSystem p y.1.2.1) (hV : y.2.Valid)
    (hA : ∀ W, Occurs y.1.2.1 W → A ((y.1.1, y.1.2.1), W) = liftAtWall y.1.1 W ∧
      LiftAtWall y.1.1 W (liftAtWall y.1.1 W))
    (hB : B (outerPalm y) = liftAtWall y.1.1 y.2 ∧ LiftAtWall y.1.1 y.2 (liftAtWall y.1.1 y.2))
    (i : Idx) (n : ℕ) :
    y ∈ Good φ A B i n ↔ (y.1.2.1 n).isSome ∧ Selects i y (inn n y) := by
  by_cases hn : (y.1.2.1 n).isSome
  swap
  · exact ⟨fun h => (hn h.1).elim, fun h => (hn h.1).elim⟩
  have hocc : Occurs y.1.2.1 (inn n y) := ⟨n, P203.occupied_selectedWall hn⟩
  have hW := valid_of hS hocc
  have hm : realSideMean y.1.1.rep (inn n y) i.2.1 - realSideMean y.1.1.rep y.2 i.1 =
      ((inn n y).datum i.2.1 - A (innPalm n y) φ) - (y.2.datum i.1 - B (outerPalm y) φ) := by
    have e : A (innPalm n y) = liftAtWall y.1.1 (inn n y) := (hA _ hocc).1
    rw [realSideMean_rep hW (hA _ hocc).2 hφ, realSideMean_rep hV hB.2 hφ, e, hB.1]
    ring
  unfold Good Selects
  rw [mem_ofPred_eq, sw_le_iff hW hV, ← encard_btw hS hV hn, ← hm]
  exact ⟨fun h => ⟨hn, hocc, h.2⟩, fun h => ⟨hn, h.2.2⟩⟩

/-- There is a first good slot, or none at all. -/
theorem pick (G : ℕ → Set Marked) (y : Marked) : ∃ n, y ∈ G n ∨ ∀ m, y ∉ G m := by
  by_cases h : ∃ n, y ∈ G n
  · exact h.imp fun _ => Or.inl
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

/-- The Borel version of the selected cell: the side window at the first good slot. -/
def cellOf (G : ℕ → Set Marked) (s : Side) (y : Marked) : Window :=
  if ∀ m, y ∉ G m then ⊥ else sw s (inn (Nat.find (pick G y)) y)

theorem measurable_cellOf {G : ℕ → Set Marked} (hG : ∀ n, MeasurableSet (G n)) (s : Side) :
    Measurable (cellOf G s) := by
  have h0 : MeasurableSet {y | ∀ m, y ∉ G m} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun m => (hG m).compl
  exact Measurable.ite h0 measurable_const
    (Measurable.find (f := fun n y => sw s (inn n y))
      (p := fun n y => y ∈ G n ∨ ∀ m, y ∉ G m) (fun n => measurable_swInn s n)
      (fun n => (hG n).union h0) (pick G))

/-- **`P1171.Gap1`.** -/
theorem Gap1_of : CriticalFK.P1171.Gap1 := by
  intro hF p Q R K L hP i
  obtain ⟨φ, hφ⟩ := P205.exists_unit
  obtain ⟨A, hA, heA⟩ := P1013.exists_measurable_lift hP.prelimQ
  obtain ⟨B, hB, heB⟩ := P1013.exists_measurable_lift hP.prelimR
  let G := Good φ A B i
  refine ⟨cellOf G i.2.1, measurable_cellOf (measurableSet_good φ hA hB i) _, ?_⟩
  have h1 := ae_inner hP (A := fun x => ValidSystem p x.2)
    (hP.prelimQ.2.2.1.mono fun _ h => h.1)
  have h2 := ae_inner hP (A := fun x => ∀ W, Occurs x.2 W → A (x, W) = liftAtWall x.1 W ∧
      LiftAtWall x.1 W (liftAtWall x.1 W))
    (P1013.ae_wallCampbell_iff.1 (heA.and hP.prelimQ.2.2.2.2.2.2.1))
  have h3 := ae_outer hP (heB.and hP.prelimR.2.2.2.2.2.2.1)
  filter_upwards [h1, h2, h3, outer_facts hF hP] with y hS hAy hBy hT
  have hV := valid_of hT.1 hT.2.1
  have hiff : ∀ n, y ∈ G n ↔ (y.1.2.1 n).isSome ∧ Selects i y (inn n y) :=
    good_iff hφ hS hV hAy hBy i
  by_cases h : ∀ m, y ∉ G m
  · rw [cellOf, ite_eq_left h]
    rcases selCell_cases i y with h0 | ⟨W, hW, -⟩
    · exact h0
    · exfalso
      obtain ⟨m, hm⟩ := hW.1
      have hX : inn m y = W := by simp [inn, selectedWall, hm]
      exact h m ((hiff m).2 ⟨by simp [hm], hX ▸ hW⟩)
  · rw [cellOf, ite_eq_right h]
    obtain ⟨-, hs⟩ := (hiff _).1 ((Nat.find_spec (pick G y)).resolve_right h)
    rcases selCell_cases i y with h0 | ⟨W, hW, he⟩
    · exfalso
      have hex : ∃ W, Selects i y W := ⟨_, hs⟩
      rw [selCell, dite_eq_left hex] at h0
      obtain ⟨z, hz⟩ := sideWindow_nonempty (valid_of hS hex.choose_spec.1) i.2.1
      have hz' : z ∈ points (⊥ : Window) := h0 ▸ hz
      exact hz'
    · rw [he, sw_eq (valid_of hS hs.1)]
      exact sideWindow_congr (side_unique hS hV hW.1 hs.1 hW.2.1 hs.2.1 hW.2.2.1 hs.2.2.1
        (hW.2.2.2.1.trans hs.2.2.2.1.symm))

#print axioms Gap1_of

end CriticalFK.P1304
