import CriticalFK.P1963Bit
import CriticalFK.P1963Flag
import CriticalFK.P1963Camp
import CriticalFK.P1963Slots

/-! P1963, part 11 (no measures): **the painted field shows coin and centred fields of the counted wall** (`painted`), by the Borel reader `rdr`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 S11 P223 P1942 P705
open ST3 (Loop)
open I01 (wallBlue flipSample)

theorem cen_same {W V : S10.Wall} (e : SameWall W V) (h : PlaneField) : cen W h = cen V h ∧ sideOf W = sideOf V ∧ ∀ s, W.datum s = V.datum s := by
  obtain ⟨e1, e2, e3⟩ := e
  have a : sideOf W = sideOf V := by funext c; unfold sideOf; rw [e2]
  have b : ∀ s, W.datum s = V.datum s := fun s => by unfold Wall.datum; rw [e3]
  refine ⟨?_, a, b⟩
  funext c; unfold cen; rw [e1, a, b]

/-- The wall of J with the loop L, its coin and its centred fields. -/
def rdr (Lf : LiftFamily) (l : Loop × Bool) (J : AuxiliaryField) : Bool × (Bool → Parts) :=
  (coinOf (selectedWall (comparisonWalls J) (central J l.1)) l.2,
    fun b => cen (selectedWall (comparisonWalls J) (central J l.1)) (Lf (central J l.1) J) (xor l.2 b))

variable {Lf : LiftFamily}

theorem rdr_eq {J : AuxiliaryField} (h : GoodJ J) (hL : LiftGood Lf J) {V : S10.Wall} (hV : Occurs (walls false J) V) (c : Bool) :
    rdr Lf (V.loop,c) J = (coinOf V c,fun b => cen V (liftAtWall J V) (xor c b)) := by
  have hc := central_of h hV
  have e : selectedWall (comparisonWalls J) (central J V.loop) = V := by simp [selectedWall, hc]
  unfold rdr
  rw [e, ← hL _ _ hc]

/-- Half a period more does not change the centred fields. -/
theorem cen_up (W : S10.Wall) (h : PlaneField) : cen (P644.Fair.up.T W) (P644.Fair.mv 1 (P644.Fair.up.c W) h) = cen W h := by
  funext c
  have e1 : sideOf (P644.Fair.up.T W) c = sideOf W c := rfl
  have e2 : (P644.Fair.up.T W).datum (sideOf W c) = W.datum (sideOf W c) + P644.Fair.up.c W := by
    rw [P644.Fair.up.datum]
    show 1 * _ + _ = _
    rw [one_mul]; rfl
  unfold cen
  rw [e1, e2]
  unfold P644.Fair.mv
  rw [one_smul]
  exact parts_shift (l := (W.loop,c)) (U := ⊤) (fun _ _ => le_top) _ _ h

/-- What is used of field and walls. -/
structure Fine (Lf : LiftFamily) (w : WallSample) : Prop where
  good : P1827.Good w
  goodJ : GoodJ w.1
  lift : LiftGood Lf w.1

theorem painted {w : WallSample} (h : Fine Lf w) (h' : Fine Lf (flipSample w)) {W : S10.Wall} (hW : Occurs w.2 W) (hl : LiftAtWall w.1 W (liftAtWall w.1 W))
    (hp : pole ∉ W.loop.trace) (h0 : pt 0 ∉ W.loop.trace) (c : Bool) :
    Seen Lf (W.loop,c) (paint (W.loop,c) w).1 ∧ rdr Lf (W.loop,c) (paint (W.loop,c) w).1 = (coinOf W c,fun b => cen W (liftAtWall w.1 W) (xor c b)) := by
  have vW : W.Valid := (h.good.valid.1 W hW).1
  obtain ⟨w', W', e, f, o, s1, s2, s3, s4⟩ : ∃ w' W', paint (W.loop,c) w = w' ∧ Fine Lf w' ∧ Occurs w'.2 W' ∧ W'.loop = W.loop ∧ sideOf W' = sideOf W ∧
      cen W' (liftAtWall w'.1 W') = cen W (liftAtWall w.1 W) ∧ (wallBlue W.loop (pt 0) w' ↔ pt 0 ∈ sideDomain W.loop c) := by
    by_cases hc : wallBlue W.loop (pt 0) w ↔ pt 0 ∈ sideDomain W.loop c
    · exact ⟨w, W, ite_eq_left hc, h, hW, rfl, rfl, rfl, hc⟩
    · refine ⟨flipSample w, P644.Fair.up.T W, ite_eq_right hc, h', ?_, rfl, rfl, ?_, ?_⟩
      · exact P1827.flip_occurs hW
      · rw [P1761.flip_eq]
        show cen _ (liftAtWall (P644.Fair.act 1 _ w.1) _) = _
        rw [show liftAtWall (P644.Fair.act 1 _ w.1) (P644.Fair.up.T W) = _ from P644.Fair.up.lift_eq vW hl]
        exact cen_up W _
      · rw [P1827.flip_blue h.good.valid h'.good.valid hW h0]; tauto
  rw [e]
  obtain ⟨V, hV, sV⟩ := f.good.same.1 W' o
  have lV : V.loop = W.loop := sV.1.symm.trans s1
  have vW' : W'.Valid := (f.good.valid.1 W' o).1
  have pW' : WallParity false W' := (f.good.valid.1 W' o).2.1
  obtain ⟨c1, c2, c3⟩ := cen_same sV (liftAtWall w'.1 V)
  refine ⟨⟨f.goodJ, f.lift, V, hV, lV, ?_⟩, ?_⟩
  · show Zero4 (V.datum (sideOf V c))
    rw [← c2, ← c3]
    have hp' : pole ∉ W'.loop.trace := s1 ▸ hp
    have key : ∀ b, pt 0 ∈ sideDomain W.loop b → (Zero4 (W'.datum (sideOf W' b)) ↔ pt 0 ∈ sideDomain W.loop c) := fun b hb => by
      have hb' : pt 0 ∈ W'.side (sideOf W' b) := by rw [side_sideOf vW' hp', s1]; exact hb
      rw [← wallBlue_iff f.good.valid o hb', s1]; exact s4
    have T := sides_at vW.1 hp c
    have hu : pt 0 ∈ sideDomain W.loop c ∪ sideDomain W.loop (!c) := by rw [T.union]; exact h0
    rcases hu with k | k
    · exact (key c k).2 k
    · have k2 : pt 0 ∉ sideDomain W.loop c := fun k' => T.disj.le_bot ⟨k', k⟩
      have k3 := fun z => k2 ((key _ k).1 z)
      have k4 := sideOf_opp W'
      cases c
      · have := one_blue pW' (sideOf W' false)
        rw [← k4] at this
        exact this.resolve_right k3
      · have := one_blue pW' (sideOf W' false)
        rw [← k4] at this
        exact this.resolve_left k3
  · have := rdr_eq f.goodJ f.lift hV c
    rw [lV] at this
    rw [this]
    have c4 : liftAtWall w'.1 V = liftAtWall w'.1 W' := (P208.sameWall_liftAtWall sV _).symm
    refine Prod.ext ?_ ?_
    · show coinOf V c = coinOf W c
      unfold coinOf; rw [← c2, s2]
    · show (fun b => cen V (liftAtWall w'.1 V) (xor c b)) = _
      rw [← c1, c4, s3]

/-! ### The reader is Borel -/

theorem sInf_measurable {X : Type} [MeasurableSpace X] {S : X → Set ℕ} (h : ∀ n, MeasurableSet {x | n ∈ S x}) : Measurable fun x => sInf (S x) := by
  refine measurable_to_countable' fun n => ?_
  have e : (fun x => sInf (S x)) ⁻¹' {n} = ({x | n ∈ S x} ∩ ⋂ m ∈ Set.Iio n, {x | m ∈ S x}ᶜ) ∪ ({_x | n = 0} ∩ ⋂ m, {x | m ∈ S x}ᶜ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_Iio]
    constructor
    · rintro rfl
      by_cases hS : (S x).Nonempty
      · exact .inl ⟨Nat.sInf_mem hS, fun m hm => Nat.notMem_of_lt_sInf hm⟩
      · rw [not_nonempty_iff_eq_empty] at hS
        exact .inr ⟨by rw [hS, Nat.sInf_empty], fun m => by simp [hS]⟩
    · rintro (⟨a, b⟩ | ⟨rfl, b⟩)
      · refine le_antisymm (Nat.sInf_le a) (not_lt.1 fun hlt => b _ hlt (Nat.sInf_mem ⟨n, a⟩))
      · rw [show S x = ∅ from eq_empty_iff_forall_notMem.2 b, Nat.sInf_empty]
  rw [e]
  exact ((h n).inter (MeasurableSet.biInter (Set.to_countable _) fun m _ => (h m).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (h m).compl))

variable (hh : U6_1h)
include hh

theorem sel_measurable (n : ℕ) : Measurable fun J : AuxiliaryField => selectedWall (comparisonWalls J) n :=
  (P203.measurable_selectedWall n).comp (measurable_comparisonWalls hh)

/-- The number n is that of a wall with the loop L. -/
theorem slot_set (n : ℕ) : MeasurableSet {p : (Loop × Bool) × AuxiliaryField | n % 2 = 1 ∧ ∃ W, comparisonWalls p.2 n = some W ∧ W.loop = p.1.1} := by
  have : PolishSpace Loop := ST3.loop_polish
  have e : {p : (Loop × Bool) × AuxiliaryField | n % 2 = 1 ∧ ∃ W, comparisonWalls p.2 n = some W ∧ W.loop = p.1.1} =
      {_p | n % 2 = 1} ∩ ((fun p => comparisonWalls p.2) ⁻¹' {S | (S n).isSome} ∩ {p | (selectedWall (comparisonWalls p.2) n).loop = p.1.1}) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨W, a, b⟩; exact ⟨by simp [a], by simpa [selectedWall, a] using b⟩
    · rintro ⟨a, b⟩
      obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 a
      exact ⟨W, hW, by simpa [selectedWall, hW] using b⟩
  rw [e]
  refine (MeasurableSet.const _).inter ((((measurable_comparisonWalls hh).comp measurable_snd) (P203.measurableSet_wallSlot n)).inter ?_)
  exact measurableSet_eq_fun (P209.measurable_loop.comp ((sel_measurable hh n).comp measurable_snd)) measurable_fst.fst

theorem central_measurable : Measurable fun p : (Loop × Bool) × AuxiliaryField => central p.2 p.1.1 := sInf_measurable (slot_set hh)

theorem rdr_measurable (hL : ∀ n, Measurable (Lf n)) : Measurable fun p : (Loop × Bool) × AuxiliaryField => rdr Lf p.1 p.2 := by
  unfold rdr
  simp only [coin_eq]
  exact reader_measurable (sel := fun p : (Loop × Bool) × AuxiliaryField => fun n => selectedWall (comparisonWalls p.2) n) (lf := fun p n => Lf n p.2)
    (n0 := fun p => central p.2 p.1.1) (fl := fun p => p.1.2) (fun n => (sel_measurable hh n).comp measurable_snd) (fun n => (hL n).comp measurable_snd)
    (central_measurable hh) measurable_fst.snd cen_measurable bit_measurable

/-- The side l.2 of the wall l.1 is blue. -/
theorem blue_set : MeasurableSet {p : (Loop × Bool) × AuxiliaryField | ∃ W, Occurs (walls false p.2) W ∧ W.loop = p.1.1 ∧ Zero4 (W.datum (sideOf W p.1.2))} := by
  have hz : MeasurableSet {x : ℝ | Zero4 x} := by
    have : {x : ℝ | Zero4 x} = range fun k : ℤ => (4 * k * heightGap : ℝ) := by ext x; simp only [mem_ofPred_eq, Zero4, mem_range, eq_comm]
    rw [this]; exact (countable_range _).measurableSet
  have e : {p : (Loop × Bool) × AuxiliaryField | ∃ W, Occurs (walls false p.2) W ∧ W.loop = p.1.1 ∧ Zero4 (W.datum (sideOf W p.1.2))} =
      ⋃ n, ({p | n % 2 = 1 ∧ ∃ W, comparisonWalls p.2 n = some W ∧ W.loop = p.1.1} ∩
        {p | Zero4 (if bitOf (selectedWall (comparisonWalls p.2) n) = p.1.2 then (selectedWall (comparisonWalls p.2) n).datum .left
          else (selectedWall (comparisonWalls p.2) n).datum .right)}) := by
    have k : ∀ (W : S10.Wall) c, (if bitOf W = c then W.datum .left else W.datum .right) = W.datum (sideOf W c) := fun W c => by
      unfold sideOf bitOf; split_ifs <;> rfl
    ext p
    simp only [k, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨W, ⟨n, hn⟩, a, b⟩
      have hn' := (P220.comparisonWalls_odd p.2 n).trans hn
      exact ⟨2 * n + 1, ⟨by omega, W, hn', a⟩, by simpa [selectedWall, hn'] using b⟩
    · rintro ⟨n, ⟨a, W, b, c⟩, d⟩
      refine ⟨W, ⟨n / 2, by simpa [comparisonWalls, a] using b⟩, c, by simpa [selectedWall, b] using d⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => (slot_set hh n).inter ?_
  have m1 : Measurable fun q : (Loop × Bool) × AuxiliaryField => selectedWall (comparisonWalls q.2) n := (sel_measurable hh n).comp measurable_snd
  refine (Measurable.ite ?_ ((P202.measurable_datum .left).comp m1) ((P202.measurable_datum .right).comp m1)) hz
  exact measurableSet_eq_fun (bit_measurable.comp m1) measurable_fst.snd

end CriticalFK.P1963
