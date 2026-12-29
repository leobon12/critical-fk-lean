import CriticalFK.P231Unique
import CriticalFK.P231Slots

/-! P231, part (2): two copies of an internal caller differ by one automorphism of the
disk, which carries the Liouville field, the boundary measure and the scalar field. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11
open S04 (DiskAut autMap)
open MoT (chg)

theorem Q_two : MoT.Q 2 = 2 := by unfold MoT.Q QuantumZipper.Qc; norm_num
theorem Q_nil : MoT.Q 0 = 0 := by unfold MoT.Q QuantumZipper.Qc; simp

theorem fits_slot {d : DepthReader} {b : ComparisonBase} {s n : ℕ}
    (h : ValidQuantumChart d b s n) :
    P223.Fits (b.quantum s n) (slotCaller d b s n).node.domain := ⟨h.1, h.2.1⟩

/-- The scalar field of a slot, read from a lift. -/
theorem pulls_lift {q : QuantumChart} {D : Window} {f : Fld D} {k : Fld dWin} {h : PlaneField}
    (hp : q.Pulls 0 f k) (e : f = restrictField D h) : q.Pulls 0 (restrictField D h) k := e ▸ hp

/-- **Part (2).** From P6.1 only the clauses U6.1b and U6.1h: every wall has a real lift. -/
theorem CommonCharts_of (hb : S10.U6_1b) (hh : S10.U6_1h) (hL : S04.L4_4_limit)
    (hI : S04.U4_3_intrinsic_version) : CommonCharts := by
  intro d hd K U p q P hP
  have r1 : ∀ᵐ b ∂P, ∀ s n, Present d b s n →
      (b.quantum s n).Pulls 0 (slotCaller d b s n).node.field (unitScalar d b s n) ∧
      Tr (shift (unitScalar d b s n) (-(callerMetadata d b s n).2)) ∧
      Intr (b.quantum s n).disk := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
    have h := (ae_reading (hP.2.2.2.2 s n)).and (ae_slot_intr hL hI (hP.2.2.2.2 s n))
    exact (ae_imp_of_ae_restrict h).mono fun b hb hp => ⟨(hb hp).1.1, (hb hp).1.2, (hb hp).2⟩
  filter_upwards [hP.2.2.2.1, r1, ae_lifts hP hb hh, ae_common hP] with b h1 h2 h3 h4
  intro s n r m hs hr hi he
  have f1 := fits_slot (h1.2.2 s n hs)
  have f2 := fits_slot (h1.2.2 r m hr)
  rw [← he.1] at f2
  have hDU : (slotCaller d b s n).node.domain ≤ U := fun z hz => hi (subset_closure hz)
  obtain ⟨A, hA⟩ := exists_relative f2 f1
  refine ⟨A, hA, fun x x' => ?_⟩
  -- the Liouville field
  have hf : S05.unitField 2 (b.quantum r m).disk =
      chg 2 dWin (autMap A) (S05.unitField 2 (b.quantum s n).disk) := by
    have hLL : restrictField (slotCaller d b s n).node.domain (b.liouville r) =
        shift (restrictField (slotCaller d b s n).node.domain (b.liouville s)) 0 := by
      rw [IGBlueprint.Lib.N25_2Pin.shift_zero, ← MoT.S03S2.rest_rest hDU le_top (b.liouville r),
        ← MoT.S03S2.rest_rest hDU le_top (b.liouville s), h1.2.1 r, h1.2.1 s]
    have := reading_eq f1 f2 hA 2 le_top le_top
      (by rw [Q_two]; exact (h1.2.2 s n hs).2.2) (by rw [Q_two]; exact (h1.2.2 r m hr).2.2) hLL
    rwa [IGBlueprint.Lib.N25_2Pin.shift_zero] at this
  refine ⟨hf, (h2 s n hs).2.2.boundary (h2 r m hr).2.2 hf, ?_⟩
  -- the scalar field
  obtain ⟨h, hh1, hh2⟩ := h3 s n hs
  obtain ⟨h', hh1', hh2'⟩ := h3 r m hr
  have p1 := pulls_lift (h2 s n hs).1 hh2
  have p2 := pulls_lift (h2 r m hr).1 hh2'
  rw [← he.1] at p2
  obtain ⟨k, hk⟩ := lifts_on hDU (h4 s r) hh1 hh1'
  have e := reading_eq f1 f2 hA 0 le_rfl le_rfl (by rw [Q_nil]; exact p1) (by rw [Q_nil]; exact p2)
    (c := k * S10.commonPeriod) (by
      rw [MoT.S03S2.rest_rest le_rfl le_top, MoT.S03S2.rest_rest le_rfl le_top]; exact hk)
  have t1 := (h2 s n hs).2.1
  have t2 := (h2 r m hr).2.1
  have hc : (callerMetadata d b r m).2 = (callerMetadata d b s n).2 := by
    show (slotCaller d b r m).node.mean * _ = (slotCaller d b s n).node.mean * _
    rw [he.2.1]
  rw [hc] at t2
  have hz : (k * S10.commonPeriod : ℝ) = 0 := by
    refine shift_zero_of_tr t1 t2 (A := A) ?_
    rw [e]
    have e3 : S04.autField 0 A (shift (unitScalar d b s n) (-(callerMetadata d b s n).2)) =
        shift (S04.autField 0 A (unitScalar d b s n)) (-(callerMetadata d b s n).2) :=
      MoT.S03S2.chg_add 0 (P88.conf_aut A) _ continuousOn_const
    rw [e3, IGBlueprint.Lib.N25_2Pin.shift_shift, IGBlueprint.Lib.N25_2Pin.shift_shift, add_comm]
    rfl
  show unitScalar d b r m = pullAdd dWin (autMap A) (fun _ => 0) (unitScalar d b s n)
  rw [e, hz, IGBlueprint.Lib.N25_2Pin.shift_zero]
  unfold chg; rw [corr_zero]

end CriticalFK.P231
