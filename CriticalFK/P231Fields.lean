import CriticalFK.P231Charts

/-! P231, part (1): the scalar fields of two copies of an internal caller are equal. The two lifts differ by
whole periods; the readings in the charts have the same boundary value, so there is no period. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11
open S04 (DiskAut autMap)

/-- The two fields, on the common domain. -/
def SameField (C D : UnroutedCaller) : Prop :=
  ∃ h h' : PlaneField, C.node.field = restrictField C.node.domain h ∧
    D.node.field = restrictField D.node.domain h' ∧
    restrictField C.node.domain h' = restrictField C.node.domain h

theorem ae_sameField (hb : S10.U6_1b) (hh : S10.U6_1h) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P) :
    ∀ᵐ b ∂P, ∀ s n r m, Present d b s n → Present d b r m →
      InternalCaller (slotCaller d b s n) (points U) →
      SameCaller (slotCaller d b s n) (slotCaller d b r m) →
      SameField (slotCaller d b s n) (slotCaller d b r m) := by
  have r1 : ∀ᵐ b ∂P, ∀ s n, Present d b s n →
      (b.quantum s n).Pulls 0 (slotCaller d b s n).node.field (unitScalar d b s n) ∧
      Tr (shift (unitScalar d b s n) (-(callerMetadata d b s n).2)) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
    exact ae_imp_of_ae_restrict (ae_reading (hP.2.2.2.2 s n))
  filter_upwards [hP.2.2.2.1, r1, ae_lifts hP hb hh, ae_common hP] with b h1 h2 h3 h4
  intro s n r m hs hr hi he
  have f1 := fits_slot (h1.2.2 s n hs)
  have f2 := fits_slot (h1.2.2 r m hr)
  rw [← he.1] at f2
  have hDU : (slotCaller d b s n).node.domain ≤ U := fun z hz => hi (subset_closure hz)
  obtain ⟨A, hA⟩ := exists_relative f2 f1
  obtain ⟨h, hh1, hh2⟩ := h3 s n hs
  obtain ⟨h', hh1', hh2'⟩ := h3 r m hr
  have p1 := pulls_lift (h2 s n hs).1 hh2
  have p2 := pulls_lift (h2 r m hr).1 hh2'
  rw [← he.1] at p2
  obtain ⟨k, hk⟩ := lifts_on hDU (h4 s r) hh1 hh1'
  have e := reading_eq f1 f2 hA 0 le_rfl le_rfl (by rw [Q_nil]; exact p1) (by rw [Q_nil]; exact p2)
    (c := k * S10.commonPeriod) (by
      rw [MoT.S03S2.rest_rest le_rfl le_top, MoT.S03S2.rest_rest le_rfl le_top]; exact hk)
  have t1 := (h2 s n hs).2
  have t2 := (h2 r m hr).2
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
  refine ⟨h, h', hh2, hh2', ?_⟩
  rw [hk, hz, IGBlueprint.Lib.N25_2Pin.shift_zero]

/-- Nodes with the same data are equal. -/
theorem node_ext {N M : S10.HalfNode} (h1 : N.domain = M.domain) (h2 : N.mean = M.mean)
    (h3 : ∃ h h' : PlaneField, N.field = restrictField N.domain h ∧ M.field = restrictField M.domain h' ∧
      restrictField N.domain h' = restrictField N.domain h) (h4 : N.present = M.present) (h5 : N.active = M.active) :
    N = M := by
  obtain ⟨h, h', a, b, c⟩ := h3
  cases N; cases M
  simp only at h1 h2 a b c h4 h5
  subst h1 h2 h4 h5
  rw [a, b, c]

end CriticalFK.P231
