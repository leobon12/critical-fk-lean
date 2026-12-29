import CriticalFK.P2010Caller
import CriticalFK.P1172Events

/-! P2010: the estimates and the labels in one frame, at fixed seeds: an event of the limit, which reads of the seeds only the code. -/
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2010
open S48 I01 ST3 P660 P912 P1172
open scoped CriticalFK.P912

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The labels of the root caller. -/
def LabelSeen (Φ : FanSpace T Z) : Extra Z := fun _ ε x F z =>
  ∃ c, capFan F.cap x.2 [] = some c ∧ CallerSeen T (Φ.node z []) ε (seeded F.cap x.2) c F.cap.interior.dart F

/-- The estimates with moduli `s` and the labels. -/
def Pair (Φ : FanSpace T Z) (s : Z → List ℕ → ℕ → ℝ) : Extra Z := fun d ε x F z => FineAt DartFine Φ s d ε x F z ∧ LabelSeen Φ d ε x F z

theorem labelSeen_congr {Φ : FanSpace T Z} {D : S08.Filling} {d : ℕ} {ε : ℝ} {u u' : Seeds} {F : Frame D} {z : Z}
    (hcode : code' F.cap d ε u = code' F.cap d ε u') (h : LabelSeen Φ d ε (D, u) F z) : LabelSeen Φ d ε (D, u') F z := by
  obtain ⟨c, hc, H⟩ := h
  have hc' : fanFrom F.cap u none [] = some c := hc
  have hk := congrFun hcode ⟨[], Nat.zero_le _, by simp⟩
  unfold code' at hk
  dsimp only at hk
  rw [hc', Option.map_some, eq_comm, Option.map_eq_some_iff] at hk
  obtain ⟨c', hc2, hr⟩ := hk
  simp only [record', Prod.mk.injEq] at hr
  obtain ⟨hr, e1, e2⟩ := hr
  obtain rfl : c' = c := congrArg Prod.fst hr
  refine ⟨c', hc2, fun i st o hi => H i st o ?_⟩
  rw [← hi]
  unfold stateOf
  rw [show c'.target (seeded F.cap u) = c'.target (seeded F.cap u') from e1.symm,
    show callerTrace (seeded F.cap u) c' = callerTrace (seeded F.cap u') c' from e2.symm]

theorem measurable_labelSeen {Φ : FanSpace T Z} (h : IsFan Φ) (d : ℕ) (ε : ℝ) (u : Seeds) {D : S08.Filling} (F : Frame D) :
    MeasurableSet {p : Z × P493.FrameCode F | LabelSeen Φ d ε (D, u) (p.2.frame F) p.1} := by
  change MeasurableSet {p : Z × P493.FrameCode F | ∃ c, capFan F.cap u [] = some c ∧ ∀ (i : ℕ) st (o : F14.Occurrence), stateOf (seeded F.cap u) c i = some st →
    (i : ℝ) ≤ ((T.path (Φ.node p.1 [])).1.toReal - ε) * F05.peelingTime D.1 → o.Valid st.frame.lengths.left st.frame.lengths.right →
    ∃ β, (∀ s, I01.sideNumber s = P1491.occNumber st.frame o → s = F.cap.interior.dart β) ∧ ∃ n, Seen T (Φ.node p.1 []) (S08.continuumSide o.side) ε
      (i / F05.peelingTime D.1) (o.height / D.1) (st.frame.lengths.get o.side / D.1) ((p.2.frame F).place (dot F.cap β n))}
  have hW : Measurable fun p : Z × P493.FrameCode F => Φ.node p.1 [] := (h.2.2.2.2.1 []).comp measurable_fst
  cases hc : capFan F.cap u [] with
  | none => simp
  | some c =>
    simp only [Option.some.injEq, exists_eq_left']
    refine P493.measurable_all fun i => ?_
    cases hs : stateOf (seeded F.cap u) c i with
    | none => simp
    | some st =>
      have e : {p : Z × P493.FrameCode F | ∀ st' (o : F14.Occurrence), some st = some st' →
          (i : ℝ) ≤ ((T.path (Φ.node p.1 [])).1.toReal - ε) * F05.peelingTime D.1 → o.Valid st'.frame.lengths.left st'.frame.lengths.right →
          ∃ β, (∀ s, I01.sideNumber s = P1491.occNumber st'.frame o → s = F.cap.interior.dart β) ∧ ∃ n, Seen T (Φ.node p.1 []) (S08.continuumSide o.side) ε
            (i / F05.peelingTime D.1) (o.height / D.1) (st'.frame.lengths.get o.side / D.1) ((p.2.frame F).place (dot F.cap β n))} =
          ⋂ a : Bool × ℕ, {p | (i : ℝ) ≤ ((T.path (Φ.node p.1 [])).1.toReal - ε) * F05.peelingTime D.1 →
            (⟨if a.1 then .left else .right, a.2⟩ : F14.Occurrence).Valid st.frame.lengths.left st.frame.lengths.right →
            ∃ β, (∀ s, I01.sideNumber s = P1491.occNumber st.frame ⟨if a.1 then .left else .right, a.2⟩ → s = F.cap.interior.dart β) ∧
              ∃ n, Seen T (Φ.node p.1 []) (S08.continuumSide (if a.1 then .left else .right)) ε (i / F05.peelingTime D.1) (a.2 / D.1)
                (st.frame.lengths.get (if a.1 then .left else .right) / D.1) ((p.2.frame F).place (dot F.cap β n))} := by
        ext p
        simp only [mem_ofPred_eq, mem_iInter]
        constructor
        · exact fun H a => H st _ rfl
        · rintro H st' ⟨s, m⟩ hst
          obtain rfl := Option.some.inj hst
          cases s
          · exact H (true, m)
          · exact H (false, m)
      rw [e]
      refine .iInter fun a => measurable_imp (measurableSet_le measurable_const
        ((((h.1.2.2.1.comp hW).fst.ennreal_toReal).sub_const _).mul_const _)) (P493.measurable_const_imp _ ?_)
      simp only [ofPred_exists, ofPred_and]
      exact .iUnion fun β => (MeasurableSet.const _).inter (.iUnion fun n =>
        measurableSet_seen _ h.1 hW ((P493.measurable_frame_eval F _).comp measurable_snd) _ _ _ _)

/-- **At fixed seeds.** -/
theorem pair_null {Φ : FanSpace T Z} (h : IsFan Φ) {s : Z → List ℕ → ℕ → ℝ} (hs : ∀ a n, AEMeasurable (fun z => s z a n) Φ.law) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (x : FanInput) : NullMeasurableSet {z | NearWith Φ (Pair Φ s) d ε x z} Φ.law := by
  obtain ⟨B, u⟩ := x
  cases hJ : joinedDisk B.2 with
  | none =>
    convert P484.null_const (μ := Φ.law) False using 1
    ext z
    simp only [mem_ofPred_eq, iff_false]
    rintro ⟨F, hF, -⟩
    exact absurd (hF.symm.trans hJ) (by simp)
  | some J =>
    let s' : Z → List ℕ → ℕ → ℝ := fun z a n => (hs a n).mk _ z
    have hs' : ∀ a n, Measurable fun z => s' z a n := fun a n => (hs a n).measurable_mk
    let _ : MeasurableSpace (Closeds Sphere) := borel _
    have hn := P655.null_case h (I := {a : List ℕ // a.length = d}) (fun a z => P655.vmap Φ z [] a.1 '' Metric.closedBall 0 1)
        (fun a => P655.cellK Φ a.1) (fun a => P655.measurable_cellK h a.1) (fun a z => P655.cellK_coe h a.1 z) none d hε u J
        (fun z F => Pair Φ s' d ε (B, u) F z) fun F => (measurable_fineAt h hs' d ε u F).inter (measurable_labelSeen h d ε u F)
    refine hn.congr ?_
    have hall : ∀ᵐ z ∂Φ.law, ∀ a n, s z a n = s' z a n := ae_all_iff.2 fun a => ae_all_iff.2 fun n => (hs a n).ae_eq_mk
    filter_upwards [P655.typical_ae h, hall] with z hz he
    have hc : (range fun a : {a : List ℕ // a.length = d} => P655.vmap Φ z [] a.1 '' Metric.closedBall 0 1) = Φ.cells d z := by
      ext S
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, ((P655.view_eq hz a.1 []).image_eq).symm⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, ((P655.view_eq hz a []).image_eq).symm⟩
    refine propext (exists_congr fun F => ?_)
    rw [hc]
    have e1 : Pair Φ s' d ε (B, u) F z ↔ Pair Φ s d ε (B, u) F z := by unfold Pair FineAt; simp only [he]
    have e2 : F.cap = J ↔ joinedDisk B.2 = some F.cap := by rw [hJ, Option.some.injEq, eq_comm]
    change (F.cap = J ∧ _ ∧ Pair Φ s' d ε (B, u) F z ∧ _) ↔ _
    rw [e1, e2]
    tauto

end CriticalFK.P2010
