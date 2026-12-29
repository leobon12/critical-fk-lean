import CriticalFK.P1713Mass
import CriticalFK.P1291Resume
import CriticalFK.P952
import CriticalFK.P953Law

/-! P1713: the first steps of the physical trace with the survivor, rooted at its active slot, on one fixed disk. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1713
open I01 S03 S08 S48 P490 P656 P659 F14 P952

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

theorem rooted_unique {z : PeelState (ST1.representative y.1)} (hz : z.Valid) {D E : Filling} {r s}
    (hD : Rooted z D r) (hE : Rooted z E s) : D = E := by
  obtain ⟨i, hi⟩ := hD.1
  obtain ⟨j, hj⟩ := hE.1
  have h1 := hD.2
  have h2 := hE.2
  rw [atRoot_boundary _ hi] at h1
  rw [atRoot_boundary _ hj] at h2
  have hp : 0 < z.disk.boundary.length := by
    rw [boundary_length, valid_perimeter hz]; simp [SideLengths.perimeter]
  rw [List.getElem?_rotate hp, Nat.zero_add] at h1 h2
  have hi' := Nat.mod_lt i hp
  have hj' := Nat.mod_lt j hp
  have he : i % z.disk.boundary.length = j % z.disk.boundary.length := by
    have h := h1.trans h2.symm
    simpa only [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
      Option.some.injEq, (boundary_nodup _ hz.1).getElem_inj_iff] using h
  rw [boundary_length] at he
  have hs : S48.IsReroot E z.disk.filling i s := by
    refine ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, fun m hm => (hj.2.2.2.2 m hm).trans ?_⟩
    rw [Nat.add_mod, ← he, ← Nat.add_mod]
  exact P480.Rer.left_unique ⟨r, hi⟩ ⟨s, hs⟩

theorem pointed_eq {z : PeelState (ST1.representative y.1)} (hz : z.Valid) {D : Filling} {r}
    (hD : Rooted z D r) : z.pointedDisk.filling = D := by
  obtain ⟨E, s, h1, h2⟩ := P1291.pointed_root (x := (y, fun _ => 0)) hz
  rw [h1]
  exact (rooted_unique hz hD h2).symm

/-- The state after `l` steps of a trace. -/
def after (z : PeelState (ST1.representative y.1)) (tr : List (PeelEvent (ST1.representative y.1))) (l : ℕ) :
    Option (PeelState (ST1.representative y.1)) := if l = 0 then some z else (tr[l - 1]?).map (·.after)

/-- The trace begins with the steps `v`, and the survivor, rooted at its active slot, is `C`. -/
def Cut (z : PeelState (ST1.representative y.1)) (v : List Step) (C : Filling)
    (tr : List (PeelEvent (ST1.representative y.1))) : Prop :=
  (tr.map (·.step)).take v.length = v ∧ ∃ q, after z tr v.length = some q ∧ q.pointedDisk.filling = C

theorem cut_nil {z : PeelState (ST1.representative y.1)} {C tr} : Cut z [] C tr ↔ z.pointedDisk.filling = C := by
  simp [Cut, after]

theorem cut_cons_nil {z : PeelState (ST1.representative y.1)} {a v C} : ¬ Cut z (a :: v) C [] := by
  simp [Cut]

theorem cut_cons {z : PeelState (ST1.representative y.1)} {a v C e tr} :
    Cut z (a :: v) C (e :: tr) ↔ e.step = a ∧ Cut e.after v C tr := by
  have h : after z (e :: tr) (a :: v).length = after e.after tr v.length := by
    cases v with
    | nil => simp [after]
    | cons b v => simp [after]
  unfold Cut
  rw [h]
  simp [and_assoc]

theorem cut_measurable (fuel : ℕ) (z : PeelState (ST1.representative y.1)) (P : List (PeelEvent (ST1.representative y.1)) → Prop) :
    MeasurableSet {u : Seeds | P (peelTrace (k := k) (y, u) fuel z)} := by
  have hm : Measurable fun u : Seeds => P (peelTrace (k := k) (y, u) fuel z) := by
    apply P798.measurable_fibres _ (measurable_pi_iff.2 (P798.physicalDirection_measurable y))
    intro u v h
    exact congrArg P (P798.peelTrace_congr y u v (congrFun h) _ _)
  exact measurableSet_setOfPred.2 hm

/-- **The comparison** on one disk. -/
theorem cut_le (C : Filling) (fuel : ℕ) : ∀ z : PeelState (ST1.representative y.1), z.Valid → Located z.disk →
    Fintype.card (DiskDart z.disk.filling.2) < fuel →
    ∀ (D : Filling) (r : DiskDart D.2 ≃ DiskDart z.disk.filling.2), Rooted z D r → ∀ v,
    seedsLaw {u : Seeds | Cut z v C (peelTrace (k := k) (y, u) fuel z)} ≤ tape z.frame.lengths D v C := by
  have : IsProbabilityMeasure seedLaw := P659.seed_probability
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  induction fuel with
  | zero => intro z _ _ hf; omega
  | succ fuel ih =>
    intro z hv hz hf D r hr v
    set K := rootKey (atRoot z.disk D r) with hK
    cases v with
    | nil =>
      simp only [cut_nil, pointed_eq hv hr, tape]
      split_ifs with h
      · exact prob_le_one
      · simp [h]
    | cons a v =>
      have hex : ∀ u : Seeds, Cut z (a :: v) C (peelTrace (k := k) (y, u) (fuel + 1) z) →
          ∃ e, nextPeel (k := k) (y, u) z = some e ∧ e.step = a ∧
            Cut e.after v C (peelTrace (k := k) (y, u) fuel e.after) := by
        intro u hu
        cases hn : nextPeel (k := k) (y, u) z with
        | none => simp only [peelTrace, hn] at hu; exact (cut_cons_nil hu).elim
        | some e => simp only [peelTrace, hn] at hu; exact ⟨e, rfl, cut_cons.1 hu⟩
      by_cases hne : ∃ u₀ : Seeds, Cut z (a :: v) C (peelTrace (k := k) (y, u₀) (fuel + 1) z)
      swap
      · rw [show {u : Seeds | Cut z (a :: v) C (peelTrace (k := k) (y, u) (fuel + 1) z)} = ∅ from
          eq_empty_of_forall_notMem fun u hu => hne ⟨u, hu⟩, measure_empty]
        exact bot_le
      obtain ⟨u₀, h₀⟩ := hne
      obtain ⟨e, he, rfl, -⟩ := hex u₀ h₀
      have hev := nextPeel_some he
      obtain ⟨L⟩ := event_lift hr hev
      have hA : P480.FAttach D e.step e.child.filling L.filling := ⟨_, _, rfl, rfl, L.attach⟩
      have hsmall : Fintype.card (DiskDart e.after.disk.filling.2) < fuel := by
        have := event_smaller hev
        omega
      have hrec := ih e.after hev.2.1 (event_located hz hev).2 hsmall _ _ L.rooted v
      let A : Set Seeds := {u | Cut e.after v C (peelTrace (k := k) (y, u) fuel e.after)}
      let F : Set ℝ := {c | sideOf c ∈ {s | P480.Fits s e.step}}
      have hF : MeasurableSet F := sideOf_measurable .of_discrete
      have hfair : seedLaw F = (volume : Measure unitInterval) (P480.fitSet e.step) := side_fair _
      have hsub : {u : Seeds | Cut z (e.step :: v) C (peelTrace (k := k) (y, u) (fuel + 1) z)} ⊆
          {u | u (0, [], K) ∈ F} ∩ A := by
        intro u hu
        obtain ⟨e', he', hs, hw⟩ := hex u hu
        obtain rfl := nextPeel_same hz hr he' he hs
        exact ⟨event_fits hz hr (nextPeel_some he'), hw⟩
      refine le_trans (measure_mono hsub) (le_trans ?_ (tape_cons hev.2.2.2.1 hA v C))
      rw [← hfair]
      refine le_trans ?_ (mul_le_mul_right hrec _)
      cases hstep : e.step with
      | bridge s j =>
        have h1 : seedLaw F = 1 := by rw [hfair, hstep]; exact P480.fit_bridge s j
        rw [h1, one_mul]
        exact measure_mono inter_subset_right
      | face s runs =>
        refine (fresh_coordinate (0, [], K) hF (cut_measurable fuel e.after _) ?_).le
        intro v₁ v₂ hvv
        have ht : peelTrace (k := k) (y, v₁) fuel e.after = peelTrace (k := k) (y, v₂) fuel e.after := by
          refine trace_agree fuel e.after fun d t hd => hvv _ ?_
          intro hq
          exact face_fresh hz hr hev hstep d t hd (congrArg (fun q : SeedKey => q.2.2) hq)
        exact iff_of_eq (congrArg (Cut e.after v C) ht)

/-- The same event for a fixed source and a fixed relative target, on a fan input. -/
def FixedCut (i t : ℕ) (v : List Step) (C : Filling) (x : FanInput) : Prop :=
  match joinedDisk x.1.2 with
  | none => False
  | some J => Cut (startState J i t) v C (routeTrace (seeded J x.2) J.interior i ((i + t) % x.1.1))

theorem fixedCut_measurable (i t v C) : MeasurableSet {x | FixedCut i t v C x} := by
  refine measurableSet_setOfPred.2 (measurable_from_prod_countable_right fun D => ?_)
  cases hJ : joinedDisk D.2 with
  | none => simpa only [FixedCut, hJ] using (measurable_const : Measurable fun _ : Seeds => False)
  | some J =>
    simp only [FixedCut, hJ]
    exact measurableSet_setOfPred.1 (cut_measurable (y := J.sample) _ (startState J i t) (Cut (startState J i t) v C))

theorem fibre_le {k i t : ℕ} (hi : i < k) (ht : 0 < t) (htk : t < k) (D : Disk k) (v : List Step) (C : Filling) :
    seedsLaw {u : Seeds | FixedCut i t v C (⟨k, D⟩, u)} ≤
      tape (P798.relativeSplit k t) ⟨k, (I01.reroot D i).getD D⟩ v C := by
  obtain ⟨J, hJ, hJe⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨k, D⟩ (show 0 < k by omega)).1
  obtain ⟨r, hr⟩ := P651.reroot_spec D i
  have h := cut_le (y := J.sample) C (6 * (J.index + 1) + 1) (startState (D := ⟨k, D⟩) J i t)
    (start_valid (D := ⟨k, D⟩) J hi ht htk) (P659.cap_located (D := ⟨k, D⟩) hJe)
    (start_fuel (D := ⟨k, D⟩) J) _ r (start_rooted (D := ⟨k, D⟩) J hi hr) v
  have hl : (startState (D := ⟨k, D⟩) J i t).frame.lengths = P798.relativeSplit k t :=
    P952.frameAt_lengths _ (P656.boundary_length J.interior) hi ht htk
  rw [hl] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext u
  change FixedCut i t v C (⟨k, D⟩, u) ↔ _
  simp only [FixedCut, hJ]
  rfl

/-- Averaged over the critical disk: the mass of the word times the critical law of the survivor. -/
theorem fixed_le {k i t : ℕ} (hi : i < k) (ht : 0 < t) (htk : t < k) (v : List Step) (C : Filling) :
    fanLaw k {x | FixedCut i t v C x} ≤ S08.peelWordMass (P798.relativeSplit k t) v *
      P480.crit (endPer (P798.relativeSplit k t) v) {C} := by
  have hav := tape_average v (P798.relativeSplit k t) C
  rw [P798.relativeSplit_perimeter ht htk] at hav
  refine le_trans ?_ hav
  have he : ∑' D, P480.crit k {D} * tape (P798.relativeSplit k t) D v C =
      ∫⁻ D, tape (P798.relativeSplit k t) D v C ∂P480.crit k := by
    rw [lintegral_countable']
    exact tsum_congr fun D => mul_comm _ _
  rw [he, P953.fanLaw_apply k (fixedCut_measurable i t v C), P480.crit,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  have hre : (criticalDisk k).map (fun D => (I01.reroot D i).getD D) = criticalDisk k :=
    P651.boltzmann_reroot k i _
  conv_rhs => rw [← hre]
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  exact lintegral_mono fun D => fibre_le hi ht htk D v C

end CriticalFK.P1713
