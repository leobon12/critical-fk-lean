import CriticalFK.P1721Chart
import CriticalFK.P650Plan
import CriticalFK.P485Proxy

/-! P1721: **`P650.Gap5`**: the change of the proxy metric for the pieces. The chart of a piece is a cut chart times an automorphism `mv` which
depends on the field. For a random automorphism `s` with a law in the Haar class, `mv ∘ s` has almost surely the null sets of an independent
automorphism; so the rule holds for the parent with `cht ∘ s` (`chart_rule`) and for the scaled disk with `s` (`kid_rule`), hence for `cht`
(`P126.goal_of_common`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P1721
open S04 S05 S06 P155 P126 P650

/-- The length of the cut number `k`, a Borel function of the sample. -/
def len (k : ℕ) (w : Smp) : ℝ := ((((dat k).h (P650.smp w)).1.2.2 : Measure ℂ) univ).toReal

theorem meas_len (k : ℕ) : Measurable (len k) := by
  have h : Measurable fun w : Smp => ((dat k).h (P650.smp w)).1.2.2 := ((dat k).mh.comp meas_smp).fst.snd.snd
  exact ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp h)).ennreal_toReal

theorem len_eq (k : ℕ) : ∀ᵐ w ∂law, ∀ c, (br w).exploration.offspring k = some c → c.perimeter = len k w := by
  filter_upwards [P475.ae_pull meas_smp smp_law (dat k).spec] with w h c hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1
    (show (rawCut 2 (P650.smp w).1 (P650.smp w).2 k).map (pinchChild 2 (P650.smp w).1 (P650.smp w).2) = some c from hc)
  unfold len
  rw [← (h.2 x hx).2.1]
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  rfl

/-- The field of a critical disk of length 1 is locally free. -/
theorem loc_K {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {d : Ω → S05.D} (md : Measurable d) (hd : P.map d = S05.K 2 1) :
    LocGFF dWin (P.map fun ω => unitField 2 (d ω).1) := by
  refine S03S2.loc_mono (P132.loc_pf (P131.data_of P149.disk_joint P158.l44 (Or.inr rfl) one_pos)) ?_
  have e : P.map (fun ω => unitField 2 (d ω).1) = (S05.K 2 1).map fun x => unitField 2 x.1 := by
    rw [← hd, Measure.map_map P485.measurable_unit md]; rfl
  have h := (P485.fst_K (s := 1)).absolutelyContinuous.map (P132.measurable_pf 2)
  rw [Measure.map_map (P132.measurable_pf 2) measurable_fst] at h
  rw [e]; exact h

theorem dsk_law (h : Roots) (n : ℕ) : law.map (fun w => dsk w n) = S05.K 2 1 := by
  have pU := split_prob h
  have q : MeasurePreserving (fun x : S07.CornerPath × (ℕ → S05.D) => x.2 n)
      ((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => S05.K 2 1)) (S05.K 2 1) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => S05.K 2 1) n).comp measurePreserving_snd
  have e := q.map_eq
  rw [← disks_of h, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable (h.1.prodMk (AEMeasurable.of_eval (dsk_meas h)))] at e
  exact e

/-- The field of the scaled disk. -/
theorem scaled_field (d : DiskState) (l : ℝ) :
    unitField 2 (S08.scaleDisk (l ^ 2) d) = IGBlueprint.shift (unitField 2 d) (Real.log l) := by
  have e : (S08.scaleDisk (l ^ 2) d).1 = IGBlueprint.shift d.1 (Real.log l) := by
    show IGBlueprint.shift _ (Real.log (l ^ 2) / 2) = _
    congr 1; rw [Real.log_pow]; push_cast; ring
  unfold unitField
  rw [e]
  exact P65.chg_shift 2 P189.conf_logUncayley _ _

/-- What is used of a field `h` and an automorphism `s`. -/
def Kid (h : Fld dWin) (s : DiskAut) : Prop :=
  Cmp (points dWin) (localProxy dWin (chg 2 dWin (autMap s) h)) (fun x y => localProxy dWin h (autMap s x) (autMap s y))
    fun x => chargeWeight 2 * Real.log ‖deriv (autMap s) x‖

/-- **The rule for the scaled disk of a piece and an independent automorphism.** -/
theorem kid_rule (h : Roots) (n k : ℕ) : ∀ᵐ w ∂law,
    InteriorMetric (points dWin) (localProxy dWin (unitField 2 (S08.scaleDisk (len k w ^ 2) (dsk w n).1))) ∧
      ∀ᵐ s ∂automorphismLaw, Kid (unitField 2 (S08.scaleDisk (len k w ^ 2) (dsk w n).1)) s := by
  obtain ⟨hN, -, -, -, -, -, -, hV⟩ := P124.D4_6_proxy_repaired_of
  have ad := dsk_meas h n
  have md := ad.measurable_mk
  have ld : law.map (ad.mk _) = S05.K 2 1 := (Measure.map_congr ad.ae_eq_mk).symm.trans (dsk_law h n)
  have mh : Measurable fun w => unitField 2 (ad.mk _ w).1 := P485.measurable_unit.comp md
  have mX : Measurable fun w => Real.log (len k w) := Real.measurable_log.comp (meas_len k)
  have mg := P127.meas_shift mh mX
  have Lg := P127.loc_shift mh (loc_K md ld) mX
  obtain ⟨M, mM, hM, hM'⟩ := as_fam hN hV P127.conn_disk P127.conn_disk 2 mg Lg (Φ := fun s : DiskAut => autMap s) P88.conf_aut
    fun z _ => P88.measurable_autMap2.comp (measurable_id.prodMk measurable_const)
  have E1 : ∀ᵐ w ∂law, ∀ᵐ s ∂automorphismLaw, (s, w) ∈ M :=
    (Measure.ae_ae_comm (p := fun (w : Smp) s => (s, w) ∈ M) (mM.preimage measurable_swap)).2 (ae_of_all _ hM)
  filter_upwards [E1, ae_of_ae_map mg.aemeasurable (hV.2.1 dWin _ Lg P127.conn_disk), ad.ae_eq_mk] with w a1 a2 a3
  rw [scaled_field, a3]
  exact ⟨a2, a1.mono fun s hs => hM' s w hs a2⟩

/-- The field of the disk itself. -/
theorem root_metric : ∀ᵐ w ∂law, InteriorMetric (points dWin) (localProxy dWin (unitField 2 w.1.1.1)) := by
  obtain ⟨-, -, -, -, -, -, -, hV⟩ := P124.D4_6_proxy_repaired_of
  exact disk_ae (ae_of_ae_map P485.measurable_unit.aemeasurable
    (hV.2.1 dWin _ (loc_K (P := S05.K 2 1) measurable_id Measure.map_id) P127.conn_disk))

/-- The automorphism `mv` as an element of the group. -/
theorem mv_aut (p : S05.D × S05.D) (s : DiskAut) {z : ℂ} (hz : z ∈ points dWin) :
    P157.mv p (autMap s z) = autMap (P88.autM (P88.autM (P107.G p.1) (P88.autI (P107.G p.2))) s) z := by
  have h1 : ‖z‖ ≤ 1 := (P88.mem_disk.1 hz).le
  rw [P88.autM_map _ _ h1, P88.autM_map _ _ (P88.autMap_le s h1)]; rfl

/-- A piece is one of the cuts. -/
theorem piece_cut {w : Smp} {n : ℕ} {c : PinchDisk S05.D} (hc : pc w n = some c) : ∃ k, (br w).exploration.offspring k = some c := by
  unfold pc at hc
  split at hc
  · cases hc
  · unfold S07.jumpComponent at hc
    split_ifs at hc with he
    exact ⟨_, hc⟩

/-- **`P650.Gap5`.** -/
theorem Gap5_of : CriticalFK.P650.Gap5 := by
  intro hR hF _
  filter_upwards [hF, root_metric, ae_all_iff.2 chart_rule, ae_all_iff.2 fun n => ae_all_iff.2 (kid_rule hR n), ae_all_iff.2 len_eq]
    with w hF h2 hC hK hL n c hc
  have f := hF n c hc
  obtain ⟨k, hk⟩ := piece_cut hc
  obtain ⟨h1, hK⟩ := hK n k
  rw [← hL k c hk] at h1 hK
  set u := unitField 2 w.1.1.1
  set g := unitField 2 (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1) with hg
  have e : g = chg 2 dWin (cht w n) u := (scaled_field _ _).trans f.unit.symm
  have ec : cht w n = c.chart ∘ P157.mv (P650.unit c, dsk w n) := by unfold cht; rw [hc]
  have ek : chC k (br w) = c.chart := by funext z; unfold chC; rw [hk]; rfl
  obtain ⟨s, b1, b2⟩ := (((P88.qmp_left (P88.autM (P107.G (P650.unit c)) (P88.autI (P107.G (dsk w n))))).ae (hC k)).and hK).exists
  set Ψ := chC k (br w) ∘ autMap (P88.autM (P88.autM (P107.G (P650.unit c)) (P88.autI (P107.G (dsk w n)))) s)
  have hΨ : EqOn Ψ (cht w n ∘ autMap s) (points dWin) := fun z hz => by
    show chC k (br w) _ = cht w n (autMap s z)
    rw [ek, ec, Function.comp_apply, mv_aut _ s hz]
  have cΨ : Conf Ψ dWin dWin := conf_congr (f.conf.comp (P88.conf_aut s)) hΨ
  obtain ⟨i1, G1⟩ := b1 cΨ
  have c1 : Cmp (points dWin) (localProxy dWin (chg 2 dWin Ψ u)) (fun x y => localProxy dWin u (Ψ x) (Ψ y))
      fun x => chargeWeight 2 * Real.log ‖deriv Ψ x‖ :=
    cmp_of_near dWin.isOpen (cont_logderiv cΨ _) (B := fun x y => localProxy dWin u (Ψ x) (Ψ y)) fun z hz => pt_of_len i1 h2 cΨ hz (G1 z hz)
  have G := goal_of_common f.conf (P107.aut_onto s) e h1 h2 hΨ c1 b2
  rw [e] at h1 G
  exact change_of_goal f.conf e h1 h2 G

end CriticalFK.P1721

#print axioms CriticalFK.P1721.Gap5_of
