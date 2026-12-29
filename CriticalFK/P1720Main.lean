import CriticalFK.P1720Indep
import CriticalFK.P1720Enc
import CriticalFK.P650Plan
import CriticalFK.P155Push

/-! P1720: **`P650.Gap4`**: the fields of the pieces are independent free fields, given path, disks and charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1720
open S44 (levelLaw)
open S07 (cutIndex cutReadout)
open P650

variable {w w' : Smp}

/-! ## What the past reads -/

theorem same_br (h : smp w = smp w') : br w = br w' := by rw [br_eq, br_eq, h]
theorem same_pc (h : smp w = smp w') (n : ℕ) : pc w n = pc w' n := by unfold pc path; rw [same_br h]

theorem same_dsk (h : smp w = smp w') (he : ex w.2 = ex w'.2) (n : ℕ) : dsk w n = dsk w' n := by
  have e1 : (w.2 n).1 = (w'.2 n).1 := congrFun (congrArg Prod.fst he) n
  have e2 : (w.2 n).2.1 = (w'.2 n).2.1 := congrFun (congrArg Prod.snd he) n
  unfold dsk rt; rw [same_pc h, e1, e2]

theorem same_past (h : smp w = smp w') (he : ex w.2 = ex w'.2) : past w = past w' := by
  have e1 : path w = path w' := by unfold path; rw [same_br h]
  have e2 : dsk w = dsk w' := funext (same_dsk h he)
  have e3 : ∀ n, cht w n = cht w' n := fun n => by unfold cht; rw [same_pc h, same_dsk h he]
  unfold past step
  simp only [e1, e2, e3]

/-! ## The field of a piece from the raw field -/

/-- The automorphism of the piece `n`, on fields. -/
def turn (w : Smp) (n : ℕ) (f : Fld dWin) : Fld dWin :=
  match pc w n with
  | none => f
  | some c => pullAdd dWin (P157.mv (unit c, dsk w n)) (fun _ => 0) f

theorem same_turn (h : smp w = smp w') (he : ex w.2 = ex w'.2) (n : ℕ) : turn w n = turn w' n := by
  funext f; unfold turn; rw [same_pc h, same_dsk h he]

theorem turn_law (w : Smp) (n : ℕ) : MeasurePreserving (turn w n) (levelLaw 0) (levelLaw 0) := by
  unfold turn
  cases pc w n with
  | none => exact MeasurePreserving.id _
  | some c => exact turn_pres _

theorem turns_law (w : Smp) : MeasurePreserving (fun (f : ℕ → Fld dWin) n => turn w n (f n)) (Measure.infinitePi fun _ : ℕ => levelLaw 0)
    (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
  refine ⟨measurable_pi_iff.2 fun n => (turn_law w n).measurable.comp (measurable_pi_apply n), ?_⟩
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => levelLaw 0) fun n => (turn_law w n).measurable]
  exact congrArg _ (funext fun n => (turn_law w n).map_eq)

theorem pc_eq (w : Smp) (n : ℕ) : pc w n = (cutIndex (br w) n).bind (br w).exploration.offspring := by
  unfold pc cutIndex path S07.jumpComponent
  cases S07.jumpEnumeration (S07.branchPath (br w)) n with
  | none => rfl
  | some j =>
    simp only
    split_ifs <;> rfl

theorem fld_none {n : ℕ} (h : pc w n = none) : fld w n = (w.2 n).2.2 := by unfold fld; rw [h]
theorem fld_some {n : ℕ} {c : S05.PinchDisk S05.D} (h : pc w n = some c) :
    fld w n = pullAdd dWin (c.chart ∘ P157.mv (unit c, dsk w n)) (fun _ => -S44.cutConst 0 c) w.1.2.2 := by unfold fld cht; rw [h]

theorem fld_eq (V : Ver) (h : V.Ok (smp w)) (n : ℕ) : fld w n = turn w n (V.raw w n) := by
  unfold Ver.raw Ver.get Ver.cd
  by_cases h0 : V.J n (smp w) = 0
  · have e : pc w n = none := by rw [pc_eq, br_eq, num_zero.1 ((h.num n).trans h0)]; rfl
    rw [fld_none e]
    simp only [h0, ite_true]
    unfold turn; rw [e]
  · obtain ⟨x, h1, h2, h3⟩ := h.cut V h0
    have e : pc w n = some (S05.pinchChild 2 (smp w).1 (smp w).2 x) := by rw [pc_eq, br_eq, h1, Option.bind_some, h3]
    obtain ⟨-, c2, c3⟩ := h.data _ x h2
    rw [fld_some e]
    simp only [h0, ite_false]
    rw [c2, c3, lev_rd]
    unfold turn; rw [e]
    exact pull_split (h.conf _ x h2) _ _ _

/-! ## The past in a standard Borel space -/

abbrev E1 := (S05.MarkedD × EG) × Xt
def e1 (x : P475.Cs × Xt) : E1 := ((x.1.1, enc x.1.2), x.2)
theorem meas_e1 : Measurable e1 := (measurable_fst.fst.prodMk (meas_enc.comp measurable_fst.snd)).prodMk measurable_snd

def Gw : Set Smp := {w | Nc (smp w).2}

theorem gw_ae (hC : S44.CritMap_exists) : ∀ᵐ w ∂law, w ∈ Gw :=
  pres_inp.quasiMeasurePreserving.ae (P475.ae_pull meas_fresh inp_fresh (sample_nc hC _ marks_ae))

theorem e1_inj (h : w ∈ Gw) (h' : w' ∈ Gw) (e : e1 (q0 w) = e1 (q0 w')) : smp w = smp w' ∧ ex w.2 = ex w'.2 :=
  ⟨Prod.ext (congrArg (fun z => z.1.1) e) (enc_inj h h' (congrArg (fun z => z.1.2) e)), congrArg (fun z => z.2) e⟩

theorem std_E1 : StandardBorelSpace E1 := by
  have := P155.marked_standard
  have := standard_D
  have a1 : StandardBorelSpace (ℝ × ℝ × ℝ≥0) := inferInstance
  have a2 : StandardBorelSpace (ℂ × ℂ × ℝ × ℝ × ℝ≥0) := StandardBorelSpace.prod
  have a3 : StandardBorelSpace (ℕ → ℂ × ℂ × ℝ × ℝ × ℝ≥0) := StandardBorelSpace.pi_countable
  have a4 : StandardBorelSpace EG := StandardBorelSpace.prod
  have a5 : StandardBorelSpace (S05.MarkedD × EG) := StandardBorelSpace.prod
  have a6 : StandardBorelSpace Xt := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

/-- **`P650.Gap4`.** -/
theorem Gap4_of (hf : CriticalFK.S44.Q13_fresh) (hC : CriticalFK.S44.CritMap_exists) : CriticalFK.P650.Gap4 := by
  intro hR _ hM
  obtain ⟨V⟩ := exists_ver hC
  have := standard_smp
  have := standard_fld
  have := std_E1
  have ap := past_meas hR hM
  have af : AEMeasurable fld law := AEMeasurable.of_eval hM.1
  obtain ⟨w0, -⟩ := (gw_ae hC).exists
  let _ : Nonempty Smp := ⟨w0⟩
  have mq : Measurable fun w => e1 (q0 w) := meas_e1.comp meas_q0
  have hl : law.map (fun w => (e1 (q0 w), V.raw w)) = (law.map fun w => e1 (q0 w)).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
    have h := congrArg (Measure.map (Prod.map e1 id)) (raw_law V hf)
    have h2 := Measure.map_prod_map (law.map q0) (Measure.infinitePi fun _ : ℕ => levelLaw 0) meas_e1 measurable_id
    rw [Measure.map_id, Measure.map_map meas_e1 meas_q0] at h2
    rw [Measure.map_map (meas_e1.prodMap measurable_id) (meas_q0.prodMk V.meas_raw), ← h2] at h
    exact h
  -- a sample with the given data
  let s : E1 → Smp := Function.invFunOn (fun w => e1 (q0 w)) Gw
  have hs : ∀ w ∈ Gw, smp w = smp (s (e1 (q0 w))) ∧ ex w.2 = ex (s (e1 (q0 w))).2 := fun w hw => by
    have h : ∃ a ∈ Gw, (fun w => e1 (q0 w)) a = e1 (q0 w) := ⟨w, hw, rfl⟩
    exact e1_inj hw (Function.invFunOn_mem h) (Function.invFunOn_eq h).symm
  refine fresh_through mq.aemeasurable V.meas_raw.aemeasurable hl ap af (Ψ := fun e => past (s e)) (R := fun e f n => turn (s e) n (f n))
    (fun e => turns_law (s e)) ?_ ?_
  · filter_upwards [gw_ae hC] with w hw
    exact same_past (hs w hw).1 (hs w hw).2
  · filter_upwards [gw_ae hC, V.ok_ae] with w hw hk
    funext n
    rw [fld_eq V hk n, same_turn (hs w hw).1 (hs w hw).2 n]

end CriticalFK.P1720
