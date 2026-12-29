import CriticalFK.P1717Scale
import CriticalFK.P650Plan
import CriticalFK.P475LawsPast
import CriticalFK.P475Kids
import CriticalFK.P475Switch
import CriticalFK.P201Loops
import CriticalFK.P460LoopsMain
import CriticalFK.P460Trunk
import CriticalFK.P474Nondegenerate

/-! P1717, part 2: the branch of the sample has the law of a critical cut, and the classes of finitely many used labels are, given the path,
independent classes of critical disks of length 1. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1717
open S04 (DiskState)
open S44 (levelLaw critLaw)
open S07 (freshMarked branchPath cutReadout CriticalBranch MatchedJumps CornerRegular CornerPath IsJump jumpEnumeration branchJumpPayload
  branchJumpKernel FullMarkedLaw)
open P475 (lbl lpick per)
open P650 (clsLaw inpLaw extLaw law Smp Ext path pc rt)

/-- The branch, read from disk, fraction and field. -/
def brI (v : P650.Inp) : CriticalBranch := cutReadout 2 (P475.tri v)
def pI (v : P650.Inp) : CornerPath := branchPath (brI v)

theorem path_eq (w : Smp) : path w = pI w.1 := rfl

theorem inp_of (h5 : S44.P5_3) (hu : S44.TourUnique) (hf : S44.Q13_fresh) (hb : S44.Q17_return) : P475.Inp :=
  ⟨P201.U6_1a_new, P460.Q13_trunk_of, P474.critMap_exists_of h5, hu, P463.Q13_transport_of, P460.Q13_loops_of P201.U6_1a_new, hf, h5, hb⟩

theorem tri_pres : MeasurePreserving P475.tri inpLaw ((P475.mkd (S05.K 2 1)).prod critLaw) :=
  P475.tri_law P463.Q13_transport_of P650.one_ae (P475.near_K one_pos)

theorem marks : ∀ᵐ d ∂P475.mkd (S05.K 2 1), P112.Marks d := P650.marks_ae

theorem sim_one : P475.Sim (Measure.dirac (1 : ℝ)) (S05.K 2 1) := by
  have h := P475.sim_mix P650.one_ae
  rwa [Measure.dirac_bind P475.meas_K] at h

theorem reg_ae (hc : S44.Q17_clock) : ∀ᵐ v ∂inpLaw, MatchedJumps (brI v) ∧ CornerRegular (pI v) := by
  refine tri_pres.quasiMeasurePreserving.ae (p := fun p => MatchedJumps (cutReadout 2 p) ∧ CornerRegular (branchPath (cutReadout 2 p))) ?_
  have h := P475.ae_mixed P650.one_ae (q := fun p => MatchedJumps (cutReadout 2 p) ∧ CornerRegular (branchPath (cutReadout 2 p)))
    fun σ hσ => (hc σ hσ).mono fun p hp => ⟨hp.2.2.1, hp.1⟩
  rwa [Measure.dirac_bind P475.meas_K] at h

theorem nd (hc : S44.Q17_clock) : P475.Nd (Measure.dirac (1 : ℝ)) inpLaw brI :=
  ⟨⟨S05.K 2 1, P475.tri, inferInstance, sim_one, tri_pres.measurable.aemeasurable, tri_pres.map_eq, ae_of_all _ fun _ => rfl⟩, reg_ae hc⟩

theorem pI_meas (I : P475.Inp) (hc : S44.Q17_clock) : AEMeasurable pI inpLaw := (nd hc).path I P650.one_ae

theorem pI_law (I : P475.Inp) (hc : S44.Q17_clock) : inpLaw.map pI = S07.uniformSplitLaw 1 := by
  have h := (nd hc).path_law I hc P475.lengthReadout_two_of P650.one_ae
  rwa [Measure.dirac_bind (P156.measurable_uniform P149.L5_1_of)] at h

/-! ## Used labels -/

/-- The test at the piece with the label `k`. -/
def pay (t : ℕ → Set S05.D) (k : ℕ) (v : P650.Inp) : ℝ≥0∞ := branchJumpPayload (brI v) (lpick k (pI v)) (tst (t k))

/-- All labels in `S` are used. -/
def used (S : Finset ℕ) : Set CornerPath := {v | ∀ k ∈ S, v ∈ lbl k}

theorem meas_used (S : Finset ℕ) : MeasurableSet (used S) := by
  have e : used S = ⋂ k ∈ S, lbl k := by ext v; simp [used]
  rw [e]; exact Finset.measurableSet_biInter S fun k _ => P475.meas_lbl k

/-- The jumps with the labels in `S`; if they are not all used, other places. -/
def pk (S : Finset ℕ) (v : CornerPath) (i : Fin S.card) : ℝ≥0 × S07.Side :=
  if v ∈ used S then lpick (S.equivFin.symm i) v else (((i : ℕ) : ℝ≥0), .left)

theorem meas_pk (S : Finset ℕ) : Measurable (pk S) :=
  Measurable.of_eval fun _ => Measurable.ite (meas_used S) (P475.meas_lpick _) measurable_const

theorem pk_used {S : Finset ℕ} {v : CornerPath} (h : v ∈ used S) (i : Fin S.card) : pk S v i = lpick (S.equivFin.symm i) v := ite_eq_left h

theorem pk_inj (S : Finset ℕ) (v : CornerPath) : Function.Injective (pk S v) := by
  intro i j e
  by_cases h : v ∈ used S
  · rw [pk_used h, pk_used h] at e
    have h1 := P475.lpick_some (h _ (S.equivFin.symm i).2)
    have h2 := P475.lpick_some (h _ (S.equivFin.symm j).2)
    rw [← e] at h2
    exact S.equivFin.symm.injective (Subtype.ext ((P142.isJumpEnumeration.2 v).2 _ _ _ h1 h2))
  · have e1 : pk S v i = (((i : ℕ) : ℝ≥0), .left) := ite_eq_right h
    have e2 : pk S v j = (((j : ℕ) : ℝ≥0), .left) := ite_eq_right h
    rw [e1, e2] at e
    exact Fin.ext (Nat.cast_injective (Prod.mk.inj e).1)

theorem prod_fin (S : Finset ℕ) (g : ℕ → ℝ≥0∞) : ∏ i : Fin S.card, g (S.equivFin.symm i) = ∏ k ∈ S, g k :=
  (Equiv.prod_comp S.equivFin.symm fun x : S => g x).trans (Finset.prod_coe_sort S g)

/-- The tests at the used labels are measurable up to null sets. -/
theorem pay_meas (I : P475.Inp) {t : ℕ → Set S05.D} (mt : ∀ k, MeasurableSet (t k)) (S : Finset ℕ) {B : Set CornerPath}
    (mB : MeasurableSet B) (hB : B ⊆ used S) : AEMeasurable (fun v => (pI ⁻¹' B).indicator (fun v => ∏ k ∈ S, pay t k v) v) inpLaw := by
  let pick' : S05.E → Fin S.card → ℝ≥0 × Bool := fun e i => ((pk S (P475.ePath e) i).1, S07.toBool (pk S (P475.ePath e) i).2)
  have mb : Measurable S07.toBool := measurable_from_top
  have hp : P475.Vis pick' := by
    refine P475.vis_path (f := fun v i => ((pk S v i).1, S07.toBool (pk S v i).2)) (measurable_pi_iff.2 fun i => ?_)
    have h1 := (measurable_pi_apply i).comp (meas_pk S)
    exact h1.fst.prodMk (mb.comp h1.snd)
  have N := P475.nice_pay P475.lengthReadout_two_of (P475.visS_path mB) hp (f := fun i => tst (t (S.equivFin.symm i)))
    (fun i => measurable_tst (mt _)) (fun i => tst_inv _) fun i d => tst_le _ d
  have h := (N.ae I.map marks)
  rw [← tri_pres.map_eq] at h
  refine (h.comp_measurable tri_pres.measurable).congr (ae_of_all _ fun v => ?_)
  show (P475.ePath ⁻¹' B).indicator (fun e => ∏ i, S05.jumpPayload e (pick' e i) (tst (t (S.equivFin.symm i)))) (brI v).exploration =
    (pI ⁻¹' B).indicator (fun v => ∏ k ∈ S, pay t k v) v
  by_cases hv : pI v ∈ B
  · rw [indicator_of_mem (show (brI v).exploration ∈ P475.ePath ⁻¹' B from hv), indicator_of_mem (show v ∈ pI ⁻¹' B from hv), ← prod_fin S]
    refine Finset.prod_congr rfl fun i _ => ?_
    show branchJumpPayload (brI v) (pk S (pI v) i) _ = _
    rw [pk_used (hB hv)]; rfl
  · rw [indicator_of_notMem (show (brI v).exploration ∉ P475.ePath ⁻¹' B from hv), indicator_of_notMem (show v ∉ pI ⁻¹' B from hv)]

/-- **Used labels**: given the path, the tests are independent. -/
theorem pay_int (I : P475.Inp) (hc : S44.Q17_clock) {t : ℕ → Set S05.D} (mt : ∀ k, MeasurableSet (t k)) (S : Finset ℕ) {B : Set CornerPath}
    (mB : MeasurableSet B) (hB : B ⊆ used S) :
    ∫⁻ v, (pI ⁻¹' B).indicator (fun v => ∏ k ∈ S, pay t k v) v ∂inpLaw = inpLaw (pI ⁻¹' B) * ∏ k ∈ S, clsLaw (t k) := by
  have nB : NullMeasurableSet (pI ⁻¹' B) inpLaw := (pI_meas I hc).nullMeasurableSet_preimage mB
  have h := (nd hc).full I hc P475.lengthReadout_two_of P650.one_ae S.card (pk S) (meas_pk S) (pk_inj S) (fun i => tst (t (S.equivFin.symm i)))
    (fun i => measurable_tst (mt _)) (fun i => tst_inv _) (fun i d => tst_le _ d) B mB fun v hv i => by
      rw [pk_used (hB hv)]; exact P475.lpick_jump (hB hv _ (S.equivFin.symm i).2)
  rw [lintegral_indicator₀ nB]
  have cg : ∀ {f g : P650.Inp → ℝ≥0∞}, (∀ v ∈ pI ⁻¹' B, f v = g v) → ∫⁻ v in pI ⁻¹' B, f v ∂inpLaw = ∫⁻ v in pI ⁻¹' B, g v ∂inpLaw :=
    fun h => lintegral_congr_ae ((ae_restrict_iff'₀ nB).2 (ae_of_all _ h))
  refine (cg ?_).trans (h.trans ((cg (g := fun _ => ∏ k ∈ S, clsLaw (t k)) ?_).trans ?_))
  · intro v hv
    show ∏ k ∈ S, pay t k v = ∏ i, branchJumpPayload (brI v) (pk S (pI v) i) _
    rw [← prod_fin S]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pk_used (hB hv)]; rfl
  · intro v hv
    show ∏ i, branchJumpKernel (brI v) (pk S (pI v) i) _ = _
    rw [← prod_fin S]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pk_used (hB hv)]
    exact tst_int (mt _) (abs_pos.2 (P475.lpick_jump (hB hv _ (S.equivFin.symm i).2)).2.2)
  · rw [setLIntegral_const, mul_comm]

/-- The piece at a used label. -/
theorem pay_eq {t : ℕ → Set S05.D} {w : Smp} (hM : MatchedJumps (brI w.1)) {k : ℕ} (h : pI w.1 ∈ lbl k) :
    (t k).indicator 1 (rt w k) = pay t k w.1 := by
  obtain ⟨n, ⟨ch, h1, h2, h3⟩, -⟩ := hM.2 _ (P475.lpick_jump h)
  have H : ∃ n c, (brI w.1).exploration.offspring n = some c ∧ c.time = (lpick k (pI w.1)).1 ∧ c.side = S07.toBool (lpick k (pI w.1)).2 :=
    ⟨n, ch, h1, h2, h3⟩
  obtain ⟨c, hc, -⟩ := Nat.find_spec H
  have e1 : S07.jumpComponent (brI w.1) (lpick k (pI w.1)).1 (lpick k (pI w.1)).2 = some c := (dite_eq_left H).trans hc
  have e2 : pc w k = some c := by
    unfold pc
    rw [path_eq, P475.lpick_some h]; exact e1
  have e3 : pay t k w.1 = tst (t k) c.disk := by
    unfold pay branchJumpPayload S05.jumpPayload
    rw [show S05.cutAt (brI w.1).exploration (lpick k (pI w.1)).1 (S07.toBool (lpick k (pI w.1)).2) = some c from e1]
  obtain ⟨-, -, -, e4⟩ := P475.child_per (p := P475.tri w.1) hc
  rw [e3]
  unfold rt tst P650.unit unitD
  rw [e2, ← e4]

theorem unused_eq {w : Smp} {k : ℕ} (h : pI w.1 ∉ lbl k) : rt w k = P107.root 2 (w.2 k).1 := by
  have e : jumpEnumeration (pI w.1) k = none := by
    by_contra hn; exact h (Option.isSome_iff_ne_none.2 hn)
  unfold rt pc
  rw [path_eq, e]

end CriticalFK.P1717
