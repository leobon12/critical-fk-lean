import CriticalFK.P997Mix
import CriticalFK.P998Law
import CriticalFK.P998Mix
import CriticalFK.P474Nondegenerate
import CriticalFK.P189Borel

/-! P997: **the family kernels do not depend on the chart** (`P932.Gap2`): for critical disks, and for the disks which are cut off at the
selected jumps, with labels which are read from the whole length path. The joint law of path and canonical roots is `P998.joint_law`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P997
open S05
open S07 (CornerPath cornerLaw sideJump IsJump signedInputLaw jumpComponent MatchedJumps)
open S44 (levelLaw)
open P475 (OK OA Tst LengthReadoutTwo)
open P998 (brc cutRoot rootLaw)

theorem std_D : StandardBorelSpace S05.D := by
  have := P189.finite_standard (X := ℂ)
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
  exact inferInstanceAs (StandardBorelSpace ((S04.StripField × FiniteMeasure ℂ × FiniteMeasure ℂ) × ℂ))

section
variable {ι : Type} {pick : CornerPath → ι → ℝ≥0 × S07.Side}

/-- The length of the disk at the selected jump. -/
def size (pick : CornerPath → ι → ℝ≥0 × S07.Side) (i : ι) (v : CornerPath) : ℝ := |sideJump v (pick v i).2 (pick v i).1|

theorem measurable_size (hp : Measurable pick) (i : ι) : Measurable (size pick i) := by
  have hq : Measurable fun v => pick v i := measurable_pi_iff.1 hp i
  have h3 : ∀ a, Measurable fun v : CornerPath => sideJump v a (pick v i).1 := fun a =>
    (P156.measurable_sideJump a).comp (measurable_id.prodMk hq.fst)
  have h4 : size pick i = fun v => |if (pick v i).2 = .left then sideJump v .left (pick v i).1 else sideJump v .right (pick v i).1| := by
    funext v
    unfold size
    rcases h5 : (pick v i).2 with _ | _ <;> simp
  rw [h4]
  exact (Measurable.ite (hq.snd (measurableSet_singleton _)) (h3 _) (h3 _)).abs

variable {z : ℝ × ℝ} {c : ℝ} {A : Set CornerPath}

/-- **The canonical roots of the cut disks are good for the labels**, which may depend on the whole path. -/
theorem roots_good [Fintype ι] (ht : S44.Q13_transport) (he : S44.CritMap_exists) (h : S44.P5_3) (hE : Expl c) (hz : z ∈ F04.positiveQuadrant)
    (hp : Measurable pick) (hi : ∀ v, Function.Injective (pick v)) (hA : MeasurableSet A)
    (hJ : ∀ v ∈ A, ∀ i, IsJump v (pick v i) ∧ sideJump v (pick v i).2 (pick v i).1 < 0) {lb : CornerPath → ℝ} (hl : Measurable lb)
    (hu : ∀ v, 0 < lb v ∧ lb v < 1) (i : ι) :
    ∀ᵐ w ∂P474.forkInput z c A, Gae c (cutRoot c pick w i) (lb (P474.inputPath c w)) := by
  have := std_D
  have := P474.signed_prob hz c
  have fμ : IsFiniteMeasure (P474.forkInput z c A) := by unfold P474.forkInput; infer_instance
  set Q := (cornerLaw z).restrict A with hQ
  have fQ : IsFiniteMeasure Q := by rw [hQ, ← P998.fork_path ht h hz c hA]; infer_instance
  have hJ' : ∀ v ∈ A, ∀ i, IsJump v (pick v i) := fun v hv i => (hJ v hv i).1
  have pos : ∀ v ∈ A, ∀ i, 0 < size pick i v := fun v hv i => abs_pos.2 (hJ v hv i).2.ne
  -- the law of length and label
  have ms := measurable_size hp i
  let g : CornerPath → ℝ × ℝ := fun v => (size pick i v, lb v)
  have mg : Measurable g := ms.prodMk hl
  have ha : Adm (Q.map g) := by
    refine (ae_map_iff mg.aemeasurable ((measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)))).2 ?_
    filter_upwards [ae_restrict_mem hA] with v hv using ⟨pos v hv i, hu v⟩
  -- canonical roots of the critical disks
  let r : (ℝ × ℝ) × S05.D → (ℝ × ℝ) × S05.D := fun w => (w.1, P107.root 2 w.2)
  have mr : Measurable r := measurable_fst.prodMk ((P107.measurable_root 2).comp measurable_snd)
  have k1 : ∀ᵐ w ∂Pm (Q.map g), Gae c (r w).2 (r w).1.2 := by
    have mo : MeasurableSet {w : (ℝ × ℝ) × S05.D | P107.Ok w.2} := measurable_snd P107.measurableSet_ok
    have ho : ∀ᵐ w ∂Pm (Q.map g), P107.Ok w.2 :=
      (Measure.ae_compProd_iff mo).2 (ha.mono fun q hq => P157.ok_ae P474.disk_limit hq.1)
    filter_upwards [ae_gae ht he h hE ha, ae_lab ha, ho] with w a b o using a.2.root hE b a.1 o
  -- one Borel set of good pairs
  have k2 : ∀ᵐ w ∂(Pm (Q.map g)).map r, Gae c w.2 w.1.2 := MoT.S34J1.ae_map' mr k1
  obtain ⟨B, hB0, mB, hB⟩ := k2.exists_measurable_mem
  have k3 : ∀ᵐ w ∂Pm (Q.map g), r w ∈ B := ae_of_ae_map mr.aemeasurable hB0
  have k4 : ∀ᵐ v ∂Q, ∀ᵐ d ∂S05.K 2 (size pick i v), (g v, P107.root 2 d) ∈ B :=
    ae_of_ae_map mg.aemeasurable (Measure.ae_ae_of_ae_compProd k3)
  have mBv : ∀ v, MeasurableSet {d : S05.D | (g v, d) ∈ B} := fun v => measurable_prodMk_left mB
  have k5 : ∀ᵐ v ∂Q, ∀ᵐ d ∂rootLaw pick v i, (g v, d) ∈ B := k4.mono fun v hv =>
    (ae_map_iff (P107.measurable_root 2).aemeasurable (mBv v)).2 hv
  -- the joint law of path and roots
  let κ : CornerPath → ι → Measure S05.D := fun v i => P998.fix ((0, 0, 0), 0) (rootLaw pick v i)
  have pκ : ∀ v i, IsProbabilityMeasure (κ v i) := fun v i => P998.fix_prob _ _
  have mκ : ∀ i, Measurable fun v => κ v i := fun i => (P998.measurable_fix _).comp (P998.measurable_rootLaw hp i)
  have eκ : ∀ v ∈ A, ∀ i, κ v i = rootLaw pick v i := fun v hv i => by
    have : IsProbabilityMeasure (S05.K 2 |sideJump v (pick v i).2 (pick v i).1|) := P474.disk_prob (pos v hv i)
    have : IsProbabilityMeasure (rootLaw pick v i) := by unfold rootLaw; infer_instance
    exact P998.fix_eq _ _
  have mp : AEMeasurable (P474.inputPath c) (P474.forkInput z c A) := (P998.aem_path ht h hz c).restrict
  have mR : AEMeasurable (cutRoot c pick) (P474.forkInput z c A) := (P998.aem_root ht h hz c hp).restrict
  have hj := P998.joint_law (Q := Q) (κ := κ) mp mR mκ fun B hB S hS => by
    rw [P998.rect ht h hz c hp hi hA hJ' B hB S hS]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_restrict_mem hA] with v hv
    exact Finset.prod_congr rfl fun i _ => by rw [eκ v hv i]
  have mS : MeasurableSet {x : CornerPath × (ι → S05.D) | (g x.1, x.2 i) ∈ B} :=
    ((mg.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)) mB
  have mM : Measurable fun v => (Measure.pi (κ v)).map (Prod.mk v) := P998.measurable_pair measurable_id (P998.measurable_pi_fam mκ)
  have k6 : ∀ᵐ x ∂P998.joint Q κ, (g x.1, x.2 i) ∈ B := by
    unfold P998.joint
    refine P11.ae_bind_of_measurable (P := Q) mM.aemeasurable mS ?_
    filter_upwards [k5, ae_restrict_mem hA] with v hv hvA
    refine (ae_map_iff measurable_prodMk_left.aemeasurable mS).2 ?_
    rw [← eκ v hvA i] at hv
    exact (Measure.quasiMeasurePreserving_eval (μ := κ v) i).ae hv
  rw [← hj] at k6
  exact (ae_of_ae_map (mp.prodMk mR) k6).mono fun w hw => hB _ hw

/-- The cut disks are regular. -/
theorem kids_OA (ht : S44.Q13_transport) (h : S44.P5_3) (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c, ∀ n ch, (brc c w).exploration.offspring n = some ch → OA ch.disk := by
  obtain ⟨T, hT, T0, T1⟩ := P475.exists_tstOA
  have hM : ∀ᵐ w ∂signedInputLaw z c, MatchedJumps (brc c w) := (P474.signed_good ht h hz c).mono fun w hw => hw.2.2.2.2.2.2.1
  have hO := P231.ae_child_test (P474.branch_aemeasurable ht h hz c) (P998.full_field ht h hz c) hM hT.meas hT.inv hT.le
    fun l hl => (lintegral_congr_ae (T0 l hl)).trans lintegral_zero
  filter_upwards [hO] with w hw n ch hc
  refine T1 _ ?_ (hw n ch hc)
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 w.1 (P231.gm c w.1 w.2) n).map _ = some ch from hc)
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  rw [← e]; rfl
end

theorem Gap2_after (hL : LengthReadoutTwo) : P932.Gap2 := by
  intro h1 htr hu _ ht h
  have he := P474.critMap_exists_of h
  have hE : ∀ c, Expl c := expl_of h1 htr he hu ht
  refine ⟨fun z hz c ι _ m pick lab hp hl hi hlu A hA hJ => ?_, fun s hs c m u hu => ?_⟩
  · have g1 : ∀ᵐ w ∂P474.forkInput z c A, ∀ i l, Gae c (cutRoot c pick w i) (lab (P474.inputPath c w) i l) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun l => roots_good ht he h (hE c) hz hp hi hA hJ
        (lb := fun v => lab v i l) ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hl)) (fun v => hlu v i l) i
    filter_upwards [g1, P998.ae_cut ht h hz c hA fun v hv i => (hJ v hv i).1, ae_restrict_of_ae (kids_OA ht h hz c)] with w a b o i
    obtain ⟨ch, hc, hok⟩ := b.2 i
    obtain ⟨n, hn, -⟩ := P229.component_mem hc
    have a' := a i
    rw [P998.cutRoot_some hc] at a'
    have hc' : jumpComponent (S44.branchInField w.1 c w.2) (pick (P474.inputPath c w) i).1 (pick (P474.inputPath c w) i).2 = some ch := hc
    unfold P474.freshFieldFamily P932.cutKernel
    rw [hc']
    exact kernel_root hL (hE c) (fun l => hlu _ i l) (o n ch hn) hok a'
  · have g1 : ∀ᵐ d ∂S05.K 2 s, ∀ i, Gae c d (u i) := ae_all_iff.2 fun i => ae_gae_one ht he h (hE c) hs (hu i)
    filter_upwards [g1, P475.ae_OA hs, P157.ok_ae P474.disk_limit hs] with d a o k
    exact kernel_root hL (hE c) hu o k fun i => (a i).root (hE c) (hu i) o k

end CriticalFK.P997
#print axioms CriticalFK.P997.Gap2_after
