import CriticalFK.P1944Slots
import CriticalFK.P1853Seen
import CriticalFK.P1854Past
import CriticalFK.P231Slots

/-! P1944: null sets. Facts on almost every signed field hold in almost every scene (`scene_ae`); the germ of one side with its tape has the law
`seedLaw` (`side_ae`); from the rays in one disk to all births (`shown_ae`); the root disks read their callers (`root_reads`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1944
open P1854
open S10 (AuxiliaryField auxiliaryLaw heightGap)
open S44 (levelLaw)

variable {Λ : Measure Scene}

/-! ### The signed field -/

theorem class_sphere : I01.pairContinuumClass.map Prod.fst ≪ S09.sphereMarkedLaw := by
  unfold I01.pairContinuumClass
  rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-- **From the auxiliary field to the scene.** -/
theorem scene_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (h : IsScene Λ) {R : AuxiliaryField → Prop} (hR : ∀ᵐ J ∂auxiliaryLaw, R J) :
    ∀ᵐ S ∂Λ, R S.field := by
  obtain ⟨N,hN,hNm,hs⟩ := P1853.painted_ae hC h6 hR
  have a1 : ∀ᵐ e ∂Λ.map Scene.face, ∀ᵐ w ∂P705.paintedKernel .marks e.1, w.1 ∉ N :=
    h.sphere.ae_le (ae_of_ae_map measurable_fst.aemeasurable (class_sphere.ae_le hs))
  let v : K13.Sphered → K13.Input := fun e => (fun _ => .inl (),(e,fun _ _ => false))
  have mv : Measurable v := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have mk : Measurable fieldOf := K13.fieldPair_measurable.comp mv
  have mN : MeasurableSet {p : K13.Sphered × AuxiliaryField | p.2 ∈ N} := measurable_snd hNm
  have mS : Measurable fun S : Scene => (S.face,S.field) := measurable_fst.fst.prodMk measurable_fst.snd.fst
  have h2 : Λ.map (fun S => (S.face,S.field)) {p : K13.Sphered × AuxiliaryField | p.2 ∈ N} = 0 := by
    rw [h.field, Measure.bind_apply mN mk.aemeasurable,
      lintegral_eq_zero_iff (f := fun v => fieldOf v {p | p.2 ∈ N}) ((Measure.measurable_coe mN).comp mk)]
    filter_upwards [a1] with e he
    have mp : Measurable fun w => K13.paintSample (K13.frame e.1.1) e.1 w :=
      (P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := e.1))
    have mw : Measurable fun w => ((e,(K13.paintSample (K13.frame e.1.1) e.1 w).1) : K13.Sphered × AuxiliaryField) := measurable_const.prodMk mp.fst
    rw [P705.paintedKernel_apply] at he
    have h4 := ae_of_ae_map mp.aemeasurable he
    change K13.fieldPair (v e) _ = 0
    unfold K13.fieldPair
    rw [Measure.map_apply mw mN]
    exact measure_eq_zero_iff_ae_notMem.2 h4
  have h5 := measure_eq_zero_iff_ae_notMem.1 h2
  exact (ae_of_ae_map mS.aemeasurable h5).mono fun r hr => by by_contra hc; exact hr (hN hc)

/-! ### One side -/

instance level_prob : IsProbabilityMeasure (levelLaw 0) := by unfold S44.levelLaw; exact P231.gff_prob 0

theorem germ_meas (b : Bool) : Measurable fun S : Scene => S.germ b := (measurable_pi_apply b).comp measurable_snd.snd.fst

/-- The germ of a side: a critical disk with a free field. -/
theorem germ_law [IsProbabilityMeasure (S05.K 2 1)] (h : IsScene Λ) (b : Bool) : Λ.map (fun S => S.germ b) = germLaw := by
  have := h.prob
  have mF : Measurable fun S : Scene => ((S.len,(fun b => (S.germ b).1),S.side),fun b => (S.germ b).2) :=
    (measurable_snd.fst.prodMk ((measurable_pi_iff.2 fun b => (germ_meas b).fst).prodMk measurable_snd.snd.snd)).prodMk
      (measurable_pi_iff.2 fun b => (germ_meas b).snd)
  have m1 : Measurable fun S : Scene => (S.len,fun b => (S.germ b).1) := measurable_snd.fst.prodMk (measurable_pi_iff.2 fun b => (germ_meas b).fst)
  have d1 : Λ.map (fun S => (S.germ b).1) = S05.K 2 1 := by
    have e1 : Λ.map (fun S => (S.germ b).1) = (Λ.map (fun S => (S.len,fun b => (S.germ b).1))).map (fun x : ℝ × (Bool → S05.D) => x.2 b) :=
      (Measure.map_map (μ := Λ) (g := fun x : ℝ × (Bool → S05.D) => x.2 b) ((measurable_pi_apply b).comp measurable_snd) m1).symm
    have hu : S48.mixedLength univ = 1 := by
      have g : (Λ.map (fun S => (S.len,fun b => (S.germ b).1))) univ = 1 := by rw [Measure.map_apply m1 MeasurableSet.univ]; exact measure_univ
      rw [h.disks, ← univ_prod_univ, Measure.prod_prod, show (Measure.pi fun _ : Bool => S05.K 2 1) univ = 1 from measure_univ, mul_one] at g
      exact g
    rw [e1, h.disks]
    change Measure.map ((fun x : Bool → S05.D => x b) ∘ Prod.snd) _ = _
    rw [← Measure.map_map (measurable_pi_apply b) measurable_snd, Measure.map_snd_prod, hu, one_smul]
    exact (measurePreserving_eval (fun _ : Bool => S05.K 2 1) b).map_eq
  have m2 : Measurable fun S : Scene => (S.len,(fun b => (S.germ b).1),S.side) := mF.fst
  have mg : Measurable fun x : ℝ × (Bool → S05.D) × (Bool → SideMap) => x.2.1 b := (measurable_pi_apply b).comp measurable_snd.fst
  have : IsProbabilityMeasure (Λ.map fun S => (S.len,(fun b => (S.germ b).1),S.side)) := (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance
  have e2 : Λ.map (fun S => S.germ b) = (Λ.map (fun S => ((S.len,(fun b => (S.germ b).1),S.side),fun b => (S.germ b).2))).map
      (Prod.map (fun x : ℝ × (Bool → S05.D) × (Bool → SideMap) => x.2.1 b) (fun y : Bool → Fld dWin => y b)) := by
    rw [Measure.map_map (mg.prodMap (measurable_pi_apply b)) mF]; rfl
  rw [e2, h.free, ← Measure.map_prod_map _ _ mg (measurable_pi_apply b), Measure.map_map mg m2, (measurePreserving_eval (fun _ : Bool => levelLaw 0) b).map_eq]
  unfold germLaw
  rw [← d1]; rfl

/-- **One side with its tape** is a seed. -/
theorem side_ae [IsProbabilityMeasure (S05.K 2 1)] (h : IsScene Λ) {R : P1854.Seed → Prop} (hR : ∀ᵐ ζ ∂seedLaw, R ζ) : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ b, R (p.1.germ b,p.2 b) := by
  have := h.prob
  refine ae_all_iff.2 fun b => ?_
  have p1 : MeasurePreserving (fun S : Scene => S.germ b) Λ germLaw := ⟨germ_meas b, germ_law h b⟩
  have p2 := p1.prod (measurePreserving_eval (fun _ : Bool => tapeLaw) b)
  exact p2.quasiMeasurePreserving.ae hR

/-! ### All births of one seed -/

theorem marks_at (B : List ℕ) : P660.marksLaw.map (fun m => m B) = markLaw := by
  unfold P660.marksLaw markLaw
  exact Measure.infinitePi_map_eval (fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw) B

/-- **From one disk to all addresses**: disk and field at B are free of the marks at B. -/
theorem shown_ae [IsProbabilityMeasure (S05.K 2 1)] (hc : ∀ a, ChainAt a) {R : S05.D → Fld dWin → Mark → Prop} (hR : ∀ᵐ x ∂germLaw.prod markLaw, R x.1.1 x.1.2 x.2) :
    ∀ᵐ ζ ∂seedLaw, ∀ B, R (gift ζ.1 ζ.2 B).disk (gift ζ.1 ζ.2 B).field (ζ.2.1 B) := by
  refine ae_all_iff.2 fun B => ?_
  have hp : IsProbabilityMeasure germLaw := by unfold germLaw; infer_instance
  have hs : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
  obtain ⟨m0, h0⟩ := (hc B).free
  have mr : AEMeasurable (fun ζ : P1854.Seed => rest ζ B) seedLaw := m0.snd
  have hr : IsProbabilityMeasure (seedLaw.map fun ζ => rest ζ B) := (Measure.isProbabilityMeasure_map_iff mr).2 inferInstance
  have mm : Measurable fun x : ((P908.Coord × ℝ × Bool) × P660.Marks) × Spares => x.1.2 B := (measurable_pi_apply B).comp measurable_fst.snd
  have e1 : (seedLaw.map fun ζ => rest ζ B).map (fun x => x.1.2 B) = markLaw := by
    rw [AEMeasurable.map_map_of_aemeasurable mm.aemeasurable mr]
    have p : MeasurePreserving (fun ζ : P1854.Seed => ζ.2.1 B) seedLaw markLaw := by
      have p1 : MeasurePreserving (Prod.snd : P1854.Seed → Tape) seedLaw tapeLaw := measurePreserving_snd
      have p2 : MeasurePreserving (Prod.fst : Tape → P660.Marks) tapeLaw P660.marksLaw := measurePreserving_fst
      exact (MeasurePreserving.mk (measurable_pi_apply B) (marks_at B)).comp (p2.comp p1)
    exact p.map_eq
  have q : Measure.QuasiMeasurePreserving (Prod.map id (fun x : ((P908.Coord × ℝ × Bool) × P660.Marks) × Spares => x.1.2 B))
      (germLaw.prod (seedLaw.map fun ζ => rest ζ B)) (germLaw.prod markLaw) :=
    ((MeasurePreserving.id germLaw).prod ⟨mm, e1⟩).quasiMeasurePreserving
  have h2 := q.ae hR
  rw [← h0] at h2
  exact ae_of_ae_map m0 h2

/-! ### The roots -/

/-- The value which `QuantumChart.pull` takes if there is no reading. -/
def junk : Fld dWin := Classical.choice ⟨0⟩

/-- A free field with a constant is not the junk value. -/
theorem apart_ae [IsProbabilityMeasure (S05.K 2 1)] : ∀ᵐ ζ ∂seedLaw, ∀ z : ℤ, shift (gift ζ.1 ζ.2 []).field (z * heightGap) ≠ junk := by
  refine ae_all_iff.2 fun z => ?_
  obtain ⟨N, mN, fN, nN⟩ := P231.exists_atom_cover (shift junk (-(z * heightGap)))
  have h1 : ∀ᵐ h ∂levelLaw 0, h ∉ N := by unfold S44.levelLaw; exact measure_eq_zero_iff_ae_notMem.1 (nN 0)
  have q : Measure.QuasiMeasurePreserving (fun ζ : P1854.Seed => ζ.1.2) seedLaw (levelLaw 0) := by
    have hp : IsProbabilityMeasure germLaw := by unfold germLaw; infer_instance
    exact Measure.QuasiMeasurePreserving.comp (g := (Prod.snd : Germ → Fld dWin)) Measure.quasiMeasurePreserving_snd Measure.quasiMeasurePreserving_fst
  filter_upwards [q.ae h1] with ζ hζ e
  refine hζ ?_
  have : ζ.1.2 = shift junk (-(z * heightGap)) := by rw [← e]; exact (P227.shift_back _ _).symm
  rwa [this]

/-- **The root disk reads its caller.** -/
theorem root_reads {S : Scene} {τ : Tapes} {A : Adr} {n : ℕ} (hl : 0 < lenAt S τ A) (h : Cell S τ A n)
    (hi : ∃ z : ℤ, (K13.caller S.bare n).node.mean = z) (ha : ∀ z : ℤ, shift (giftAt S τ A).field (z * heightGap) ≠ junk) :
    ReadN S τ A (K13.caller S.bare n).node := by
  refine ⟨hl, P231.fits_slot (cell_valid h), h.valid.2.2, ?_⟩
  have e : (chartAt S τ A).pull 0 (K13.caller S.bare n).node.field =
    shift (giftAt S τ A).field ((K13.caller S.bare n).node.mean * heightGap) := h.scalar
  by_cases hk : ∃ k, (chartAt S τ A).Pulls 0 (K13.caller S.bare n).node.field k
  · rw [← e]; exact Classical.epsilon_spec hk
  · exfalso
    obtain ⟨z, hz⟩ := hi
    rw [hz] at e
    exact ha z (e.symm.trans (P231.eps_default hk))

end CriticalFK.P1944
