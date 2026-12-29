import CriticalFK.P1942Plan
import CriticalFK.P650Geometry

/-! P1968: the laws of the casts: J' given the embedded sphere (`field_cast`), length and root disks (`disks_cast`), the free fields (`free_cast`);
and general facts on maps which preserve a measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1968
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942
open S44 (levelLaw)
open S10 (AuxiliaryField)
open S04 (CircleLength)

section general
variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

/-- A kernel which does not see the map S. -/
theorem push {μ : Measure A} [SFinite μ] {κ : Kernel A B} [IsSFiniteKernel κ] {S : A → A} (hS : MeasurePreserving S μ μ) (h : ∀ a, κ (S a) = κ a) :
    MeasurePreserving (fun p : A × B => (S p.1,p.2)) (μ ⊗ₘ κ) (μ ⊗ₘ κ) := by
  have m : Measurable fun p : A × B => (S p.1,p.2) := (hS.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨m, ?_⟩
  ext s hs
  rw [Measure.map_apply m hs, Measure.compProd_apply (m hs), Measure.compProd_apply hs,
    ← hS.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)]
  exact lintegral_congr fun a => by rw [h]; rfl

/-- A density which does not see the map S. -/
theorem push_density {μ : Measure A} {S : A → A} (hS : MeasurePreserving S μ μ) {g : A → ℝ≥0∞} (hg : Measurable g) (h : ∀ a, g (S a) = g a) :
    MeasurePreserving S (μ.withDensity g) (μ.withDensity g) := by
  refine ⟨hS.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hS.measurable hs, withDensity_apply _ (hS.measurable hs), withDensity_apply _ hs, ← hS.setLIntegral_comp_preimage hs hg]
  exact lintegral_congr fun a => (h a).symm

/-- The images of independent variables. -/
theorem split_map {μ : Measure A} {X : A → B} {Y : A → C} {ν : Measure B} [SFinite ν] {η : Measure C} [IsProbabilityMeasure η]
    (hX : Measurable X) (hY : Measurable Y) (h : μ.map (fun a => (X a,Y a)) = ν.prod η) {E : Type*} [MeasurableSpace E] {g : B → D} (hg : Measurable g)
    {k : C → E} (hk : Measurable k) : μ.map (fun a => (g (X a),k (Y a))) = (μ.map fun a => g (X a)).prod (η.map k) := by
  have e1 : μ.map X = ν := by
    have := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst (hX.prodMk hY)] at this
    exact this.trans Measure.fst_prod
  have e2 : (μ.map fun a => g (X a)) = ν.map g := by rw [← e1, Measure.map_map hg hX]; rfl
  rw [e2, Measure.map_prod_map _ _ hg hk, ← h, Measure.map_map (hg.prodMap hk) (hX.prodMk hY)]
  rfl
end general

/-- The uniform label moved by t, modulo 1. -/
theorem unif_shift (t : ℝ) : MeasurePreserving (fun u => Int.fract (u+t)) P494.unif P494.unif := by
  have m : Measurable fun u : ℝ => Int.fract (u+t) := measurable_fract.comp (measurable_id.add_const t)
  refine ⟨m, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have h := P494.phase_shift (g := fun x => f (Int.fract x)) (fun x => by rw [Int.fract_fract]) (-t)
  have e : phaseLaw = P494.unif := Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  rw [e] at h
  simp only [sub_neg_eq_add] at h
  rw [lintegral_map hf m, h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [Int.fract_eq_self.2 ⟨hx.1.le,hx.2⟩]

variable {J : Measure CutRecord} {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)}

/-! ### J' given the embedded sphere -/

/-- Else the law of the casts would be 0. -/
theorem seen_markov (h : IsProbabilityMeasure (castLaw J)) : IsMarkovKernel P1853.seenKernel := by
  by_cases hK : ∃ K, FieldCompanionKernelSpec K
  · have h1 : fieldCompanionKernel = hK.choose := by unfold fieldCompanionKernel; rw [dite_eq_left hK]
    have : IsMarkovKernel fieldCompanionKernel := h1 ▸ hK.choose_spec.1
    exact Kernel.IsMarkovKernel.map _ measurable_fst
  · have h1 : fieldCompanionKernel = 0 := by unfold fieldCompanionKernel; rw [dite_eq_right hK]
    have h2 : P1853.seenKernel = 0 := Kernel.ext fun v => by
      rw [P1853.seenKernel, Kernel.map_apply _ measurable_fst, P705.targetKernel_apply, h1]; simp
    have h3 : castLaw J = 0 := by
      unfold castLaw
      rw [h2]
      exact Measure.compProd_zero_right _
    have h4 : castLaw J univ = 1 := h.measure_univ
    rw [h3] at h4
    exact absurd h4 (by simp)

instance rho_sfinite [SFinite J] : SFinite (P1942.rho J) := by unfold P1942.rho; infer_instance
instance pre_sfinite [SFinite J] : SFinite (preLaw J) := by
  have := P1361.mixedLength_prob
  have s2 : SFinite mixedLength := inferInstance
  unfold preLaw
  exact Measure.prod.instSFinite

theorem cast_fst [SFinite J] (h : IsProbabilityMeasure (castLaw J)) : (castLaw J).map Prod.fst = preLaw J := by
  have := seen_markov h
  exact Measure.fst_compProd _ _

theorem fieldOf_measurable : Measurable P1854.fieldOf :=
  K13.fieldPair_measurable.comp (f := fun e : K13.Sphered => ((fun _ => .inl (),(e,fun _ _ => false)) : K13.Input))
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))

/-- `K13.fieldPair` read from the seen sphere. -/
theorem fieldOf_apply {e : K13.Sphered} (h : ST2.DistinctMarks e.1.1.2) {s : Set (K13.Sphered × AuxiliaryField)} (hs : MeasurableSet s) :
    P1854.fieldOf e s = P1853.seenKernel (markedTarget e.1 e.2) (Prod.mk e ⁻¹' s) := by
  have mp : Measurable fun w => K13.paintSample (K13.frame e.1.1) e.1 w :=
    (P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := e.1))
  have mw : Measurable fun w => ((e,(K13.paintSample (K13.frame e.1.1) e.1 w).1) : K13.Sphered × AuxiliaryField) := measurable_const.prodMk mp.fst
  rw [P1853.seenKernel, Kernel.map_apply' _ measurable_fst _ (measurable_prodMk_left hs), P705.targetKernel_eq h, P705.paintedKernel_apply]
  refine (Measure.map_apply (μ := fieldCompanionKernel (K13.framed e.1.1)) mw hs).trans ?_
  exact (Measure.map_apply (μ := fieldCompanionKernel (K13.framed e.1.1)) mp (measurable_fst (measurable_prodMk_left (x := e) hs))).symm

theorem face_distinct [SFinite J] (hc : CastFacts J F) : ∀ᵐ v ∂preLaw J, ST2.DistinctMarks (faceAt v).1.1.2 := by
  have h1 : ∀ᵐ v ∂preLaw J, ST2.DistinctMarks v.1.2 := by
    rw [← cast_fst hc.prob]
    refine (ae_map_iff measurable_fst.aemeasurable ((by fun_prop : Measurable fun v : Pre => v.1.2) P49.isOpen_distinctMarks.measurableSet)).2 ?_
    exact hc.frame.mono fun y hy => hy.2.2.1
  exact h1.mono fun v hv => (ST2.normalizingMap v.1.1.2).symm.injective.comp hv

theorem field_cast [SFinite J] (hc : CastFacts J F) :
    (castLaw J).map (fun y => (faceAt y.1,y.2)) = ((castLaw J).map fun y => faceAt y.1).bind P1854.fieldOf := by
  have := seen_markov hc.prob
  have m1 : Measurable fun y : Cast => (faceAt y.1,y.2) := (faceAt_measurable.comp measurable_fst).prodMk measurable_snd
  have e : (castLaw J).map (fun y => faceAt y.1) = (preLaw J).map faceAt := by
    rw [← cast_fst hc.prob, Measure.map_map faceAt_measurable measurable_fst]; rfl
  rw [e]
  ext s hs
  rw [Measure.map_apply m1 hs, Measure.bind_apply hs fieldOf_measurable.aemeasurable,
    lintegral_map (f := fun e => P1854.fieldOf e s) ((Measure.measurable_coe hs).comp fieldOf_measurable) faceAt_measurable, castLaw, Measure.compProd_apply (m1 hs)]
  exact lintegral_congr_ae ((face_distinct hc).mono fun v hv => (fieldOf_apply hv hs).symm)

/-! ### Length and disks -/

theorem root_prob : IsProbabilityMeasure (S05.K 2 1) := P91.sampled_prob zero_lt_one (P149.critical_boundary_good (s := 1) zero_lt_one)

/-- Label and length do not see the marks. -/
theorem pre_key [SFinite J] : (preLaw J).map (fun v => (v.1.1.1,v.2)) = (P1942.rho J).prod mixedLength := by
  have := P1361.mixedLength_prob
  have m : Measurable fun a : Draw × P1699.Marks => a.1.1 := by fun_prop
  have e := Measure.map_prod_map ((P1942.rho J ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop)) ⊗ₘ
    P782.palmMarks.comap (fun a : Draw => a.1.1.1) (by fun_prop)) mixedLength m measurable_id
  rw [Measure.map_id] at e
  refine e.symm.trans (congrArg (fun μ : Measure (CutRecord × ℝ) => μ.prod mixedLength) ?_)
  refine (Measure.map_map (g := Prod.fst) (f := Prod.fst) measurable_fst measurable_fst).symm.trans ?_
  refine (congrArg (Measure.map Prod.fst) (Measure.fst_compProd _ _)).trans (Measure.fst_compProd _ _)

theorem two_bare : twoDisks.map (fun y b => if b then y.2.1 else y.1.1) = Measure.pi fun _ : Bool => S05.K 2 1 := by
  have := root_prob
  have m2 : Measurable fun (p : S05.D × S05.D) (b : Bool) => if b then p.2 else p.1 :=
    measurable_pi_iff.2 fun b => by cases b <;> simp <;> fun_prop
  have mp : Measurable fun Γ : Bool → S05.D => (Γ false,Γ true) := by fun_prop
  have e1 : unitLaw.map Prod.fst = S05.K 2 1 := Measure.fst_prod
  have e2 := Measure.map_prod_map unitLaw unitLaw measurable_fst measurable_fst
  rw [e1] at e2
  have e3 : (twoDisks.map (Prod.map Prod.fst Prod.fst)).map (fun (p : S05.D × S05.D) (b : Bool) => if b then p.2 else p.1) =
      Measure.pi fun _ : Bool => S05.K 2 1 := by
    rw [← e2, ← P494.pi_bool, Measure.map_map m2 mp]
    refine Eq.trans (congrArg (fun f => Measure.map f _) ?_) Measure.map_id
    funext Γ b; cases b <;> rfl
  rw [← e3, Measure.map_map m2 (measurable_fst.prodMap measurable_fst)]
  rfl

theorem rho_bare [SFinite J] (hp : (P1942.rho J).map diskPair = twoDisks) :
    (P1942.rho J).map (fun x b => (ringDisk x.1 x.2 b).1) = Measure.pi fun _ : Bool => S05.K 2 1 := by
  have m2 : Measurable fun (p : LoopDisk × LoopDisk) (b : Bool) => if b then p.2.1 else p.1.1 :=
    measurable_pi_iff.2 fun b => by cases b <;> simp <;> fun_prop
  rw [← two_bare, ← hp, Measure.map_map m2 diskPair_measurable]
  refine congrArg (fun f => Measure.map f _) ?_
  funext x b; cases b <;> rfl

theorem disks_cast [SFinite J] (hq : IsProbabilityMeasure (castLaw J)) (hp : (P1942.rho J).map diskPair = twoDisks) :
    (castLaw J).map (fun y => (y.1.2,fun b => (ringDisk y.1.1.1.1.1 y.1.1.1.1.2 b).1)) = mixedLength.prod (Measure.pi fun _ => S05.K 2 1) := by
  have := P1361.mixedLength_prob
  have mb : Measurable fun (x : CutRecord × ℝ) (b : Bool) => (ringDisk x.1 x.2 b).1 := measurable_pi_iff.2 fun b => by
    cases b
    exacts [diskPair_measurable.fst.fst,diskPair_measurable.snd.fst]
  have m1 : Measurable fun v : Pre => (v.1.1.1,v.2) := by fun_prop
  have m2 : Measurable fun q : (CutRecord × ℝ) × ℝ => (q.2,fun b => (ringDisk q.1.1 q.1.2 b).1) := measurable_snd.prodMk (mb.comp measurable_fst)
  have e1 : (castLaw J).map (fun y => (y.1.2,fun b => (ringDisk y.1.1.1.1.1 y.1.1.1.1.2 b).1)) =
      (((castLaw J).map Prod.fst).map fun v : Pre => (v.1.1.1,v.2)).map fun q => (q.2,fun b => (ringDisk q.1.1 q.1.2 b).1) := by
    rw [Measure.map_map m1 measurable_fst, Measure.map_map m2 (m1.comp measurable_fst)]; rfl
  rw [e1, cast_fst hq, pre_key, ← Measure.prod_swap, Measure.map_map m2 measurable_swap, ← rho_bare hp]
  have e2 := Measure.map_prod_map mixedLength (P1942.rho J) measurable_id mb
  rw [Measure.map_id] at e2
  exact e2.symm

/-- The disks have boundary length 1. -/
theorem circle_cast [SFinite J] (hq : IsProbabilityMeasure (castLaw J)) (hp : (P1942.rho J).map diskPair = twoDisks) :
    ∀ᵐ y ∂castLaw J, ∀ b, CircleLength (ringDisk y.1.1.1.1.1 y.1.1.1.1.2 b).1.1.2.2 1 := by
  have := root_prob
  have := P1361.mixedLength_prob
  have h := disks_cast hq hp
  have mb : Measurable fun y : Cast => (y.1.2,fun b => (ringDisk y.1.1.1.1.1 y.1.1.1.1.2 b).1) :=
    (by fun_prop : Measurable fun y : Cast => y.1.2).prodMk (measurable_pi_iff.2 fun b => by
      cases b
      exacts [(diskPair_measurable.comp (by fun_prop : Measurable fun y : Cast => y.1.1.1.1)).fst.fst,
        (diskPair_measurable.comp (by fun_prop : Measurable fun y : Cast => y.1.1.1.1)).snd.fst])
  refine ae_all_iff.2 fun b => ?_
  have h1 : ∀ᵐ d ∂S05.K 2 1, CircleLength d.1.2.2 1 := P650.ae_diskOK.mono fun d hd => hd.len
  have h2 : ∀ᵐ p ∂mixedLength.prod (Measure.pi fun _ : Bool => S05.K 2 1), CircleLength (p.2 b).1.2.2 1 :=
    ((measurePreserving_eval (fun _ : Bool => S05.K 2 1) b).quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd).ae h1
  rw [← h] at h2
  exact ae_of_ae_map mb.aemeasurable h2

/-! ### The free fields -/

/-- A record with the given skeleton. -/
def fill (k : Skel) : CutRecord := ((k.1.1,S10.unmarked fun _ => none,k.1.2),k.2.1,k.2.2,fun _ => S10.unmarked fun _ => none)
theorem fill_measurable : Measurable fill := by unfold fill; fun_prop

theorem free_cast [SFinite J] (hF : Measurable F) (hc : CastFacts J F) :
    (castLaw J).map (fun y => ((y.1.2,(fun b => (ringDisk y.1.1.1.1.1 y.1.1.1.1.2 b).1),(here y.1).2.2.1),(F ((y.1.1.1.1.1,y.1.1.2),y.2)).2)) =
      ((castLaw J).map fun y => (y.1.2,(fun b => (ringDisk y.1.1.1.1.1 y.1.1.1.1.2 b).1),(here y.1).2.2.1)).prod (Measure.pi fun _ => levelLaw 0) := by
  have pf : IsProbabilityMeasure fairBit := inferInstance
  have ph : IsProbabilityMeasure halfLaw := by unfold halfLaw; infer_instance
  let g : (((Skel × ℝ) × P1699.Marks) × P1699.Marks × ℝ) → ℝ × (Bool → S05.D) × (Bool → SphereClosureMap) := fun k =>
    (k.2.2,(fun b => (ringDisk (fill k.1.1.1) k.1.1.2 b).1),(P782.moveRecord (fill k.1.1.1,k.2.1)).2.2.1)
  have mk : Measurable fun k : (((Skel × ℝ) × P1699.Marks) × P1699.Marks × ℝ) => (fill k.1.1.1,k.1.1.2) :=
    (fill_measurable.comp (by fun_prop)).prodMk (by fun_prop)
  have mg : Measurable g := (by fun_prop : Measurable fun k : (((Skel × ℝ) × P1699.Marks) × P1699.Marks × ℝ) => k.2.2).prodMk
    ((measurable_pi_iff.2 fun b => by
      cases b
      exacts [(diskPair_measurable.comp mk).fst.fst,(diskPair_measurable.comp mk).snd.fst]).prodMk
      (P782.measurable_moveRecord.comp (mk.fst.prodMk (by fun_prop : Measurable fun k : (((Skel × ℝ) × P1699.Marks) × P1699.Marks × ℝ) => k.2.1))).snd.snd.fst)
  have mX : Measurable fun y : Cast => (((skel y.1.1.1.1.1,y.1.1.1.1.2),y.1.1.1.2),y.1.1.2,y.1.2) :=
    (((skel_measurable.comp (by fun_prop : Measurable fun y : Cast => y.1.1.1.1.1)).prodMk (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)
  have mY : Measurable fun y : Cast => F ((y.1.1.1.1.1,y.1.1.2),y.2) := hF.comp (by fun_prop)
  have h := split_map mX mY hc.law mg measurable_snd
  have e : halfLaw.map Prod.snd = Measure.pi fun _ : Bool => levelLaw 0 := Measure.snd_prod
  rw [e] at h
  exact h

end CriticalFK.P1968
