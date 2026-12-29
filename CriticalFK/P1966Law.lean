import CriticalFK.P1966Move

/-! P1966: **the law of J' in the frame of the marks, given the skeleton of the record and the marks**: it is Q(moved loop, moved flag) (`split_law`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1966
open ST3 S08 S48 P495 P1699 P1816 P1942
open S10 (AuxiliaryField)

/-- A joint law drawn by a kernel which reads g only, seen through g. -/
theorem compProd_push {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {μ : Measure A} [SFinite μ] {κ : Kernel B C} [IsSFiniteKernel κ]
    {g : A → B} (hg : Measurable g) : (μ ⊗ₘ κ.comap g hg).map (fun y => (g y.1,y.2)) = μ.map g ⊗ₘ κ := by
  have m : Measurable fun y : A × C => (g y.1,y.2) := (hg.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf m, Measure.lintegral_compProd (f := fun y : A × C => f (g y.1,y.2)) (hf.comp m), Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right' (κ := κ)) hg]
  rfl

/-- The loops of the sphere, given counted loop and flag. -/
def freshLoops (Q : Kernel (Loop × Bool) AuxiliaryField) : Kernel Side LoopCollection := Q.map loopsOf

/-- The record without its charts and disks, in the frame of m. -/
def turn (z : ((State × Side) × P1699.Marks) × LoopCollection) : DecoratedPalmPoint := P623.movedPalm (z.1.1.1,z.2,z.1.1.2) z.1.2
theorem turn_measurable : Measurable turn :=
  P782.measurable_movedPalm.comp (f := fun z : ((State × Side) × P1699.Marks) × LoopCollection => (((z.1.1.1,z.2,z.1.1.2) : DecoratedPalmPoint),z.1.2)) (by fun_prop)

/-- J' in the frame of m, drawn from fresh loops. -/
def mixK (Q : Kernel (Loop × Bool) AuxiliaryField) : Kernel ((State × Side) × P1699.Marks) AuxiliaryField :=
  (((freshLoops Q).comap (fun c => c.1.2) (by fun_prop)) ⊗ₖ (seenAt.comap turn turn_measurable)).snd
/-- J' by the kernel Q in the frame of m. -/
def movedK (Q : Kernel (Loop × Bool) AuxiliaryField) : Kernel ((State × Side) × P1699.Marks) AuxiliaryField :=
  Q.comap (fun c => moveSide c.2 c.1.2) (moveSide_measurable.comp (by fun_prop : Measurable fun c : (State × Side) × P1699.Marks => (c.2,c.1.2)))

variable {Q : Kernel (Loop × Bool) AuxiliaryField}

theorem mixK_lintegral [IsMarkovKernel P1853.seenKernel] [IsMarkovKernel (freshLoops Q)] (c : (State × Side) × P1699.Marks) {h : AuxiliaryField → ℝ≥0∞} (mh : Measurable h) :
    ∫⁻ j, h j ∂mixK Q c = ∫⁻ Γ, ∫⁻ j, h j ∂seenAt (turn (c,Γ)) ∂freshLoops Q c.1.2 := by
  rw [mixK, Kernel.snd_apply, lintegral_map mh measurable_snd, Kernel.lintegral_compProd _ _ _ (f := fun a : LoopCollection × AuxiliaryField => h a.2) (mh.comp measurable_snd)]
  rfl

/-- **Fresh loops, then J' in the new frame**, over any space A which knows state, counted loop and flag. -/
theorem fresh_int [IsMarkovKernel P1853.seenKernel] [IsMarkovKernel (freshLoops Q)] {A : Type} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
    {p : A → State × Side} (mp : Measurable p) {H : (A × P1699.Marks) × AuxiliaryField → ℝ≥0∞} (mH : Measurable H) :
    ∫⁻ z, ∫⁻ m, ∫⁻ j, H ((z.1,m),j) ∂seenAt (turn ((p z.1,m),z.2)) ∂P783.marksK (p z.1).1
        ∂(μ ⊗ₘ (freshLoops Q).comap (fun a => (p a).2) mp.snd) =
      ∫⁻ a, ∫⁻ m, ∫⁻ j, H ((a,m),j) ∂mixK Q (p a,m) ∂P783.marksK (p a).1 ∂μ := by
  have m0 : Measurable fun w : (A × LoopCollection) × P1699.Marks => ∫⁻ j, H ((w.1.1,w.2),j) ∂seenAt (turn ((p w.1.1,w.2),w.1.2)) :=
    Measurable.lintegral_kernel_prod_right' (κ := seenAt.comap (fun w : (A × LoopCollection) × P1699.Marks => turn ((p w.1.1,w.2),w.1.2))
      (turn_measurable.comp (((mp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)))
      (f := fun q : ((A × LoopCollection) × P1699.Marks) × AuxiliaryField => H ((q.1.1.1,q.1.2),q.2)) (mH.comp (by fun_prop))
  have m1 : Measurable fun z : A × LoopCollection => ∫⁻ m, ∫⁻ j, H ((z.1,m),j) ∂seenAt (turn ((p z.1,m),z.2)) ∂P783.marksK (p z.1).1 :=
    m0.lintegral_kernel_prod_right' (κ := P783.marksK.comap (fun z : A × LoopCollection => (p z.1).1) (mp.comp measurable_fst).fst)
  rw [Measure.lintegral_compProd m1]
  refine lintegral_congr fun a => ?_
  rw [Kernel.comap_apply]
  refine (lintegral_lintegral_swap (μ := freshLoops Q (p a).2) (ν := P783.marksK (p a).1) (f := fun (Γ : LoopCollection) (m : P1699.Marks) => ∫⁻ j, H ((a,m),j) ∂seenAt (turn ((p a,m),Γ)))
    (m0.comp (by fun_prop : Measurable fun q : LoopCollection × P1699.Marks => ((a,q.1),q.2))).aemeasurable).trans ?_
  exact lintegral_congr fun m => (mixK_lintegral (p a,m) (h := fun j => H ((a,m),j)) (mH.comp measurable_prodMk_left)).symm

/-- The loops of the critical sphere are fresh loops. -/
theorem palm_fresh [IsMarkovKernel P1853.seenKernel] (mL : Measurable loopsOf) (hQ : IsHalves Q) : criticalDecoratedPalm.map (fun d => (core d,d.2.1)) =
    ((ST2.Pcrit : Measure State).prod sideLaw) ⊗ₘ (freshLoops Q).comap (fun c => c.2) measurable_snd := by
  have := hQ.markov
  have sP : SFinite criticalDecoratedPalm := by rw [palm_eq]; infer_instance
  have e1 : signedPalm.map Prod.fst = criticalDecoratedPalm := Measure.fst_compProd _ _
  have mc : Measurable fun d : DecoratedPalmPoint => (core d,d.2.1) := core_measurable.prodMk (by fun_prop)
  have mg : Measurable fun q : (State × Side) × AuxiliaryField => (q.1,loopsOf q.2) := measurable_fst.prodMk (mL.comp measurable_snd)
  have mk : Measurable fun y : DecoratedPalmPoint × AuxiliaryField => (core y.1,y.2) := (core_measurable.comp measurable_fst).prodMk measurable_snd
  have e2 : signedPalm.map (fun y => (core y.1,y.2)) = ((ST2.Pcrit : Measure State).prod sideLaw) ⊗ₘ Q.comap Prod.snd measurable_snd := by
    rw [← palm_core]; exact hQ.given
  have e3 : criticalDecoratedPalm.map (fun d => (core d,d.2.1)) = (signedPalm.map (fun y => (core y.1,y.2))).map fun q => (q.1,loopsOf q.2) := by
    conv_lhs => rw [← e1, Measure.map_map mc measurable_fst]
    rw [Measure.map_map mg mk]
    exact Measure.map_congr (hQ.loops.mono fun y hy => Prod.ext rfl hy)
  rw [e3, e2]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have : IsMarkovKernel (freshLoops Q) := Kernel.IsMarkovKernel.map _ mL
  rw [lintegral_map hf mg, Measure.lintegral_compProd (f := fun q : (State × Side) × AuxiliaryField => f (q.1,loopsOf q.2)) (hf.comp mg), Measure.lintegral_compProd hf]
  refine lintegral_congr fun c => ?_
  rw [Kernel.comap_apply, Kernel.comap_apply, freshLoops, Kernel.map_apply _ mL]
  exact (lintegral_map (f := fun Γ => f (c,Γ)) (hf.comp measurable_prodMk_left) mL).symm

/-- State, counted loop, flag and marks. -/
def baseLaw : Measure ((State × Side) × P1699.Marks) := ((ST2.Pcrit : Measure State).prod sideLaw) ⊗ₘ P783.marksK.comap Prod.fst measurable_fst

/-- **The two kernels agree.** -/
theorem kernels_eq [IsMarkovKernel P1853.seenKernel] (hC : S02.CLE4SphereLaw) (mL : Measurable loopsOf) (hs : SigmaFinite sideLaw) (hQ : IsHalves Q)
    (hp : ∀ᵐ d ∂criticalDecoratedPalm, PalmGood d) : ∀ᵐ c ∂baseLaw, mixK Q c = movedK Q c := by
  have := hQ.markov
  have := field_standard
  have i1 : IsMarkovKernel (freshLoops Q) := Kernel.IsMarkovKernel.map _ mL
  have i2 : IsMarkovKernel (mixK Q) := by unfold mixK; infer_instance
  have i3 : IsMarkovKernel (movedK Q) := by unfold movedK; infer_instance
  have hσ : SigmaFinite baseLaw := SigmaFinite.of_map _ measurable_fst.aemeasurable (by change SigmaFinite baseLaw.fst; rw [baseLaw, Measure.fst_compProd]; infer_instance)
  refine ae_markov (Measure.ext_of_lintegral _ fun H mH => ?_)
  have l1 : ∀ κ : Kernel ((State × Side) × P1699.Marks) AuxiliaryField, IsMarkovKernel κ → ∫⁻ y, H y ∂baseLaw ⊗ₘ κ =
      ∫⁻ c, ∫⁻ m, ∫⁻ j, H ((c,m),j) ∂κ (c,m) ∂P783.marksK c.1 ∂(ST2.Pcrit : Measure State).prod sideLaw := fun κ _ => by
    rw [Measure.lintegral_compProd mH, baseLaw, Measure.lintegral_compProd (mH.lintegral_kernel_prod_right' (κ := κ))]
    rfl
  rw [l1 _ i2, l1 _ i3, ← fresh_int (μ := (ST2.Pcrit : Measure State).prod sideLaw) (p := fun c => c) measurable_id mH]
  have e := palm_fresh mL hQ
  have m0 : Measurable fun w : DecoratedPalmPoint × P1699.Marks => ∫⁻ j, H ((core w.1,w.2),j) ∂seenAt (P623.movedPalm w.1 w.2) :=
    Measurable.lintegral_kernel_prod_right' (κ := seenAt.comap (fun w : DecoratedPalmPoint × P1699.Marks => P623.movedPalm w.1 w.2) P782.measurable_movedPalm)
      (f := fun q : (DecoratedPalmPoint × P1699.Marks) × AuxiliaryField => H ((core q.1.1,q.1.2),q.2))
      (mH.comp (((core_measurable.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd))
  have m1 : Measurable fun d : DecoratedPalmPoint => ∫⁻ m, ∫⁻ j, H ((core d,m),j) ∂seenAt (P623.movedPalm d m) ∂P783.marksK d.1 :=
    m0.lintegral_kernel_prod_right' (κ := P783.marksK.comap (Prod.fst : DecoratedPalmPoint → State) measurable_fst)
  have mt : Measurable fun w : ((State × Side) × LoopCollection) × P1699.Marks => ∫⁻ j, H ((w.1.1,w.2),j) ∂seenAt (turn ((w.1.1,w.2),w.1.2)) :=
    Measurable.lintegral_kernel_prod_right' (κ := seenAt.comap (fun w : ((State × Side) × LoopCollection) × P1699.Marks => turn ((w.1.1,w.2),w.1.2))
      (turn_measurable.comp (by fun_prop)))
      (f := fun q : (((State × Side) × LoopCollection) × P1699.Marks) × AuxiliaryField => H ((q.1.1.1,q.1.2),q.2)) (mH.comp (by fun_prop))
  have mz : Measurable fun z : (State × Side) × LoopCollection => ∫⁻ m, ∫⁻ j, H ((z.1,m),j) ∂seenAt (turn ((z.1,m),z.2)) ∂P783.marksK z.1.1 :=
    mt.lintegral_kernel_prod_right' (κ := P783.marksK.comap (fun z : (State × Side) × LoopCollection => z.1.1) (by fun_prop))
  have mr : Measurable fun w : (State × Side) × P1699.Marks => ∫⁻ j, H (w,j) ∂movedK Q w := mH.lintegral_kernel_prod_right' (κ := movedK Q)
  have ms : Measurable fun c : State × Side => ∫⁻ m, ∫⁻ j, H ((c,m),j) ∂movedK Q (c,m) ∂P783.marksK c.1 :=
    mr.lintegral_kernel_prod_right' (κ := P783.marksK.comap (Prod.fst : State × Side → State) measurable_fst)
  refine (congrArg (fun μ => ∫⁻ z, ∫⁻ m, ∫⁻ j, H ((z.1,m),j) ∂seenAt (turn ((z.1,m),z.2)) ∂P783.marksK z.1.1 ∂μ) e).symm.trans ?_
  rw [lintegral_map mz (core_measurable.prodMk (by fun_prop))]
  change ∫⁻ d, ∫⁻ m, ∫⁻ j, H ((core d,m),j) ∂seenAt (P623.movedPalm d m) ∂P783.marksK d.1 ∂criticalDecoratedPalm = _
  rw [palm_eq, lintegral_prod _ m1.aemeasurable, lintegral_prod _ ms.aemeasurable]
  refine lintegral_congr_ae ((moved_draw hC hs hQ hp).mono fun s hm => ?_)
  dsimp only
  have ks : Measurable fun l : Side => ∫⁻ m, ∫⁻ j, H (((s,l),m),j) ∂movedK Q ((s,l),m) ∂P783.marksK s := ms.comp measurable_prodMk_left
  rw [sideLaw, lintegral_map ks measurable_snd,
    lintegral_lintegral_swap (f := fun (x : LoopCollection × Side) (m : P1699.Marks) => ∫⁻ j, H ((core (s,x),m),j) ∂seenAt (P623.movedPalm (s,x) m))
      (m0.comp (by fun_prop : Measurable fun q : (LoopCollection × Side) × P1699.Marks => (((s,q.1) : DecoratedPalmPoint),q.2))).aemeasurable,
    lintegral_lintegral_swap (f := fun (x : LoopCollection × Side) (m : P1699.Marks) => ∫⁻ j, H (((s,x.2),m),j) ∂movedK Q ((s,x.2),m))
      (mr.comp (by fun_prop : Measurable fun q : (LoopCollection × Side) × P1699.Marks => ((s,q.1.2),q.2))).aemeasurable]
  refine lintegral_congr_ae (hm.mono fun m h => ?_)
  exact h (fun q => H (((s,q.1),m),q.2)) (mH.comp (by fun_prop))

/-! ### The records -/

/-- Skeleton and marks of a record. -/
def skelMarks (J : Measure CutRecord) : Measure (Skel × P1699.Marks) := (J ⊗ₘ freeMarks).map fun x => (skel x.1,x.2)

theorem skelMarks_eq {J : Measure CutRecord} [SFinite J] : skelMarks J = J.map skel ⊗ₘ P783.marksK.comap (fun k : Skel => k.1.1) (by fun_prop) :=
  compProd_push (κ := P783.marksK.comap (fun k : Skel => k.1.1) (by fun_prop)) skel_measurable

theorem sideOf_measurable : Measurable fun w : Skel × P1699.Marks => moveSide w.2 w.1.1.2 :=
  moveSide_measurable.comp (by fun_prop : Measurable fun w : Skel × P1699.Marks => (w.2,w.1.1.2))

/-- **Given skeleton and marks, J' is drawn by Q from the moved loop and flag.** -/
theorem split_law [IsMarkovKernel P1853.seenKernel] (hC : S02.CLE4SphereLaw) (mL : Measurable loopsOf) (hs : SigmaFinite sideLaw) (hQ : IsHalves Q)
    (hp : ∀ᵐ d ∂criticalDecoratedPalm, PalmGood d) {J : Measure CutRecord} (hJ : IsRec J) (hl : Loose Q J) :
    (drawn J).map (fun y => ((skel y.1.1,y.1.2),y.2)) = skelMarks J ⊗ₘ Q.comap (fun w => moveSide w.2 w.1.1.2) sideOf_measurable := by
  have := hQ.markov
  have := hJ.sigma
  have i1 : IsMarkovKernel (freshLoops Q) := Kernel.IsMarkovKernel.map _ mL
  have mw : Measurable fun x : CutRecord × P1699.Marks => (skel x.1,x.2) := (skel_measurable.comp measurable_fst).prodMk measurable_snd
  have : SFinite (skelMarks J) := by unfold skelMarks; infer_instance
  -- the two kernels agree for almost every skeleton with marks
  have hk : ∀ᵐ w ∂skelMarks J, mixK Q (w.1.1,w.2) = movedK Q (w.1.1,w.2) := by
    have m1 : Measurable fun w : Skel × P1699.Marks => (w.1.1,w.2) := by fun_prop
    refine ae_of_ae_map (p := fun c => mixK Q c = movedK Q c) m1.aemeasurable ?_
    have e : (skelMarks J).map (fun w => (w.1.1,w.2)) = baseLaw := by
      rw [skelMarks_eq]
      refine (compProd_push (κ := P783.marksK.comap (Prod.fst : State × Side → State) measurable_fst) (g := fun k : Skel => k.1) measurable_fst).trans ?_
      have e1 : (J.map skel).map (fun k : Skel => k.1) = (ST2.Pcrit : Measure State).prod sideLaw := by
        rw [Measure.map_map measurable_fst skel_measurable, ← palm_core, ← hJ.palm, Measure.map_map core_measurable measurable_fst]
        rfl
      rw [e1]; rfl
    rw [e]
    exact kernels_eq hC mL hs hQ hp
  have hl' : J.map (fun r => (skel r,r.1.2.1)) = J.map skel ⊗ₘ (freshLoops Q).comap (fun k : Skel => k.1.2) (by fun_prop) := by
    have mg : Measurable fun y : Skel × AuxiliaryField => (y.1,loopsOf y.2) := measurable_fst.prodMk (mL.comp measurable_snd)
    refine (show _ = _ from hl).trans (Measure.ext_of_lintegral _ fun f hf => ?_)
    rw [lintegral_map hf mg, Measure.lintegral_compProd (f := fun y : Skel × AuxiliaryField => f (y.1,loopsOf y.2)) (hf.comp mg), Measure.lintegral_compProd hf]
    refine lintegral_congr fun c => ?_
    rw [Kernel.comap_apply, Kernel.comap_apply, freshLoops, Kernel.map_apply _ mL]
    exact (lintegral_map (f := fun Γ => f (c,Γ)) (hf.comp measurable_prodMk_left) mL).symm
  refine Measure.ext_of_lintegral _ fun H mH => ?_
  have md : Measurable fun y : (CutRecord × P1699.Marks) × AuxiliaryField => ((skel y.1.1,y.1.2),y.2) := (mw.comp measurable_fst).prodMk measurable_snd
  have mt : Measurable fun w : (Skel × LoopCollection) × P1699.Marks => ∫⁻ j, H ((w.1.1,w.2),j) ∂seenAt (turn ((w.1.1.1,w.2),w.1.2)) :=
    Measurable.lintegral_kernel_prod_right' (κ := seenAt.comap (fun w : (Skel × LoopCollection) × P1699.Marks => turn ((w.1.1.1,w.2),w.1.2))
      (turn_measurable.comp (by fun_prop)))
      (f := fun q : ((Skel × LoopCollection) × P1699.Marks) × AuxiliaryField => H ((q.1.1.1,q.1.2),q.2)) (mH.comp (by fun_prop))
  have mz : Measurable fun z : Skel × LoopCollection => ∫⁻ m, ∫⁻ j, H ((z.1,m),j) ∂seenAt (turn ((z.1.1,m),z.2)) ∂P783.marksK z.1.1.1 :=
    mt.lintegral_kernel_prod_right' (κ := P783.marksK.comap (fun z : Skel × LoopCollection => z.1.1.1) (by fun_prop))
  have mx : Measurable fun x : CutRecord × P1699.Marks => ∫⁻ j, H ((skel x.1,x.2),j) ∂seenAt (P782.moveRecord x).1 :=
    Measurable.lintegral_kernel_prod_right' (κ := seenAt.comap (fun x : CutRecord × P1699.Marks => (P782.moveRecord x).1) P782.measurable_moveRecord.fst)
      (f := fun q : (CutRecord × P1699.Marks) × AuxiliaryField => H ((skel q.1.1,q.1.2),q.2)) (mH.comp md)
  have i2 : IsMarkovKernel (mixK Q) := by unfold mixK; infer_instance
  have mm : Measurable fun w : Skel × P1699.Marks => ∫⁻ j, H (w,j) ∂mixK Q (w.1.1,w.2) :=
    Measurable.lintegral_kernel_prod_right' (κ := (mixK Q).comap (fun w : Skel × P1699.Marks => (w.1.1,w.2)) (by fun_prop)) mH
  calc ∫⁻ y, H y ∂(drawn J).map (fun y => ((skel y.1.1,y.1.2),y.2))
      = ∫⁻ x, ∫⁻ j, H ((skel x.1,x.2),j) ∂seenAt (P782.moveRecord x).1 ∂(J ⊗ₘ freeMarks) := by
        rw [lintegral_map mH md, drawn, Measure.lintegral_compProd (f := fun y : (CutRecord × P1699.Marks) × AuxiliaryField => H ((skel y.1.1,y.1.2),y.2)) (mH.comp md)]
        rfl
    _ = ∫⁻ z, ∫⁻ m, ∫⁻ j, H ((z.1,m),j) ∂seenAt (turn ((z.1.1,m),z.2)) ∂P783.marksK z.1.1.1 ∂J.map (fun r => (skel r,r.1.2.1)) := by
        rw [Measure.lintegral_compProd mx, lintegral_map mz (skel_measurable.prodMk (by fun_prop))]
        rfl
    _ = ∫⁻ k, ∫⁻ m, ∫⁻ j, H ((k,m),j) ∂mixK Q (k.1,m) ∂P783.marksK k.1.1 ∂J.map skel := by
        rw [hl']; exact fresh_int (μ := J.map skel) (p := fun k : Skel => k.1) measurable_fst mH
    _ = ∫⁻ w, ∫⁻ j, H (w,j) ∂mixK Q (w.1.1,w.2) ∂skelMarks J := by
        rw [skelMarks_eq, Measure.lintegral_compProd mm]; rfl
    _ = ∫⁻ w, ∫⁻ j, H (w,j) ∂movedK Q (w.1.1,w.2) ∂skelMarks J := lintegral_congr_ae (hk.mono fun w hw => by dsimp only; rw [hw])
    _ = _ := by rw [Measure.lintegral_compProd mH]; rfl

end CriticalFK.P1966
