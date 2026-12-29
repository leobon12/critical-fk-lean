import CriticalFK.P2083Twins
import CriticalFK.P1827Colour
import CriticalFK.P1853Seen

/-! P2083, part 2: **colours read from the added field alone.** `blue L p J`: the side of the wall L of J which contains p is blue. The colours at two points of a loop determine each other
(`blue_comp`), so "J and J' have the same blue side of L" may be tested at any point off L (`blue_turn`). Half a period more changes no loop (`loops_raise`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2083
open S10 I01 P705
open ST3 (LoopCollection Loop)

def blue (L : Loop) (p : ST1.Sphere) (J : AuxiliaryField) : Prop := I01.wallBlue L p (J,walls false J)

theorem blue_iff {J : AuxiliaryField} (hJ : P209.Nice J) {W : S10.Wall} (hW : Occurs (walls false J) W) {s : Side} {p : ST1.Sphere} (h : p ∈ W.side s) :
    blue W.loop p J ↔ Zero4 (W.datum s) := wallBlue_iff (x := (J,walls false J)) (hJ.valid false) hW h

theorem blue_comp {J : AuxiliaryField} (hJ : P209.Nice J) {W : S10.Wall} (hW : Occurs (walls false J) W) {p q : ST1.Sphere} (hp : p ∉ W.loop.trace) (hq : q ∉ W.loop.trace) :
    blue W.loop q J ↔ (blue W.loop p J ↔ q ∈ connectedComponentIn W.loop.traceᶜ p) := by
  obtain ⟨hv,hpar,-⟩ := (hJ.valid false).1 W hW
  have side : ∀ {x : ST1.Sphere}, x ∉ W.loop.trace → ∃ s, x ∈ W.side s := fun {x} hx => by
    rcases (P209.sides hv .left).union.ge hx with h | h
    exacts [⟨_,h⟩,⟨_,h⟩]
  obtain ⟨s,hs⟩ := side hp
  obtain ⟨t,ht⟩ := side hq
  rw [blue_iff hJ hW hs, blue_iff hJ hW ht, side_component hv hs]
  rcases P209.side_cases s t with h | h
  · subst h; simp [ht]
  · subst h
    have h1 : q ∉ W.side s := fun h => (P209.sides hv s).disj.le_bot ⟨h,ht⟩
    have := P1827.zero4_opp hpar s
    simp only [h1, iff_false]; tauto

theorem blue_turn {J J' : AuxiliaryField} (hJ : P209.Nice J) (hJ' : P209.Nice J') {W W' : S10.Wall} (hW : Occurs (walls false J) W) (hW' : Occurs (walls false J') W') (e : W.loop = W'.loop)
    {p q : ST1.Sphere} (hp : p ∉ W.loop.trace) (hq : q ∉ W.loop.trace) (h : blue W.loop p J ↔ blue W.loop p J') : blue W.loop q J ↔ blue W.loop q J' := by
  have h1 := blue_comp hJ hW hp hq
  have h2 := blue_comp hJ' hW' (p := p) (q := q) (e ▸ hp) (e ▸ hq)
  rw [← e] at h2
  tauto

theorem blue_measurable (h6 : S10.P6_1) : MeasurableSet {x : (Loop × ST1.Sphere) × AuxiliaryField | blue x.1.1 x.1.2 x.2} :=
  P589.Colours.wallBlue_measurable (L := fun x : (Loop × ST1.Sphere) × AuxiliaryField => x.1.1) (p := fun x => x.1.2) (w := fun x => (x.2,walls false x.2)) (by fun_prop) (by fun_prop)
    (measurable_snd.prodMk ((walls_measurable h6 false).comp measurable_snd))

/-- Walls which are the same have the same colours. -/
theorem wallBlue_same {S T : WallSystem} {J K : AuxiliaryField} (hS : ValidSystem false S) (hT : ValidSystem false T) (h : SameSystem S T) (L : Loop) (p : ST1.Sphere) :
    I01.wallBlue L p (J,S) ↔ I01.wallBlue L p (K,T) := by
  have key : ∀ {A B : WallSystem} {J K : AuxiliaryField}, ValidSystem false A → SameSystem A B → I01.wallBlue L p (J,A) → I01.wallBlue L p (K,B) := by
    rintro A B J K hA h ⟨n,h1,h2,s,h3,k,h4⟩
    obtain ⟨V,hV⟩ := Option.isSome_iff_exists.1 h1
    have eV : selectedWall A n = V := by simp only [selectedWall]; exact (congrArg (Option.getD · defaultWall) hV)
    change (selectedWall A n).loop = L at h2
    change p ∈ (selectedWall A n).side s at h3
    change (selectedWall A n).datum s = _ at h4
    rw [eV] at h2 h3 h4
    obtain ⟨U,⟨m,hm⟩,hVU⟩ := h.1 V ⟨n,hV⟩
    have eU : selectedWall B m = U := by simp only [selectedWall]; exact (congrArg (Option.getD · defaultWall) hm)
    refine ⟨m,by change (B m).isSome = true; rw [hm]; rfl,?_,s,?_,k,?_⟩
    · change (selectedWall B m).loop = L; rw [eU, ← hVU.1, h2]
    · change p ∈ (selectedWall B m).side s; rw [eU, ← P208.sameWall_side hVU]; exact h3
    · change (selectedWall B m).datum s = _; rw [eU, ← P208.sameWall_datum hVU]; exact h4
  exact ⟨key hS h,key hT (P1915.sameSystem_symm h)⟩

theorem ae_nice (h6 : S10.P6_1) : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J := P209.ae_nice P201.U6_1a_new h6.1 h6.2.1 h6.2.2.2.1

/-- Half a period more. -/
def up (J : AuxiliaryField) : AuxiliaryField := J.raise (2 * heightGap)
theorem up_measurable : Measurable up := Lib.N29_1.measurable_modField_raise commonPeriod_pos _
theorem up_law : auxiliaryLaw.map up = auxiliaryLaw := auxiliary_raise

theorem loops_raise (H : P1761.WallInputs) : ∀ᵐ J ∂auxiliaryLaw, loopsOf (up J) = loopsOf J := by
  have hb := (H.six.1 false).1
  have ib : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hup := P644.Fair.Sym.image P644.Fair.up H.cle hb
  have hF := P644.Fair.up.measurable_F
  rw [← hb.2.1]
  refine P202.ae_map_of measurable_fst ?_
  filter_upwards [P1827.coupled_good H hb, ae_of_ae_map hF.aemeasurable (P1827.coupled_good H hup)] with w a b
  have e1 : loopsOf w.1 = unmarked w.2 := (unmarked_same a.valid (a.nice.valid false) a.same).symm
  have e2 : loopsOf (P644.Fair.up.F w).1 = unmarked (P644.Fair.up.F w).2 := (unmarked_same b.valid (b.nice.valid false) b.same).symm
  rw [P644.Fair.up.unmarked_F, ← P1761.flip_eq] at e2
  exact e2.trans e1.symm

/-- The field painted so that the blue side of L contains 0 exactly if b. -/
def paintField (L : Loop) (b : Bool) (J : AuxiliaryField) : AuxiliaryField := if blue L (pt 0) J ↔ b = true then J else up J

theorem paintField_measurable (h6 : S10.P6_1) : Measurable fun x : (Loop × Bool) × AuxiliaryField => paintField x.1.1 x.1.2 x.2 := by
  have h1 : MeasurableSet {x : (Loop × Bool) × AuxiliaryField | blue x.1.1 (pt 0) x.2} :=
    (blue_measurable h6).preimage (f := fun x : (Loop × Bool) × AuxiliaryField => ((x.1.1,(pt 0 : ST1.Sphere)),x.2)) (by fun_prop)
  have h2 : MeasurableSet {x : (Loop × Bool) × AuxiliaryField | x.1.2 = true} :=
    (by fun_prop : Measurable fun x : (Loop × Bool) × AuxiliaryField => x.1.2) (measurableSet_singleton true)
  exact Measurable.ite (h1.iff h2) measurable_snd (up_measurable.comp measurable_snd)

theorem paintField_cases (L : Loop) (b : Bool) (J : AuxiliaryField) : paintField L b J = J ∨ paintField L b J = up J := by unfold paintField; split_ifs <;> simp

/-- **The companion kernel reads the loops only**, and its walls have the colours of the field. -/
theorem companion_loops (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : ∀ᵐ T ∂P701.sphereLoops, (fieldCompanionKernel T).map Prod.fst = loopKernel T.2 ∧
    ∀ᵐ w ∂fieldCompanionKernel T, ∀ L p, I01.wallBlue L p w ↔ blue L p w.1 := by
  have hf := P513.FieldCompanionExtension_of hC h6.1
  have hm : IsMarkovKernel fieldCompanionKernel := hf.1
  have hb := (h6.1 false).1
  have ib : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hu : Measurable fun w : WallSample => unmarked w.2 := hb.2.2.2.1
  have ml := loopsOf_measurable h6
  have hv := (h6.2.1 false).1.2.2
  rw [← hb.2.1] at hv
  have hs : ∀ᵐ w ∂preliminaryLaw false, (ValidSystem false w.2 ∧ ValidSystem false (walls false w.1)) ∧ SameSystem w.2 (walls false w.1) := by
    filter_upwards [hb.2.2.1, (h6.2.1 false).1.2.1, ae_of_ae_map measurable_fst.aemeasurable hv] with w a b c
    exact ⟨⟨a.1,c⟩,b⟩
  have a2 := P705.companion_ae hf h6.1 hs
  let kS : Kernel (ST2.State × LoopCollection) AuxiliaryField := loopKernel.comap Prod.snd measurable_snd
  have a1 : ∀ᵐ T ∂P701.sphereLoops, (fieldCompanionKernel.map Prod.fst) T = kS T := by
    have i1 : IsMarkovKernel (fieldCompanionKernel.map (Prod.fst : WallSample → AuxiliaryField)) := Kernel.IsMarkovKernel.map _ measurable_fst
    refine Kernel.ae_eq_of_compProd_eq ?_
    have hX : Measurable fun z : ST2.State × WallSample => ((z.1,unmarked z.2.2),z.2) := (measurable_fst.prodMk (hu.comp measurable_snd)).prodMk measurable_snd
    have hfs : Measurable (Prod.map (id : ST2.State × LoopCollection → _) (Prod.fst : WallSample → AuxiliaryField)) := measurable_id.prodMap measurable_fst
    have e1 := Measure.compProd_map (μ := P701.sphereLoops) (κ := fieldCompanionKernel) (f := (Prod.fst : WallSample → AuxiliaryField)) measurable_fst
    rw [e1, show P701.sphereLoops ⊗ₘ fieldCompanionKernel = _ from hf.2, Measure.map_map hfs hX]
    let R : ST2.State × (LoopCollection × AuxiliaryField) → (ST2.State × LoopCollection) × AuxiliaryField := fun z => ((z.1,z.2.1),z.2.2)
    have hR : Measurable R := by fun_prop
    have m0 : Measurable fun w : WallSample => (loopsOf w.1,w.1) := (ml.comp measurable_fst).prodMk measurable_fst
    have m1 : Measurable (Prod.map (id : ST2.State → _) fun w : WallSample => (loopsOf w.1,w.1)) := measurable_id.prodMap m0
    have e2 : sphereFieldLaw.map ((Prod.map (id : ST2.State × LoopCollection → _) (Prod.fst : WallSample → AuxiliaryField)) ∘ fun z : ST2.State × WallSample => ((z.1,unmarked z.2.2),z.2)) =
        sphereFieldLaw.map (R ∘ Prod.map id fun w : WallSample => (loopsOf w.1,w.1)) := by
      refine Measure.map_congr ?_
      have : ∀ᵐ z ∂sphereFieldLaw, (ValidSystem false z.2.2 ∧ ValidSystem false (walls false z.2.1)) ∧ SameSystem z.2.2 (walls false z.2.1) :=
        Measure.quasiMeasurePreserving_snd.ae hs
      exact this.mono fun z hz => Prod.ext (Prod.ext rfl (unmarked_same hz.1.1 hz.1.2 hz.2)) rfl
    have e3 : sphereFieldLaw.map (Prod.map id fun w : WallSample => (loopsOf w.1,w.1)) = (ST2.Pcrit : Measure ST2.State).prod ((ST3.cle4Law : Measure LoopCollection) ⊗ₘ loopKernel) := by
      have := Measure.map_prod_map (ST2.Pcrit : Measure ST2.State) (preliminaryLaw false) measurable_id m0
      rw [Measure.map_id] at this
      rw [sphereFieldLaw, ← this, loop_comp hC h6, ← hb.2.1, Measure.map_map (f := (Prod.fst : WallSample → AuxiliaryField)) (g := fun J => (loopsOf J,J)) (ml.prodMk measurable_id) measurable_fst]
      rfl
    rw [e2, ← Measure.map_map hR m1, e3]
    ext N hN
    have mN := hR hN
    have m2 : Measurable fun T : ST2.State × LoopCollection => kS T (Prod.mk T ⁻¹' N) := Kernel.measurable_kernel_prodMk_left hN
    rw [Measure.map_apply hR hN, Measure.prod_apply mN, Measure.compProd_apply hN, P701.sphereLoops, lintegral_prod _ m2.aemeasurable]
    refine lintegral_congr fun s => ?_
    rw [Measure.compProd_apply (measurable_prodMk_left mN)]
    rfl
  filter_upwards [a1,a2] with T b1 b2
  refine ⟨by rwa [Kernel.map_apply _ measurable_fst, Kernel.comap_apply] at b1,b2.mono fun w hw L p => ?_⟩
  exact wallBlue_same hw.2.1.1 hw.2.1.2 hw.2.2 L p

/-- **The signed field given what the chart shows**, from the loops, the central loop and the colour. -/
theorem seen_paint (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : ∀ᵐ T ∂P701.sphereLoops, ∀ (L : Loop) (b : Bool) (r : ℝ), P1853.seenKernel (T,(L,b),r) = (loopKernel T.2).map (paintField L b) := by
  have hm : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6.1).1
  filter_upwards [companion_loops hC h6] with T ⟨a,c⟩ L b r
  have m1 : Measurable (paintTarget (T,(L,b),r)) := paintTarget_measurable.comp measurable_prodMk_left
  have m2 : Measurable (paintField L b) := (paintField_measurable h6).comp (measurable_prodMk_left (x := (L,b)))
  rw [P1853.seenKernel, Kernel.map_apply _ measurable_fst, targetKernel_apply, ← a, Measure.map_map measurable_fst m1, Measure.map_map m2 measurable_fst]
  refine Measure.map_congr (c.mono fun w hw => ?_)
  change (paintTarget (T,(L,b),r) w).1 = paintField L b w.1
  unfold paintTarget paintField
  rw [← hw L (pt 0)]
  split_ifs <;> rfl

end CriticalFK.P2083
#print axioms CriticalFK.P2083.seen_paint
#print axioms CriticalFK.P2083.loops_raise
