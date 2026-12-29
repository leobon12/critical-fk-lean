import CriticalFK.P1586Glue
import CriticalFK.P1586Content
import CriticalFK.P1432Kernel
import CriticalFK.P545Defs

/-! P1768: **the user of `LocalTouch` does without the touching point.** `P1586` draws the content of a disk in two steps: what lies inside
(`InteriorContents`), then the point where the route of the parent touched the rim (`LocalTouch`). The second step is not in the paper; p. 144
turns the slots of the disk to its source, so that the touching point does not matter. Here: inputs over two copies of the fields which agree
on U can be coupled so that they show the same TURNED content (`turned_gap1`), and `P545.SharedWall` follows if the profile kernel does not
see the touching point (`TurnFree`). `LocalTouch` is not used. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1768
open I01 P701 P1432 P1586

/-! ### The colour of a disk -/

/-- The caller a is there and positive. -/
def posAt (v : SurfaceInput) (a : S12.Address) : Bool := ((P598.nodeAt v a).map fun p => p.2.1).getD false

/-- The colour changes at every positive caller on the way from s to s ++ l. -/
def walkBlue (v : SurfaceInput) : S12.Address → Bool → S12.Address → Bool
  | _, b, [] => b
  | s, b, i :: l => walkBlue v (s ++ [i]) (b != posAt v (s ++ [i])) l

/-- The colour of the disk of the caller a: [] is blue, [0] is red, every positive caller has the other colour than its parent. -/
def colourAt (v : SurfaceInput) : S12.Address → Bool
  | [] => true
  | 0 :: l => walkBlue v [0] false l
  | (i+1) :: l => walkBlue v [] true ((i+1) :: l)

theorem posAt_measurable (a : S12.Address) : Measurable fun v : SurfaceInput => posAt v a := by
  have h : (fun v : SurfaceInput => posAt v a) = (Sum.elim (fun _ : Unit => false) fun p : S12.PrimaryNode => p.2.1) ∘
      fun v : SurfaceInput => v.1 a := by
    funext v
    simp only [posAt, P598.nodeAt, Function.comp]
    cases v.1 a <;> rfl
  rw [h]
  exact (Measurable.sumElim measurable_const measurable_snd.fst).comp ((measurable_pi_apply a).comp measurable_fst)

theorem walk_measurable : ∀ (l s : S12.Address) (b : SurfaceInput → Bool), Measurable b →
    Measurable fun v : SurfaceInput => walkBlue v s (b v) l
  | [], _, _, h => h
  | i :: l, s, b, h => walk_measurable l (s ++ [i]) (fun v => b v != posAt v (s ++ [i]))
      ((measurable_of_countable fun p : Bool × Bool => p.1 != p.2).comp (h.prodMk (posAt_measurable _)))

theorem colourAt_measurable (a : S12.Address) : Measurable fun v : SurfaceInput => colourAt v a := by
  match a with
  | [] => exact measurable_const
  | 0 :: l => exact walk_measurable _ _ _ measurable_const
  | (i+1) :: l => exact walk_measurable _ _ _ measurable_const

/-- The colour of a positive disk around K in U is a Borel function of the fields in U and of the place of the disk. -/
def ColourOf (μ : Measure FieldInput) : Prop :=
  ∀ (K : Set ℂ) (U : Window), IsCompact K → ∃ col : S15.LocalPair U × (ℕ → Bool) → Bool, Measurable col ∧
    ∀ a : S12.Address, ∀ᵐ s ∂μ, DiskAround K U s.1 a →
      colourAt s.1 a = col (S16.localFields U (inputFields .marks s),coreCode s.1 a)

/-- The place of the disk itself stands in its turned content. -/
theorem place_of_turned {v w : SurfaceInput} {a b : S12.Address} (ha : a ≠ []) (hb : b ≠ [])
    (h : turned (content v a) = turned (content w b)) : coreCode v a = coreCode w b := by
  have h1 := congrFun (congrArg Prod.snd h) []
  have e {c : S12.Address} (hc : c ≠ []) : P598.below' c [] = c := by simp [P598.below',hc]
  change coreCode v (P598.below' a []) = coreCode w (P598.below' b []) at h1
  rwa [e ha, e hb] at h1

/-- The two inputs show an isolated disk around K in U with the same turned content. -/
def TurnShared (K : Set ℂ) (U : Window) (v w : SurfaceInput) : Prop :=
  ∃ a b, DiskAround K U v a ∧ DiskAround K U w b ∧ turned (content v a) = turned (content w b)

/-- The same, and the disk has the same colour in both inputs. -/
def TurnSame (K : Set ℂ) (U : Window) (v w : SurfaceInput) : Prop :=
  ∃ a b, DiskAround K U v a ∧ DiskAround K U w b ∧ turned (content v a) = turned (content w b) ∧ colourAt v a = colourAt w b

/-- **The profiles in a disk do not see where the route of the parent touched its rim** (p. 144: reroot the slots at the source).
At finite size: given all of the map outside a disk and the point where the exploration entered, the source is a fair point of the
rim, and the disk as seen from its source is independent of it. -/
def TurnFree : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) [IsFiniteMeasure x.primary.law] (T : CostUnits),
    IsSurface .free x → T.Positive → HasSurfaceLimits x T → ∀ (K : Set ℂ) (U : Window), IsCompact K →
      ∃ S : Set SurfaceInput, (∀ᵐ v ∂x.primary.law.map (surfaceInput x), v ∈ S) ∧
        ∀ v ∈ S, ∀ w ∈ S, TurnSame K U v w → P599.profileKernel x .marks T K v = P599.profileKernel x .marks T K w

/-- `P1432.Gap1` with the turned content, from `InteriorContents` alone. -/
theorem turned_gap1 (hF : FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {K : Set ℂ} {U : Window} (hK : IsCompact K) (κ : Kernel (S15.LocalPair U) Content) [IsFiniteKernel κ]
    (hne : ∀ᵐ F ∂fieldsLaw x, HasWall K U F → κ (S16.localFields U F) ≠ 0)
    (hac : fieldsLaw x ⊗ₘ κ.comap (S16.localFields U) (P589.localFields_measurable U) ≪
      (contentLaw x K U).map fun r => (r.1,turned r.2))
    (P : Measure (Fields × Fields)) [IsProbabilityMeasure P] (p1 : P.map Prod.fst ≪ fieldsLaw x) (p2 : P.map Prod.snd ≪ fieldsLaw x)
    (hp : ∀ᵐ p ∂P, S16.localFields U p.1 = S16.localFields U p.2 ∧ ∃ wall side, S16.WholeWallAround p.1 K U wall side) :
    ∃ Q : Measure (FieldInput × FieldInput),
      Q.map (fun q => (inputFields .marks q.1,inputFields .marks q.2)) = P ∧
      Q.map Prod.fst ≪ fieldInputLaw .marks x ∧ Q.map Prod.snd ≪ fieldInputLaw .marks x ∧
      ∀ᵐ q ∂Q, TurnShared K U q.1.1 q.2.1 := by
  obtain ⟨i0,-,ha,-⟩ := hF .free Ω x hx .marks (by decide)
  have : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff ha).2 i0
  have := fieldsStandard
  have mI : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  have : IsProbabilityMeasure (fieldsLaw x) := (Measure.isProbabilityMeasure_map_iff mI.aemeasurable).2 inferInstance
  have : Nonempty FieldInput := (nonempty_of_isProbabilityMeasure (fieldInputLaw .marks x))
  have mL := P589.localFields_measurable U
  obtain ⟨k,hk,hkκ⟩ := exists_normal κ
  let G : S12.Address → Set FieldInput := fun a => {v | DiskAround K U v.1 a}
  let r : S12.Address → FieldInput → Fields × Content := fun a v => (inputFields .marks v,turned (content v.1 a))
  have mG : ∀ a, MeasurableSet (G a) := fun a => measurable_fst (disk_measurable hK U a)
  have mc : ∀ a, Measurable fun v : FieldInput => turned (content v.1 a) := fun a =>
    turned_measurable.comp ((content_measurable a).comp measurable_fst)
  have mr : ∀ a, Measurable (r a) := fun a => mI.prodMk (mc a)
  have mT : Measurable fun r : Fields × Content => (r.1,turned r.2) := measurable_fst.prodMk (turned_measurable.comp measurable_snd)
  have hsum : (contentLaw x K U).map (fun r => (r.1,turned r.2)) =
      Measure.sum fun a => ((fieldInputLaw .marks x).restrict (G a)).map (r a) := by
    unfold contentLaw
    rw [Measure.map_sum mT.aemeasurable]
    congr 1
    funext a
    exact Measure.map_map mT (mI.prodMk ((content_measurable a).comp measurable_fst))
  rw [hsum] at hac
  obtain ⟨q,hq,hreach⟩ := exists_reach (fieldInputLaw .marks x) G mG r mr
  let ν : Measure ((Fields × Fields) × Content) := P ⊗ₘ k.comap (fun p => S16.localFields U p.1) (mL.comp measurable_fst)
  have wall : ∀ᵐ p ∂P, κ (S16.localFields U p.1) ≠ 0 := by
    filter_upwards [hp, ae_of_ae_map measurable_fst.aemeasurable (p1.ae_le hne)] with p h1 h2 using h2 h1.2
  have side {f : Fields × Fields → Fields} (hf : Measurable f) (hP' : P.map f ≪ fieldsLaw x)
      (hl : ∀ᵐ p ∂P, S16.localFields U (f p) = S16.localFields U p.1) :
      ν.map (fun t => (f t.1,t.2)) ≪ Measure.sum fun a => ((fieldInputLaw .marks x).restrict (G a)).map (r a) := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have h1 := hac h0
    have mA : MeasurableSet ((fun t : (Fields × Fields) × Content => (f t.1,t.2)) ⁻¹' A) := (by fun_prop :
      Measurable fun t : (Fields × Fields) × Content => (f t.1,t.2)) hA
    rw [Measure.map_apply (by fun_prop) hA, compProd_null_iff mA]
    rw [compProd_null_iff hA] at h1
    filter_upwards [ae_of_ae_map hf.aemeasurable (hP'.ae_le h1), hl, wall] with p h2 h3 h4
    refine hkκ _ h4 ?_
    rw [← h3]
    exact h2
  let g1 : (Fields × Fields) × Content → Fields × Content := fun t => (t.1.1,t.2)
  let g2 : (Fields × Fields) × Content → Fields × Content := fun t => (t.1.2,t.2)
  have m1 : Measurable g1 := by fun_prop
  have m2 : Measurable g2 := by fun_prop
  obtain ⟨a1,b1⟩ := hreach (ν.map g1) inferInstance (side measurable_fst p1 (ae_of_all _ fun _ => rfl))
  obtain ⟨a2,b2⟩ := hreach (ν.map g2) inferInstance (side measurable_snd p2 (hp.mono fun p h => h.1.symm))
  let η : Kernel ((Fields × Fields) × Content) (FieldInput × FieldInput) := q.comap g1 m1 ×ₖ q.comap g2 m2
  let ρ := ν ⊗ₘ η
  have e1 : ρ.map (fun t => (g1 t.1,t.2.1)) = ν.map g1 ⊗ₘ q :=
    one_draw ν m1 q η measurable_fst (by rw [← Kernel.fst_eq, Kernel.fst_prod])
  have e2 : ρ.map (fun t => (g2 t.1,t.2.2)) = ν.map g2 ⊗ₘ q :=
    one_draw ν m2 q η measurable_snd (by rw [← Kernel.snd_eq, Kernel.snd_prod])
  rw [← e1] at a1 b1
  rw [← e2] at a2 b2
  have n1 : Measurable fun t : ((Fields × Fields) × Content) × FieldInput × FieldInput => (g1 t.1,t.2.1) := by fun_prop
  have n2 : Measurable fun t : ((Fields × Fields) × Content) × FieldInput × FieldInput => (g2 t.1,t.2.2) := by fun_prop
  have c1 := ae_of_ae_map n1.aemeasurable b1
  have c2 := ae_of_ae_map n2.aemeasurable b2
  rw [Measure.map_map measurable_snd n1] at a1
  rw [Measure.map_map measurable_snd n2] at a2
  have mII : Measurable fun q : FieldInput × FieldInput => (inputFields .marks q.1,inputFields .marks q.2) :=
    (mI.comp measurable_fst).prodMk (mI.comp measurable_snd)
  refine ⟨ρ.map Prod.snd,?_,?_,?_,?_⟩
  · rw [Measure.map_map mII measurable_snd]
    have : ((fun q : FieldInput × FieldInput => (inputFields .marks q.1,inputFields .marks q.2)) ∘ Prod.snd) =ᵐ[ρ]
        Prod.fst ∘ Prod.fst := by
      filter_upwards [c1, c2] with t h1 h2
      obtain ⟨a,-,h1⟩ := h1
      obtain ⟨b,-,h2⟩ := h2
      have h3 : inputFields .marks t.2.1 = t.1.1.1 := congrArg Prod.fst h1
      have h4 : inputFields .marks t.2.2 = t.1.1.2 := congrArg Prod.fst h2
      exact Prod.ext h3 h4
    rw [Measure.map_congr this, ← Measure.map_map measurable_fst measurable_fst]
    have h1 : ρ.map Prod.fst = ν := Measure.fst_compProd ν η
    rw [h1]
    exact Measure.fst_compProd P _
  · rw [Measure.map_map measurable_fst measurable_snd]; exact a1
  · rw [Measure.map_map measurable_snd measurable_snd]; exact a2
  · have mS : MeasurableSet {w : FieldInput × FieldInput | TurnShared K U w.1.1 w.2.1} := by
      simp only [TurnShared, ofPred_exists]
      exact .iUnion fun a => .iUnion fun b => (measurable_fst (mG a)).inter ((measurable_snd (mG b)).inter
        (measurableSet_eq_fun ((mc a).comp measurable_fst) ((mc b).comp measurable_snd)))
    refine (ae_map_iff measurable_snd.aemeasurable mS).2 ?_
    filter_upwards [c1, c2] with t h1 h2
    obtain ⟨a,ha,h1⟩ := h1
    obtain ⟨b,hb,h2⟩ := h2
    exact ⟨a,b,ha,hb,(congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm⟩

/-- **`P545.SharedWall` without `LocalTouch`.** -/
theorem sharedWall_of (hF : FieldInputMeasurable) (hI : P1586.InteriorContents)
    (hC : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ColourOf (fieldInputLaw .marks x))
    (hT : TurnFree) : P545.SharedWall := by
  intro Ω _ x T hx hTp hl K U hK P hP p1 p2 hp
  obtain ⟨κ,hκ,hne,hac⟩ := hI Ω x hx K U hK
  obtain ⟨Q,qf,q1,q2,hq⟩ := turned_gap1 hF hx hK κ hne hac P p1 p2 hp
  obtain ⟨col,-,hcol⟩ := hC Ω x hx K U hK
  have hcol := ae_all_iff.2 hcol
  have mI : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  have hl' : ∀ᵐ q ∂Q, S16.localFields U (inputFields .marks q.1) = S16.localFields U (inputFields .marks q.2) := by
    rw [← qf] at hp
    exact (ae_of_ae_map (by fun_prop) hp).mono fun q h => h.1
  refine ⟨Q,qf,q1,q2,?_⟩
  have := (P589.surface_core _ x hx).1
  have := P599.companion_markov hF .free x hx .marks (by decide)
  have hs := (P589.surface_core _ x hx).2.2.1
  have hφ := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have he : (fieldInputLaw .marks x).map Prod.fst = x.primary.law.map (surfaceInput x) := by
    rw [P599.fieldInputLaw_eq .marks x hs hφ]
    exact Measure.fst_compProd _ _
  obtain ⟨S,hS,hSe⟩ := hT Ω x T hx hTp hl K U hK
  have hSF : ∀ᵐ v ∂fieldInputLaw .marks x, v.1 ∈ S := by
    rw [← he] at hS
    exact ae_of_ae_map measurable_fst.aemeasurable hS
  have hv := P599.vector_eq .marks x hs hφ T (hl .marks).2.1 K U
  filter_upwards [hq, hl',
    ae_of_ae_map measurable_fst.aemeasurable (q1.ae_le hcol),
    ae_of_ae_map measurable_snd.aemeasurable (q2.ae_le hcol),
    ae_of_ae_map measurable_fst.aemeasurable (q1.ae_le hSF),
    ae_of_ae_map measurable_snd.aemeasurable (q2.ae_le hSF),
    ae_of_ae_map measurable_fst.aemeasurable (q1.ae_le hv),
    ae_of_ae_map measurable_snd.aemeasurable (q2.ae_le hv)] with q ⟨a,b,ha,hb,h⟩ hl c1 c2 s1 s2 v1 v2 i
  have ek := hSe _ s1 _ s2 ⟨a,b,ha,hb,h,by rw [c1 a ha, c2 b hb, hl, place_of_turned ha.1 hb.1 h]⟩
  have ev := v1.trans ((congrArg P599.unitLaws (Subtype.ext ek)).trans v2.symm)
  exact congrArg (fun z => ((z i) : Measure LocalProfiles)) ev

end CriticalFK.P1768

#print axioms CriticalFK.P1768.sharedWall_of
