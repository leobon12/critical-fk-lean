import CriticalFK.P1602Gaps
import CriticalFK.P701Kernel
import CriticalFK.P599Kernel

/-! P1602: `PooledShells` from three disjoint pieces. A pool of a ring has a part for the central loop (`RootPools`) and a
part for directions, sources and targets (`SamplePools`); the third piece (`SharedSlices`) couples two inputs with their
explorations and does not know any pool.

WHY THE POOL OF A SHELL IS NOT THE POOL OF THE PROTOTYPE DRAWN BY THE SAME RECIPE. The length s of the central loop in the
unit P has the density exp(-s-1/s) (`S48.mixedLength`), which is no power of s. A shell with label i sees its loops in another
unit, so the chances of two loops in the ring to be the central one have another ratio than at the prototype. If the pool
showed ONE candidate for the central loop, the two joint laws of loop and pool would be singular to each other in part.
So the pool shows a finite list of candidates, long enough for all labels i, and every candidate has positive chance. The
pieces ask only for absolute continuity of the pool laws, shell with respect to prototype. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1602
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11

/-- Input with added field, and its exploration. -/
abbrev Full := FieldInput × P598.Slice

/-- Both fields in the chart `marks`, and the central loop there. -/
abbrev RootView := Fields × ST3.Loop

def rootView (v : FieldInput) : RootView := (inputFields .marks v,gaugeLoop .marks v.1.2.1.1)

/-- The shell c as a window. -/
def shellWindow (c : GridCode) : Window :=
  ⟨{w : ℂ | 1/2 * (ringAt c).radius < ‖w - (ringAt c).center‖ ∧ ‖w - (ringAt c).center‖ < 3 * (ringAt c).radius},
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)⟩

/-- The similarity of the shell c on the sphere: prototype ring → shell. -/
def shellSphere (c : GridCode) : ST1.Sphere → ST1.Sphere := affineSphere (shellShift c) ((ringAt c).radius : ℂ)

/-- Fields seen from the shell c with label i. -/
def shellFields (c : GridCode) (i : ℕ) (F : Fields) : Fields :=
  zoomFields (shellShift c) ((ringAt c).radius : ℂ) (i * Real.log 2) F

/-- u' at the prototype is u at the shell c: same fields near the ring, same added field everywhere, same central loop. -/
def RootAlike (c : GridCode) (i : ℕ) (u u' : RootView) : Prop :=
  S16.localFields protoWindow u'.1 = S16.localFields protoWindow (shellFields c i u.1) ∧
  u'.1.2 = (shellFields c i u.1).2 ∧ shellSphere c '' u'.2.trace = u.2.trace

/-- Pools for the central loop: independent of both fields; in the prototype ring fields and pool leave a finite list of
candidates; the pool of a shell is absolutely continuous to that of the prototype seen from it. They read only fields and loop. -/
structure IsRootPools {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ρ₀ : Kernel RootView Seeds)
    (ρ : (s : Finset GridCode) → Kernel RootView (s → Seeds)) : Prop where
  markov : IsMarkovKernel ρ₀
  pool : (((fieldInputLaw .marks x).map rootView) ⊗ₘ ρ₀).map (fun r => (r.1.1,r.2)) =
    ((fieldInputLaw .marks x).map (inputFields .marks)).prod seedsLaw
  list : ∃ (N : S15.LocalPair protoWindow × Seeds → ℕ) (f : S15.LocalPair protoWindow × Seeds → ℕ → ST3.Loop),
    Measurable N ∧ (∀ j, Measurable fun l => f l j) ∧ ∀ᵐ r ∂((fieldInputLaw .marks x).map rootView) ⊗ₘ ρ₀,
      r.1.2.trace ⊆ onSphere protoWindow →
        ∃ j < N (S16.localFields protoWindow r.1.1,r.2), r.1.2 = f (S16.localFields protoWindow r.1.1,r.2) j
  shells : ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) → IsMarkovKernel (ρ s) ∧
    (((fieldInputLaw .marks x).map rootView) ⊗ₘ ρ s).map (fun r => (r.1.1,r.2)) =
      ((fieldInputLaw .marks x).map (inputFields .marks)).prod (Measure.pi fun _ => seedsLaw)
  moved : ∃ G : Set RootView, (∀ᵐ u ∂(fieldInputLaw .marks x).map rootView, u ∈ G) ∧
    ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) → ∀ (c : s) (i : ℕ), (ringAt c).label = i →
      ∀ u ∈ G, ∀ u' ∈ G, RootAlike c i u u' → (ρ s u).map (fun p => p c) ≪ ρ₀ u'

def RootPools : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → P1816.MixedPair (I01.inputLaw x) → ∃ ρ₀ ρ, IsRootPools x ρ₀ ρ

/-- The caller D of w' (prototype) is the caller C of w seen from the shell c. The base level is not compared: the
exploration of a tree does not show it. -/
def MovedCaller (c : GridCode) (C D : UnroutedCaller) : Prop :=
  (points C.node.domain : Set ℂ) = (fun w => shellShift c + ((ringAt c).radius : ℂ) * w) '' points D.node.domain ∧
    C.kind = D.kind ∧ C.interiorSide = D.interiorSide

/-- Same directed walls after the similarity, in both directions. -/
def SameWalls (c : GridCode) (S S' : S10.WallSystem) : Prop :=
  (∀ W, S10.Occurs S W → ∃ W', S10.Occurs S' W' ∧ shellSphere c '' W'.loop.trace = W.loop.trace ∧
    shellSphere c '' W'.left = W.left) ∧
  ∀ W', S10.Occurs S' W' → ∃ W, S10.Occurs S W ∧ shellSphere c '' W'.loop.trace = W.loop.trace ∧
    shellSphere c '' W'.left = W.left

/-- The exploration w' near the prototype ring is the exploration w near the shell c. Callers correspond everywhere; their
sources and targets agree in the ring (elsewhere the lengths have changed). -/
def SliceAlike (c : GridCode) (i : ℕ) (w w' : Full) : Prop :=
  RootAlike c i (rootView w.1) (rootView w'.1) ∧
  SameWalls c (comparisonWalls w.2.1.1) (comparisonWalls w'.2.1.1) ∧
  ∀ n m, P598.present w.2 n → P598.present w'.2 m → MovedCaller c (P598.caller w.2 n) (P598.caller w'.2 m) →
    (sourcePoint (P598.alone w'.2) 0 m ∈ onSphere protoWindow ∨ sourcePoint (P598.alone w.2) 0 n ∈ onSphere (shellWindow c) →
      shellSphere c (sourcePoint (P598.alone w'.2) 0 m) = sourcePoint (P598.alone w.2) 0 n) ∧
    ∀ k, (P598.localTarget w'.2 m protoWindow k).map (shellSphere c) = P598.localTarget w.2 n (shellWindow c) k

/-- Pools for the whole exploration near the prototype ring and near separated shells. -/
structure IsRingPools {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (q : Kernel SurfaceInput P598.Slice)
    (κ₀ : Kernel Full Seeds) (κ : (s : Finset GridCode) → Kernel Full (s → Seeds)) : Prop where
  pool : P598.IsJointPools .marks x q seedsLaw κ₀
  knows : P598.Knows .marks x q protoWindow κ₀
  shells : ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) →
    P598.IsJointPools .marks x q (Measure.pi fun _ => seedsLaw) (κ s)
  moved : ∃ G : Set Full, (∀ᵐ w ∂P598.jointInput .marks x q, w ∈ G) ∧
    ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) → ∀ (c : s) (i : ℕ), (ringAt c).label = i →
      ∀ w ∈ G, ∀ w' ∈ G, SliceAlike c i w w' → (κ s w).map (fun p => p c) ≪ κ₀ w'

/-- Pools for directions, sources and targets, on top of ANY pools for the central loop. -/
def SamplePools : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x →
    ∀ q : Kernel SurfaceInput P598.Slice, P598.IsRealization .marks (I01.inputLaw x) q →
    ∀ ρ₀ ρ, IsRootPools x ρ₀ ρ → ∃ κ₀ κ, IsRingPools x q κ₀ κ

/-- One coupling for one shell: two inputs with their explorations and one chart which serves both. -/
def SharedSlices : Prop :=
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ →
    ∀ q : Kernel SurfaceInput P598.Slice, P598.IsRealization .marks (I01.inputLaw x₀) q →
    ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i →
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
      (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'),
      IsSurfaceBlocks .free x T F L → IsSurfaceBlocks .free y T' F' N → SameInput x₀ x → SameInput x₀ y →
      (∀ j, y.primary.scale j = x.primary.scale j / 2 ^ i) →
      ∃ Λ : Measure ((Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice)), IsProbabilityMeasure Λ ∧
        Λ.map (fun r => r.1.1) ≪ ptLaw x ∧ Λ.map (fun r => r.2.1) ≪ ptLaw y ∧
        P598.jointInput .marks x₀ q ≪ Λ.map (fun r => (ptInput x r.1.1,r.1.2)) ∧
        Λ.map (fun r => (ptInput x r.1.1,r.1.2)) ≪ P598.jointInput .marks x₀ q ∧
        Λ.map (fun r => (ptInput y r.2.1,r.2.2)) ≪ P598.jointInput .marks x₀ q ∧
        ∀ᵐ r ∂Λ, SliceAlike c i (ptInput x r.1.1,r.1.2) (ptInput y r.2.1,r.2.2) ∧
          (onRed (ptInput x r.1.1) → onRed (ptInput y r.2.1)) ∧
          ∃ c' b, SamePieces x y (shellShift c) ((ringAt c).radius : ℂ) protoBand protoWindow c' b
              (ptChart r.1.1,ptChart r.2.1) ∧ SameNames L N c' b (ptChart r.1.1,ptChart r.2.1)

/-- A statement about the first coordinate alone passes to its law, measurable or not. -/
theorem ae_fst_of {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    {ρ : Measure (A × B)} [IsFiniteMeasure ρ] {p : A → Prop} (h : ∀ᵐ r ∂ρ, p r.1) : ∀ᵐ a ∂ρ.map Prod.fst, p a := by
  rw [← ρ.disintegrate ρ.condKernel] at h
  exact (Measure.ae_ae_of_ae_compProd h).mono fun a ha => (eventually_const.1 ha)

/-- The three pieces give the pools with their coupling: draw the pool from the exploration at the shell. -/
theorem pooledShells_of (hF : FieldInputMeasurable) (h1 : RootPools) (h2 : SamplePools) (h3 : SharedSlices) :
    PooledShells := by
  intro Ω₀ _ x₀ hx₀ hP q hq
  obtain ⟨ρ₀, ρ, hρ⟩ := h1 Ω₀ x₀ hx₀ hP
  obtain ⟨κ₀, κ, h⟩ := h2 Ω₀ x₀ hx₀ q hq ρ₀ ρ hρ
  have iq : IsMarkovKernel q := hq.1
  have iκ₀ : IsMarkovKernel κ₀ := h.pool.1
  have hin := hF .free Ω₀ x₀ hx₀ .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x₀) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  obtain ⟨G, hG, hmoved⟩ := h.moved
  refine ⟨κ₀, fun s => P598.averaged q (κ s), h.pool, h.knows, fun s hs hf => ?_⟩
  have hps := h.shells s hs hf
  have iκ : IsMarkovKernel (κ s) := hps.1
  have hi := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  refine ⟨inferInstance, ?_, fun c i hci Ω Ω' _ _ x y T T' F F' L N bx by' sx sy hsc => ?_⟩
  · have hm : Measurable fun v : FieldInput × (s → Seeds) => (inputFields .marks v.1,v.2) :=
      (hi.comp measurable_fst).prodMk measurable_snd
    rw [P598.averaged_law, Measure.map_map hm (by fun_prop)]
    exact hps.2
  obtain ⟨Λ, hΛ, l1, l2, cov, acX, ac, hae⟩ := h3 Ω₀ x₀ hx₀ q hq c i (hf c c.2) hci Ω Ω' x y T T' F F' L N bx by' sx sy hsc
  have mc : Measurable fun p : s → Seeds => p c := measurable_pi_apply c
  let k : Kernel Full Seeds := (κ s).map fun p => p c
  have ik : IsMarkovKernel k := Kernel.IsMarkovKernel.map _ mc
  -- the two readings are measurable up to null sets
  have aX : AEMeasurable (fun r : (Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice) => ((ptInput x r.1.1,r.1.2) : Full)) Λ := by
    have hX := (hF .free Ω x bx.1 .marks (by decide)).2.2.1
    have q1 : Measure.QuasiMeasurePreserving (fun r : (Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice) => r.1.1.1) Λ
        (surfaceLaw .marks x) := by
      refine ⟨measurable_fst.fst.fst, ?_⟩
      have := (l1.map (measurable_fst (α := Ω × S10.WallSample) (β := MosaicMarks))).trans (fst_ac x)
      rwa [Measure.map_map measurable_fst measurable_fst.fst] at this
    exact (hX.comp_quasiMeasurePreserving q1).prodMk measurable_fst.snd.aemeasurable
  have aY : AEMeasurable (fun r : (Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice) => ((ptInput y r.2.1,r.2.2) : Full)) Λ := by
    have hY := (hF .free Ω' y by'.1 .marks (by decide)).2.2.1
    have q2 : Measure.QuasiMeasurePreserving (fun r : (Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice) => r.2.1.1) Λ
        (surfaceLaw .marks y) := by
      refine ⟨measurable_snd.fst.fst, ?_⟩
      have := (l2.map (measurable_fst (α := Ω' × S10.WallSample) (β := MosaicMarks))).trans (fst_ac y)
      rwa [Measure.map_map measurable_fst measurable_snd.fst] at this
    exact (hY.comp_quasiMeasurePreserving q2).prodMk measurable_snd.snd.aemeasurable
  let X := aX.mk _
  have mX : Measurable X := aX.measurable_mk
  have eX := aX.ae_eq_mk
  let K : Kernel ((Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice)) Seeds := k.comap X mX
  have iK : IsMarkovKernel K := by infer_instance
  let g : ((Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice)) × Seeds → (Pt Ω × Pt Ω') × Seeds :=
    fun r => ((r.1.1.1,r.1.2.1),r.2)
  have mg : Measurable g := by fun_prop
  have fstΛ : (Λ ⊗ₘ K).map Prod.fst = Λ := Measure.fst_compProd Λ K
  -- laws of input and pool, on both sides
  have eXp : (Λ ⊗ₘ K).map (fun r => (((ptInput x r.1.1.1,r.1.1.2) : Full),r.2)) =
      Λ.map (fun r => ((ptInput x r.1.1,r.1.2) : Full)) ⊗ₘ k :=
    P599.map_compProd_pull Λ K k aX (eX.mono fun r hr => congrArg k hr.symm)
  have acY : (Λ ⊗ₘ K).map (fun r => (((ptInput y r.1.2.1,r.1.2.2) : Full),r.2)) ≪ P598.jointInput .marks x₀ q ⊗ₘ κ₀ := by
    let Y := aY.mk _
    have mY : Measurable Y := aY.measurable_mk
    have eY := aY.ae_eq_mk
    have e : (fun r : ((Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice)) × Seeds =>
        (((ptInput y r.1.2.1,r.1.2.2) : Full),r.2)) =ᵐ[Λ ⊗ₘ K] fun r => (Y r.1,r.2) :=
      (P599.ae_fst_compProd Λ K eY).mono fun r hr => Prod.ext hr rfl
    rw [Measure.map_congr e]
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have mYp : Measurable fun r : ((Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice)) × Seeds => (Y r.1,r.2) :=
      (mY.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_apply mYp hA, Measure.compProd_apply (mYp hA),
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (mYp hA))]
    rw [Measure.compProd_apply hA, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hA)] at h0
    filter_upwards [ae_of_ae_map aY (ac.ae_le (h0.and hG)), ae_of_ae_map aX (acX.ae_le hG), hae, eX, eY]
      with r h5 h6 h7 h8 h9
    have h10 := hmoved s hs hf c i hci _ h6 _ h5.2 h7.1
    rw [h9] at h5 h10
    change k (X r) _ = 0
    rw [show X r = (ptInput x r.1.1,r.1.2) from h8.symm, show k (ptInput x r.1.1,r.1.2) = (κ s (ptInput x r.1.1,r.1.2)).map (fun p => p c) from
      Kernel.map_apply _ mc _]
    exact h10 h5.1
  have ig : IsProbabilityMeasure ((Λ ⊗ₘ K).map g) := (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).2 inferInstance
  have proj {Z : Type} [MeasurableSpace Z] {f : (Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice) → Z} (hf : Measurable f) :
      (Λ ⊗ₘ K).map (fun r => f r.1) = Λ.map f := by
    conv_rhs => rw [← fstΛ]
    rw [Measure.map_map hf measurable_fst]; rfl
  have aXp : AEMeasurable (fun r : (Pt Ω × Pt Ω') × Seeds => (ptInput x r.1.1,r.2)) ((Λ ⊗ₘ K).map g) := by
    refine AEMeasurable.prodMk ?_ measurable_snd.aemeasurable
    have hX := (hF .free Ω x bx.1 .marks (by decide)).2.2.1
    refine hX.comp_quasiMeasurePreserving (f := fun r : (Pt Ω × Pt Ω') × Seeds => r.1.1.1) ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) mg]
    change (Λ ⊗ₘ K).map (fun r => r.1.1.1.1) ≪ _
    rw [proj (f := fun r => r.1.1.1) (by fun_prop)]
    have := (l1.map (measurable_fst (α := Ω × S10.WallSample) (β := MosaicMarks))).trans (fst_ac x)
    rwa [Measure.map_map measurable_fst measurable_fst.fst] at this
  have aYp : AEMeasurable (fun r : (Pt Ω × Pt Ω') × Seeds => (ptInput y r.1.2,r.2)) ((Λ ⊗ₘ K).map g) := by
    refine AEMeasurable.prodMk ?_ measurable_snd.aemeasurable
    have hY := (hF .free Ω' y by'.1 .marks (by decide)).2.2.1
    refine hY.comp_quasiMeasurePreserving (f := fun r : (Pt Ω × Pt Ω') × Seeds => r.1.2.1) ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) mg]
    change (Λ ⊗ₘ K).map (fun r => r.1.2.1.1) ≪ _
    rw [proj (f := fun r => r.2.1.1) (by fun_prop)]
    have := (l2.map (measurable_fst (α := Ω' × S10.WallSample) (β := MosaicMarks))).trans (fst_ac y)
    rwa [Measure.map_map measurable_fst measurable_snd.fst] at this
  have md : Measurable fun r : Full × Seeds => (r.1.1,r.2) := by fun_prop
  refine ⟨(Λ ⊗ₘ K).map g, ig, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map (by fun_prop) mg]
    exact (proj (f := fun r => r.1.1) (by fun_prop)).le.absolutelyContinuous.trans l1
  · rw [Measure.map_map (by fun_prop) mg]
    exact (proj (f := fun r => r.2.1) (by fun_prop)).le.absolutelyContinuous.trans l2
  · have e1 : fieldInputLaw .marks x₀ ⊗ₘ (P598.averaged q (κ s)).map (fun p => p c) =
        (P598.jointInput .marks x₀ q ⊗ₘ k).map fun r => (r.1.1,r.2) := by
      rw [Measure.compProd_map mc, P598.averaged_law, Measure.map_map (measurable_id.prodMap mc) (by fun_prop)]
      change _ = (P598.jointInput .marks x₀ q ⊗ₘ (κ s).map fun p => p c).map _
      rw [Measure.compProd_map mc, Measure.map_map md (measurable_id.prodMap mc)]; rfl
    have h4 := (cov.compProd_left k).map md
    rw [← eXp] at h4
    rw [e1]
    refine h4.trans (le_of_eq ?_).absolutelyContinuous
    rw [AEMeasurable.map_map_of_aemeasurable md.aemeasurable, AEMeasurable.map_map_of_aemeasurable aXp mg.aemeasurable]
    · rfl
    · exact AEMeasurable.prodMk (AEMeasurable.comp_aemeasurable (f := Prod.fst) (by rw [fstΛ]; exact aX)
        measurable_fst.aemeasurable) measurable_snd.aemeasurable
  · have h4 := acY.map md
    rw [P598.averaged_law]
    refine (le_of_eq ?_).absolutelyContinuous.trans h4
    rw [AEMeasurable.map_map_of_aemeasurable md.aemeasurable, AEMeasurable.map_map_of_aemeasurable aYp mg.aemeasurable]
    · rfl
    · exact AEMeasurable.prodMk (AEMeasurable.comp_aemeasurable (f := Prod.fst) (by rw [fstΛ]; exact aY)
        measurable_fst.aemeasurable) measurable_snd.aemeasurable
  · let e : (Pt Ω × P598.Slice) × (Pt Ω' × P598.Slice) ≃ᵐ (Pt Ω × Pt Ω') × (P598.Slice × P598.Slice) :=
      ⟨⟨fun r => ((r.1.1,r.2.1),(r.1.2,r.2.2)),fun r => ((r.1.1,r.2.1),(r.1.2,r.2.2)),fun _ => rfl,fun _ => rfl⟩,
        by simp only [Equiv.coe_fn_mk]; fun_prop, by simp only [Equiv.coe_fn_symm_mk]; fun_prop⟩
    let P : Pt Ω × Pt Ω' → Prop := fun a => S16.localFields protoWindow (ptFields y a.2) =
        S16.localFields protoWindow (zoomFields (shellShift c) ((ringAt c).radius : ℂ) (i * Real.log 2) (ptFields x a.1)) ∧
      (onRed (ptInput x a.1) → onRed (ptInput y a.2)) ∧
      ∃ c' b, SamePieces x y (shellShift c) ((ringAt c).radius : ℂ) protoBand protoWindow c' b (ptChart a.1,ptChart a.2) ∧
        SameNames L N c' b (ptChart a.1,ptChart a.2)
    have h5 : ∀ᵐ r ∂Λ.map e, P r.1 := by
      refine (e.measurableEmbedding.ae_map_iff).2 (hae.mono fun r hr => ?_)
      exact ⟨hr.1.1.1, hr.2.1, hr.2.2⟩
    have ie : IsProbabilityMeasure (Λ.map e) := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 hΛ
    have h6 := ae_fst_of h5
    rw [Measure.map_map measurable_fst e.measurable] at h6
    have h7 : ((Λ ⊗ₘ K).map g).map Prod.fst = Λ.map (Prod.fst ∘ e) := by
      rw [Measure.map_map measurable_fst mg]
      exact proj (f := Prod.fst ∘ e) (measurable_fst.comp e.measurable)
    rw [← h7] at h6
    exact ae_of_ae_map measurable_fst.aemeasurable h6

end CriticalFK.P1602
#print axioms CriticalFK.P1602.pooledShells_of
