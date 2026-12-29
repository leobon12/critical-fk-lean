import CriticalFK.P1942Plan
import CriticalFK.P660
import CriticalFK.P659Joint

/-! P1970: **`P1942.Gap8`, from the records to the casts.** `castLaw J` is `drawn J` with the density `dens` and three more variables (label u, frame p,
common length s), whose kernel `extra` reads the skeleton of the record only (`pre_int`, `cast_int`). No hypotheses: `fieldCompanionKernel` is a Markov
kernel or 0, and the mass of `castLaw` comes from the clause `law`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1970
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942
open S10 (AuxiliaryField)

/-- Tonelli: the variable n is drawn first. -/
theorem swap_int {R P N S : Type} [MeasurableSpace R] [MeasurableSpace P] [MeasurableSpace N] [MeasurableSpace S] (J : Measure R) [SFinite J]
    (u : Measure ℝ) [SFinite u] (m : Measure S) [SFinite m] (p : Kernel R P) [IsSFiniteKernel p] (k : Kernel R N) [IsSFiniteKernel k]
    {d : R × ℝ → ℝ≥0∞} (hd : Measurable d) {f : (((R × ℝ) × P) × N) × S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂((((J.prod u).withDensity d ⊗ₘ p.comap (fun x : R × ℝ => x.1) measurable_fst) ⊗ₘ
      k.comap (fun a : (R × ℝ) × P => a.1.1) measurable_fst.fst).prod m) =
    ∫⁻ r, ∫⁻ n, ∫⁻ e, d (r,e.1.1) * f ((((r,e.1.1),e.1.2),n),e.2) ∂((u.prod (p r)).prod m) ∂k r ∂J := by
  have m1 : Measurable fun a : ((R × ℝ) × P) × N => ∫⁻ s, f (a,s) ∂m := hf.lintegral_prod_right'
  have m2 : Measurable fun a : (R × ℝ) × P => ∫⁻ n, ∫⁻ s, f ((a,n),s) ∂m ∂k a.1.1 :=
    m1.lintegral_kernel_prod_right' (κ := k.comap (fun a : (R × ℝ) × P => a.1.1) measurable_fst.fst)
  have m3 : Measurable fun x : R × ℝ => ∫⁻ q, ∫⁻ n, ∫⁻ s, f (((x,q),n),s) ∂m ∂k x.1 ∂p x.1 :=
    m2.lintegral_kernel_prod_right' (κ := p.comap (fun x : R × ℝ => x.1) measurable_fst)
  rw [lintegral_prod _ hf.aemeasurable, Measure.lintegral_compProd m1]
  simp only [Kernel.comap_apply]
  rw [Measure.lintegral_compProd m2]
  simp only [Kernel.comap_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _ hd m3, lintegral_prod _ (hd.mul m3).aemeasurable]
  refine lintegral_congr fun r => ?_
  have h1 : Measurable fun q : N × ((ℝ × P) × S) => d (r,q.2.1.1) * f ((((r,q.2.1.1),q.2.1.2),q.1),q.2.2) :=
    (hd.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  have h2 : Measurable fun q : ((ℝ × P) × S) × N => d (r,q.1.1.1) * f ((((r,q.1.1.1),q.1.1.2),q.2),q.1.2) := h1.comp measurable_swap
  rw [lintegral_lintegral_swap (f := fun n (e : (ℝ × P) × S) => d (r,e.1.1) * f ((((r,e.1.1),e.1.2),n),e.2)) h1.aemeasurable,
    lintegral_prod _ h2.lintegral_prod_right'.aemeasurable, lintegral_prod _ h2.lintegral_prod_right'.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun t => ?_
  have k3 : Measurable fun q : P => ∫⁻ n, ∫⁻ s, f ((((r,t),q),n),s) ∂m ∂k r :=
    m2.comp (by fun_prop : Measurable fun q : P => (((r,t),q) : (R × ℝ) × P))
  change d (r,t) * ∫⁻ q, ∫⁻ n, ∫⁻ s, f ((((r,t),q),n),s) ∂m ∂k r ∂p r = _
  rw [← lintegral_const_mul _ k3]
  refine lintegral_congr fun q => ?_
  have k2 : Measurable fun y : N × S => f ((((r,t),q),y.1),y.2) := hf.comp (by fun_prop)
  rw [← lintegral_const_mul _ k2.lintegral_prod_right', ← lintegral_lintegral_swap
    (f := fun (n : N) (s : S) => d (r,t) * f ((((r,t),q),n),s)) (k2.const_mul _).aemeasurable]
  exact lintegral_congr fun n => (lintegral_const_mul _ (k2.comp measurable_prodMk_left)).symm

/-- A skeleton with the empty collection of loops. -/
def bare (k : Skel) : DecoratedPalmPoint := (k.1.1,default,k.1.2)
theorem bare_measurable : Measurable bare := by unfold bare; fun_prop

theorem red_bare (r : CutRecord) : redMarks (bare (skel r)) = redMarks r.1 := by
  rw [redMarks_apply, redMarks_apply]; rfl

local instance : IsProbabilityMeasure mixedLength := P1361.mixedLength_prob

/-- Label, frame, common length: they read the skeleton. -/
def extra : Kernel Skel ((ℝ × P1699.Marks) × ℝ) :=
  ((Kernel.const _ P494.unif) ×ₖ redMarks.comap bare bare_measurable) ×ₖ Kernel.const _ mixedLength
local instance : IsMarkovKernel extra := by unfold extra; infer_instance

theorem extra_apply (r : CutRecord) : extra (skel r) = (P494.unif.prod (redMarks r.1)).prod mixedLength := by
  rw [extra, Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, Kernel.const_apply, Kernel.comap_apply, red_bare]

/-- The density, read from the skeleton. -/
def wt (k : Skel) : ℝ≥0∞ := ENNReal.ofReal (factor * k.2.1.1.1 ^ 4)
theorem wt_measurable : Measurable wt := by unfold wt; fun_prop

variable {J : Measure CutRecord}

/-- **The casts without J'**: a record with free marks, then the extra variables. -/
theorem pre_int [SFinite J] {f : Pre → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂preLaw J = ∫⁻ x, ∫⁻ e, wt (skel x.1) * f ((((x.1,e.1.1),e.1.2),x.2),e.2) ∂extra (skel x.1) ∂(J ⊗ₘ freeMarks) := by
  have m1 : Measurable fun q : (CutRecord × P1699.Marks) × ((ℝ × P1699.Marks) × ℝ) =>
      wt (skel q.1.1) * f ((((q.1.1,q.2.1.1),q.2.1.2),q.1.2),q.2.2) :=
    (wt_measurable.comp (skel_measurable.comp measurable_fst.fst)).mul (hf.comp (by fun_prop))
  have m2 : Measurable fun x : CutRecord × P1699.Marks =>
      ∫⁻ e, wt (skel x.1) * f ((((x.1,e.1.1),e.1.2),x.2),e.2) ∂extra (skel x.1) :=
    m1.lintegral_kernel_prod_right' (κ := extra.comap (fun x : CutRecord × P1699.Marks => skel x.1) (skel_measurable.comp measurable_fst))
  rw [Measure.lintegral_compProd m2]
  simp only [extra_apply]
  exact swap_int J P494.unif mixedLength (redMarks.comap (fun r : CutRecord => r.1) measurable_fst) freeMarks dens_measurable' hf

theorem pre_ac [SFinite J] : (preLaw J).map (fun v => (v.1.1.1.1,v.1.2)) ≪ J ⊗ₘ freeMarks := by
  have mp : Measurable fun v : Pre => (v.1.1.1.1,v.1.2) := by fun_prop
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply mp hN, ← lintegral_indicator_one (mp hN), pre_int (measurable_one.indicator (mp hN))]
  refine (lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => ?_)).trans lintegral_zero
  have : ∀ e : (ℝ × P1699.Marks) × ℝ, ((fun v : Pre => (v.1.1.1.1,v.1.2)) ⁻¹' N).indicator (1 : Pre → ℝ≥0∞)
      ((((x.1,e.1.1),e.1.2),x.2),e.2) = 0 := fun e => indicator_of_notMem (by exact hx) _
  simp only [this, mul_zero, lintegral_zero]

/-- The frame p. -/
theorem first_ae [SFinite J] (hJ : ∀ᵐ r ∂J, PalmGood r.1) :
    ∀ᵐ v ∂preLaw J, ST2.DistinctMarks v.1.1.2 ∧ v.1.1.2 2 ∈ redSide v.1.1.1.1.1 := by
  have a0 : ∀ᵐ x ∂P1942.rho J, PalmGood x.1.1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_fst.ae hJ)
  have hm : MeasurableSet {a : Draw | ST2.DistinctMarks a.2 ∧ (a.1.1.1,a.2) ∈ redSet} :=
    (P48.measurableSet_distinctMarks.preimage measurable_snd).inter
      (redSet_measurable.preimage (by fun_prop : Measurable fun a : Draw => (a.1.1.1,a.2)))
  have a1 : ∀ᵐ a ∂(P1942.rho J ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop)),
      ST2.DistinctMarks a.2 ∧ (a.1.1.1,a.2) ∈ redSet := by
    refine Measure.ae_compProd_of_ae_ae hm (a0.mono fun x hx => ?_)
    have h0 : redProb x.1.1 ≠ 0 := by rw [redProb_eq]; exact (hx.sides _).ne'
    exact Filter.Eventually.and ((red_ac _).ae_le hx.distinct)
      ((red_ae h0 (measurable_prodMk_left redSet_measurable)).2 (ae_of_all _ fun p hp => hp))
  have : SFinite (P1942.rho J) := by unfold P1942.rho; infer_instance
  rw [← Measure.fst_compProd (P1942.rho J ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop))
    (P782.palmMarks.comap (fun a : Draw => a.1.1.1) (by fun_prop))] at a1
  exact Measure.quasiMeasurePreserving_fst.ae (ae_of_ae_map measurable_fst.aemeasurable a1)

theorem framed_ae [SFinite J] (hJ : ∀ᵐ r ∂J, PalmGood r.1) : ∀ᵐ v ∂preLaw J, Framed v := by
  have mt : Measurable fun x : CutRecord × P1699.Marks => (x.1.1.2.2.1,x.2 2) :=
    measurable_fst.fst.snd.snd.fst.prodMk ((measurable_pi_apply 2).comp measurable_snd)
  have hm : MeasurableSet {x : CutRecord × P1699.Marks | ST2.DistinctMarks x.2 ∧ x.2 2 ∉ x.1.1.2.2.1.trace} :=
    (P48.measurableSet_distinctMarks.preimage measurable_snd).inter (P170.measurableSet_trace.preimage mt).compl
  have b1 : ∀ᵐ x ∂J ⊗ₘ freeMarks, ST2.DistinctMarks x.2 ∧ x.2 2 ∉ x.1.1.2.2.1.trace :=
    Measure.ae_compProd_of_ae_ae hm (hJ.mono fun r hr => Filter.Eventually.and hr.distinct (third_off hr))
  have b2 : ∀ᵐ x ∂J ⊗ₘ freeMarks, PalmGood x.1.1 := by
    rw [← Measure.fst_compProd J freeMarks] at hJ
    exact ae_of_ae_map measurable_fst.aemeasurable hJ
  have b3 := ae_of_ae_map (f := fun v : Pre => (v.1.1.1.1,v.1.2)) (by fun_prop) (pre_ac.ae_le (b1.and b2))
  filter_upwards [first_ae hJ, b3] with v h1 h2
  exact ⟨h2.2.simple,h2.2.planar,h1.1,h1.2,h2.1.1,h2.1.2⟩

/-! ### With J' -/

local instance companion_finite : IsFiniteKernel fieldCompanionKernel := by
  unfold fieldCompanionKernel
  split_ifs with h
  · have := h.choose_spec.1; infer_instance
  · infer_instance

local instance : IsSFiniteKernel P1853.seenKernel := by
  unfold P1853.seenKernel P705.targetKernel; infer_instance

/-- **The casts from `drawn`.** -/
theorem cast_int [SFinite J] (hJ : ∀ᵐ r ∂J, PalmGood r.1) {f : Cast → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂castLaw J = ∫⁻ y, ∫⁻ e, wt (skel y.1.1) * f ((((( y.1.1,e.1.1),e.1.2),y.1.2),e.2),y.2) ∂extra (skel y.1.1) ∂drawn J := by
  have mh : Measurable here := P782.measurable_moveRecord.comp (by fun_prop : Measurable fun v : Pre => (v.1.1.1.1,v.1.2))
  let K : Kernel (CutRecord × P1699.Marks) AuxiliaryField :=
    P1853.seenKernel.comap (fun x => tgt (P782.moveRecord x).1) (tgt_measurable.comp P782.measurable_moveRecord.fst)
  have m0 : Measurable fun v : Pre => ∫⁻ j, f (v,j) ∂K (v.1.1.1.1,v.1.2) :=
    hf.lintegral_kernel_prod_right' (κ := K.comap (fun v : Pre => (v.1.1.1.1,v.1.2)) (by fun_prop))
  have m1 : Measurable fun q : ((CutRecord × P1699.Marks) × AuxiliaryField) × ((ℝ × P1699.Marks) × ℝ) =>
      wt (skel q.1.1.1) * f (((((q.1.1.1,q.2.1.1),q.2.1.2),q.1.1.2),q.2.2),q.1.2) :=
    (wt_measurable.comp (skel_measurable.comp measurable_fst.fst.fst)).mul (hf.comp (by fun_prop))
  have m2 : Measurable fun y : (CutRecord × P1699.Marks) × AuxiliaryField =>
      ∫⁻ e, wt (skel y.1.1) * f (((((y.1.1,e.1.1),e.1.2),y.1.2),e.2),y.2) ∂extra (skel y.1.1) :=
    m1.lintegral_kernel_prod_right' (κ := extra.comap (fun y : (CutRecord × P1699.Marks) × AuxiliaryField => skel y.1.1)
    (skel_measurable.comp measurable_fst.fst))
  have e1 : ∫⁻ y, f y ∂castLaw J = ∫⁻ v, ∫⁻ j, f (v,j) ∂K (v.1.1.1.1,v.1.2) ∂preLaw J := by
    have : SFinite (preLaw J) := by unfold preLaw P1942.rho; infer_instance
    rw [castLaw, Measure.lintegral_compProd hf]
    refine lintegral_congr_ae ((framed_ae hJ).mono fun v hv => ?_)
    have k := face_kernel hv inferInstance
    exact congrArg (fun μ : Measure AuxiliaryField => ∫⁻ j, f (v,j) ∂μ) k
  rw [e1, pre_int m0, drawn, Measure.lintegral_compProd m2]
  refine lintegral_congr fun x => ?_
  have k1 : Measurable fun q : ((ℝ × P1699.Marks) × ℝ) × AuxiliaryField => f ((((( x.1,q.1.1.1),q.1.1.2),x.2),q.1.2),q.2) :=
    hf.comp (by fun_prop)
  change ∫⁻ e, wt (skel x.1) * ∫⁻ j, f ((((( x.1,e.1.1),e.1.2),x.2),e.2),j) ∂K x ∂extra (skel x.1) =
    ∫⁻ j, ∫⁻ e, wt (skel x.1) * f ((((( x.1,e.1.1),e.1.2),x.2),e.2),j) ∂extra (skel x.1) ∂K x
  rw [← lintegral_lintegral_swap (f := fun (e : (ℝ × P1699.Marks) × ℝ) (j : AuxiliaryField) =>
    wt (skel x.1) * f ((((( x.1,e.1.1),e.1.2),x.2),e.2),j)) (k1.const_mul _).aemeasurable]
  exact lintegral_congr fun e => (lintegral_const_mul _ (k1.comp measurable_prodMk_left)).symm

theorem cast_ac [SFinite J] (hJ : ∀ᵐ r ∂J, PalmGood r.1) : (castLaw J).map (fun y => ((y.1.1.1.1.1,y.1.1.2),y.2)) ≪ drawn J := by
  have mp : Measurable fun y : Cast => ((y.1.1.1.1.1,y.1.1.2),y.2) := by fun_prop
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply mp hN, ← lintegral_indicator_one (mp hN), cast_int hJ (measurable_one.indicator (mp hN))]
  refine (lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => ?_)).trans lintegral_zero
  have : ∀ e : (ℝ × P1699.Marks) × ℝ, ((fun y : Cast => ((y.1.1.1.1.1,y.1.1.2),y.2)) ⁻¹' N).indicator (1 : Cast → ℝ≥0∞)
      (((((x.1.1,e.1.1),e.1.2),x.1.2),e.2),x.2) = 0 := fun e => indicator_of_notMem (by exact hx) _
  simp only [this, mul_zero, lintegral_zero]

/-- What the scene reads of a cast besides the fields. -/
abbrev Rest := ((Skel × ℝ) × P1699.Marks) × P1699.Marks × ℝ
def restOf (v : Pre) : Rest := (((skel v.1.1.1.1,v.1.1.1.2),v.1.1.2),v.1.2,v.2)
theorem restOf_measurable : Measurable restOf :=
  (((skel_measurable.comp (by fun_prop : Measurable fun v : Pre => v.1.1.1.1)).prodMk (by fun_prop : Measurable fun v : Pre => v.1.1.1.2)).prodMk
    (by fun_prop : Measurable fun v : Pre => v.1.1.2)).prodMk (by fun_prop : Measurable fun v : Pre => (v.1.2,v.2))

local instance : IsProbabilityMeasure fairBit := P659.fairBit_probability

/-- **The fields are independent of all the rest.** -/
theorem cast_law [SFinite J] (hJ : ∀ᵐ r ∂J, PalmGood r.1) {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)}
    (hF : IsSplit J F) : (castLaw J).map (fun y => (restOf y.1,F ((y.1.1.1.1.1,y.1.1.2),y.2))) = ((preLaw J).map restOf).prod halfLaw := by
  have mF := hF.meas
  have mG : Measurable fun y : Cast => (restOf y.1,F ((y.1.1.1.1.1,y.1.1.2),y.2)) :=
    (restOf_measurable.comp measurable_fst).prodMk (mF.comp (by fun_prop))
  have : SFinite (preLaw J) := by unfold preLaw P1942.rho; infer_instance
  have : SFinite halfLaw := by unfold halfLaw; infer_instance
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let g : (Skel × P1699.Marks) × (Bool × (Bool → Fld dWin)) → ℝ≥0∞ := fun q =>
    ∫⁻ e, wt q.1.1 * f ((((q.1.1,e.1.1),e.1.2),q.1.2,e.2),q.2) ∂extra q.1.1
  have mg : Measurable g := by
    have m1 : Measurable fun q : ((Skel × P1699.Marks) × (Bool × (Bool → Fld dWin))) × ((ℝ × P1699.Marks) × ℝ) =>
        wt q.1.1.1 * f ((((q.1.1.1,q.2.1.1),q.2.1.2),q.1.1.2,q.2.2),q.1.2) :=
      (wt_measurable.comp measurable_fst.fst.fst).mul (hf.comp (by fun_prop))
    exact m1.lintegral_kernel_prod_right' (κ := extra.comap (fun q : (Skel × P1699.Marks) × (Bool × (Bool → Fld dWin)) => q.1.1) measurable_fst.fst)
  have ms : Measurable fun x : CutRecord × P1699.Marks => (skel x.1,x.2) := (skel_measurable.comp measurable_fst).prodMk measurable_snd
  have md : Measurable fun y : (CutRecord × P1699.Marks) × AuxiliaryField => ((skel y.1.1,y.1.2),F y) := (ms.comp measurable_fst).prodMk mF
  have mv : Measurable fun w : Rest => ∫⁻ v, f (w,v) ∂halfLaw := hf.lintegral_prod_right'
  have mw : Measurable fun k : Skel × P1699.Marks => ∫⁻ v, g (k,v) ∂halfLaw := mg.lintegral_prod_right'
  rw [lintegral_map hf mG, cast_int hJ (f := fun y => f (restOf y.1,F ((y.1.1.1.1.1,y.1.1.2),y.2))) (hf.comp mG), lintegral_prod _ hf.aemeasurable,
    lintegral_map mv restOf_measurable, pre_int (f := fun v => ∫⁻ w, f (restOf v,w) ∂halfLaw) (mv.comp restOf_measurable)]
  change ∫⁻ y, g ((skel y.1.1,y.1.2),F y) ∂drawn J = _
  rw [← lintegral_map mg md, hF.law, lintegral_prod _ mg.aemeasurable, lintegral_map mw ms]
  refine lintegral_congr fun x => ?_
  have k1 : Measurable fun q : ((ℝ × P1699.Marks) × ℝ) × (Bool × (Bool → Fld dWin)) =>
      f ((((skel x.1,q.1.1.1),q.1.1.2),x.2,q.1.2),q.2) := hf.comp (by fun_prop)
  change ∫⁻ v, ∫⁻ e, wt (skel x.1) * f ((((skel x.1,e.1.1),e.1.2),x.2,e.2),v) ∂extra (skel x.1) ∂halfLaw =
    ∫⁻ e, wt (skel x.1) * ∫⁻ v, f ((((skel x.1,e.1.1),e.1.2),x.2,e.2),v) ∂halfLaw ∂extra (skel x.1)
  rw [← lintegral_lintegral_swap (f := fun (e : (ℝ × P1699.Marks) × ℝ) (v : Bool × (Bool → Fld dWin)) =>
    wt (skel x.1) * f ((((skel x.1,e.1.1),e.1.2),x.2,e.2),v)) (k1.const_mul _).aemeasurable]
  exact lintegral_congr fun e => lintegral_const_mul _ (k1.comp measurable_prodMk_left)

/-- **`P1942.Gap8`.** -/
theorem Gap8_of : CriticalFK.P1942.Gap8 := by
  intro J F hJ hF
  have := hJ.sigma
  have hg : ∀ᵐ r ∂J, PalmGood r.1 := hJ.good.mono fun r hr => hr.1
  have hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1 := hJ.good.mono fun r hr => hr.2.valid.1.1
  have pr : IsProbabilityMeasure (P1942.rho J) := (P1816.reweighted hJ.pairs hv).1
  have pp : IsProbabilityMeasure (preLaw J) := by unfold preLaw; infer_instance
  have ph : IsProbabilityMeasure halfLaw := by unfold halfLaw; infer_instance
  have law := cast_law hg hF
  have mG : Measurable fun y : Cast => (restOf y.1,F ((y.1.1.1.1.1,y.1.1.2),y.2)) :=
    (restOf_measurable.comp measurable_fst).prodMk (hF.meas.comp (by fun_prop))
  have pm := (Measure.isProbabilityMeasure_map_iff (μ := preLaw J) restOf_measurable.aemeasurable).2 pp
  have pc : IsProbabilityMeasure (castLaw J) := (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).1 (by rw [law]; infer_instance)
  have mp : Measurable fun y : Cast => ((y.1.1.1.1.1,y.1.1.2),y.2) := by fun_prop
  have up {q : Pre → Prop} (h : ∀ᵐ v ∂preLaw J, q v) : ∀ᵐ y ∂castLaw J, q y.1 := by
    obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    have k : ∀ᵐ y ∂castLaw J, y.1 ∈ Nᶜ := Measure.ae_compProd_of_ae_fst _ (p := fun v => v ∈ Nᶜ) hNm.compl (measure_eq_zero_iff_ae_notMem.1 hN0)
    exact k.mono fun y hy => by by_contra hc; exact hy (hN hc)
  refine ⟨pc, ?_, ?_, law, ae_of_ae_map mp.aemeasurable ((cast_ac hg).ae_le hF.loops),
    ae_of_ae_map mp.aemeasurable ((cast_ac hg).ae_le hF.reads)⟩
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    have mr : Measurable fun y : Cast => (y.1.1.1.1.1,y.1.1.2) := by fun_prop
    rw [Measure.map_apply mr hN]
    exact measure_eq_zero_iff_ae_notMem.2 (up (ae_of_ae_map (f := fun v : Pre => (v.1.1.1.1,v.1.2)) (by fun_prop)
      (pre_ac.ae_le (measure_eq_zero_iff_ae_notMem.1 h0))))
  · have hl : ∀ᵐ v ∂preLaw J, 0 < v.2 := Measure.quasiMeasurePreserving_snd.ae P660.length_pos
    exact (up ((framed_ae hg).and hl)).mono fun y h => ⟨h.1.red,h.1.first,h.1.second,h.2⟩

end CriticalFK.P1970
#print axioms CriticalFK.P1970.Gap8_of
