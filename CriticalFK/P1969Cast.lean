import CriticalFK.P1942Plan
import CriticalFK.P1969Fan
import CriticalFK.P1969Loops
import CriticalFK.P1969Law

/-! P1969: the laws on the side of the casts: record, label, frames and length, given length and disks with loops, are drawn by one kernel (`castK`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1969
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942
open S10 (AuxiliaryField)

variable {J : Measure CutRecord} {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)}

/-- The kernel of J' is a probability kernel, since `castLaw` is a probability measure. -/
theorem companion_markov (hp : IsProbabilityMeasure (castLaw J)) : IsMarkovKernel fieldCompanionKernel := by
  by_cases h : ∃ K, FieldCompanionKernelSpec K
  · have e : fieldCompanionKernel = h.choose := by unfold fieldCompanionKernel; rw [dite_eq_left h]
    rw [e]; exact h.choose_spec.1
  · exfalso
    have e : fieldCompanionKernel = 0 := by unfold fieldCompanionKernel; rw [dite_eq_right h]
    have e1 : P1853.seenKernel = 0 := by
      refine Kernel.ext fun v => ?_
      rw [P1853.seenKernel, Kernel.map_apply _ measurable_fst, P705.targetKernel_apply, e]
      simp
    have e2 : castLaw J = 0 := by
      unfold castLaw
      simp [e1]
    have := hp.measure_univ
    rw [e2] at this
    simp at this

theorem cast_fst [SFinite J] (hp : IsProbabilityMeasure (castLaw J)) : (castLaw J).map Prod.fst = preLaw J := by
  have := companion_markov hp
  have : IsMarkovKernel P1853.seenKernel := Kernel.IsMarkovKernel.map _ measurable_fst
  have : SFinite (preLaw J) := by unfold preLaw P1942.rho; infer_instance
  exact Measure.fst_compProd _ _

/-! ### What a cast knows of the disks -/

theorem ring_measurable (b : Bool) : Measurable fun x : CutRecord × ℝ => ringDisk x.1 x.2 b := by
  cases b
  · exact diskPair_measurable.fst
  · exact diskPair_measurable.snd

/-- Length, disks and loops of the disks. -/
def shows (v : Pre) : Sized × (Bool → LoopCollection) := ((v.2,fun b => (ringDisk v.1.1.1.1 v.1.1.1.2 b).1),v.1.1.1.1.2.2.2)
theorem shows_measurable : Measurable shows := by
  have h : Measurable fun v : Pre => fun b => (ringDisk v.1.1.1.1 v.1.1.1.2 b).1 :=
    measurable_pi_iff.2 fun b => (ring_measurable b).fst.comp (by fun_prop : Measurable fun v : Pre => v.1.1.1)
  exact (measurable_snd.prodMk h).prodMk (by fun_prop)
theorem paired_shows (v : Pre) : paired (shows v) = diskPair v.1.1.1 := rfl

/-- The same data from the pair of disks. -/
def unpaired (t : ℝ × (LoopDisk × LoopDisk)) : Sized × (Bool → LoopCollection) :=
  ((t.1,fun b => (cond b t.2.2 t.2.1).1),fun b => (cond b t.2.2 t.2.1).2)
theorem unpaired_measurable : Measurable unpaired := by
  have h : ∀ b, Measurable fun t : ℝ × (LoopDisk × LoopDisk) => cond b t.2.2 t.2.1 := fun b => by
    cases b
    · exact measurable_snd.fst
    · exact measurable_snd.snd
  exact (measurable_fst.prodMk (measurable_pi_iff.2 fun b => (h b).fst)).prodMk (measurable_pi_iff.2 fun b => (h b).snd)
theorem shows_eq (v : Pre) : shows v = unpaired (v.2,diskPair v.1.1.1) := by
  refine Prod.ext (Prod.ext rfl (funext fun b => ?_)) (funext fun b => ?_) <;> cases b <;> rfl
theorem paired_unpaired (t : ℝ × (LoopDisk × LoopDisk)) : paired (unpaired t) = t.2 := rfl

/-! ### The kernel -/
section kernel
variable (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ))

/-- Record, label, frame p, and free marks n of the record. -/
def markK : Kernel (LoopDisk × LoopDisk) (Draw × P1699.Marks) :=
  drawK κ ⊗ₖ (P782.palmMarks.comap (fun a : Draw => a.1.1.1) (by fun_prop)).comap Prod.snd measurable_snd
/-- The same with the length. -/
def castK : Kernel (Sized × (Bool → LoopCollection)) Pre :=
  (markK κ).comap paired paired_measurable ×ₖ Kernel.deterministic (fun e => e.1.1) (by fun_prop)

instance [IsMarkovKernel κ] : IsMarkovKernel (markK κ) := by unfold markK; infer_instance
instance [IsMarkovKernel κ] : IsMarkovKernel (castK κ) := by unfold castK; infer_instance

theorem castK_lintegral [IsMarkovKernel κ] (e : Sized × (Bool → LoopCollection)) {f : Pre → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂castK κ e = ∫⁻ x, ∫⁻ p, ∫⁻ n, f (((x,p),n),e.1.1) ∂P782.palmMarks x.1.1 ∂redMarks x.1.1 ∂κ (paired e) := by
  have m1 : Measurable fun w : Draw × P1699.Marks => f (w,e.1.1) := hf.comp measurable_prodMk_right
  have e1 : ∫⁻ v, f v ∂castK κ e = ∫⁻ w, f (w,e.1.1) ∂markK κ (paired e) := by
    unfold castK
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply, Measure.prod_dirac, lintegral_map hf measurable_prodMk_right]
  have m2 : Measurable fun a : Draw => ∫⁻ n, f ((a,n),e.1.1) ∂P782.palmMarks a.1.1.1 :=
    m1.lintegral_kernel_prod_right' (κ := P782.palmMarks.comap (fun a : Draw => a.1.1.1) (by fun_prop))
  rw [e1]
  unfold markK
  rw [Kernel.lintegral_compProd _ _ _ m1]
  exact drawK_lintegral κ _ m2
end kernel

/-! ### The law of the casts -/

theorem pre_lintegral [SFinite J] {f : Pre → ℝ≥0∞} (hf : Measurable f) : ∫⁻ v, f v ∂preLaw J =
    ∫⁻ s, ∫⁻ x, ∫⁻ p, ∫⁻ n, f (((x,p),n),s) ∂P782.palmMarks x.1.1 ∂redMarks x.1.1 ∂rho J ∂mixedLength := by
  have sr : SFinite (P1942.rho J) := by unfold P1942.rho; infer_instance
  unfold preLaw
  rw [lintegral_prod_symm _ hf.aemeasurable]
  refine lintegral_congr fun s => ?_
  have m1 : Measurable fun w : Draw × P1699.Marks => f (w,s) := hf.comp measurable_prodMk_right
  have m2 : Measurable fun a : Draw => ∫⁻ n, f ((a,n),s) ∂P782.palmMarks a.1.1.1 :=
    m1.lintegral_kernel_prod_right' (κ := P782.palmMarks.comap (fun a : Draw => a.1.1.1) (by fun_prop))
  rw [Measure.lintegral_compProd m1]
  exact Measure.lintegral_compProd m2

section
variable {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ] (hκ : twoDisks ⊗ₘ κ = (rho J).map (fun x => (diskPair x,x)))
include hκ

theorem rho_lintegral {G : (LoopDisk × LoopDisk) × (CutRecord × ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (diskPair x,x) ∂rho J = ∫⁻ y, ∫⁻ x, G (y,x) ∂κ y ∂twoDisks := by
  rw [← Measure.lintegral_compProd hG, hκ]
  exact (lintegral_map hG (diskPair_measurable.prodMk measurable_id)).symm

theorem rho_disks {g : LoopDisk × LoopDisk → ℝ≥0∞} (hg : Measurable g) : ∫⁻ x, g (diskPair x) ∂rho J = ∫⁻ y, g y ∂twoDisks := by
  have k := rho_lintegral hκ (G := fun v => g v.1) (hg.comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one] at k
  exact k

/-- **Given length and disks with loops, the cast is drawn by `castK`.** -/
theorem cast_disint [SFinite J] [IsProbabilityMeasure (preLaw J)] : (preLaw J).map shows ⊗ₘ castK κ = (preLaw J).map fun v => (shows v,v) := by
  have ps : IsProbabilityMeasure ((preLaw J).map shows) := (Measure.isProbabilityMeasure_map_iff shows_measurable.aemeasurable).2 inferInstance
  have ss : SFinite ((preLaw J).map shows) := P1853.sfin _
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m0 : Measurable fun v : Pre => (shows v,v) := shows_measurable.prodMk measurable_id
  have m1 : Measurable fun e => ∫⁻ v, f (e,v) ∂castK κ e := hf.lintegral_kernel_prod_right'
  have m1' : Measurable fun v => ∫⁻ v', f (shows v,v') ∂castK κ (shows v) := m1.comp shows_measurable
  have m0' : Measurable fun v : Pre => f (shows v,v) := hf.comp m0
  rw [Measure.lintegral_compProd hf, lintegral_map m1 shows_measurable, lintegral_map hf m0, pre_lintegral m1', pre_lintegral m0']
  refine lintegral_congr fun s => ?_
  -- the integrand over a pair of disks and a record
  let G : (LoopDisk × LoopDisk) × (CutRecord × ℝ) → ℝ≥0∞ := fun w =>
    ∫⁻ p, ∫⁻ n, f (unpaired (s,w.1),(((w.2,p),n),s)) ∂P782.palmMarks w.2.1.1 ∂redMarks w.2.1.1
  have a1 : Measurable fun w : (((LoopDisk × LoopDisk) × (CutRecord × ℝ)) × P1699.Marks) × P1699.Marks =>
      f (unpaired (s,w.1.1.1),(((w.1.1.2,w.1.2),w.2),s)) :=
    hf.comp ((unpaired_measurable.comp (by fun_prop)).prodMk (by fun_prop))
  have a2 : Measurable fun w : ((LoopDisk × LoopDisk) × (CutRecord × ℝ)) × P1699.Marks =>
      ∫⁻ n, f (unpaired (s,w.1.1),(((w.1.2,w.2),n),s)) ∂P782.palmMarks w.1.2.1.1 :=
    a1.lintegral_kernel_prod_right' (κ := P782.palmMarks.comap (fun w : ((LoopDisk × LoopDisk) × (CutRecord × ℝ)) × P1699.Marks => w.1.2.1.1) (by fun_prop))
  have mG : Measurable G :=
    a2.lintegral_kernel_prod_right' (κ := redMarks.comap (fun w : (LoopDisk × LoopDisk) × (CutRecord × ℝ) => w.2.1.1) (by fun_prop))
  have mg : Measurable fun y => ∫⁻ v, f (unpaired (s,y),v) ∂castK κ (unpaired (s,y)) := m1.comp (unpaired_measurable.comp measurable_prodMk_left)
  have e1 : ∀ y, ∫⁻ v, f (unpaired (s,y),v) ∂castK κ (unpaired (s,y)) = ∫⁻ x, G (y,x) ∂κ y := fun y =>
    castK_lintegral κ (unpaired (s,y)) (f := fun v => f (unpaired (s,y),v)) (hf.comp measurable_prodMk_left)
  have e2 : ∀ x p n, ∫⁻ v, f (shows (((x,p),n),s),v) ∂castK κ (shows (((x,p),n),s)) =
      ∫⁻ v, f (unpaired (s,diskPair x),v) ∂castK κ (unpaired (s,diskPair x)) := fun x p n => by rw [shows_eq]
  have e3 : ∀ x p n, f (shows (((x,p),n),s),(((x,p),n),s)) = f (unpaired (s,diskPair x),(((x,p),n),s)) := fun x p n => by rw [shows_eq]
  simp only [e2, e3, lintegral_const, measure_univ, mul_one]
  rw [rho_disks hκ mg, lintegral_congr e1]
  exact (rho_lintegral hκ mG).symm

/-- **Length and disks of a cast.** -/
theorem cast_sized [SFinite J] : (preLaw J).map (fun v => (shows v).1) = sizedLaw := by
  let B : LoopDisk × LoopDisk → (Bool → S05.D) := fun y b => (cond b y.2 y.1).1
  have mB : Measurable B := (unpaired_measurable.fst.snd).comp (measurable_prodMk_left (x := (0:ℝ)))
  have k : twoDisks.map B = Measure.pi fun _ : Bool => S05.K 2 1 := by
    let C : S05.D × S05.D → (Bool → S05.D) := fun y b => cond b y.2 y.1
    have mC : Measurable C := measurable_pi_iff.2 fun b => by
      cases b
      · exact measurable_fst
      · exact measurable_snd
    have m2 : Measurable fun y : LoopDisk × LoopDisk => (y.1.1,y.2.1) := by fun_prop
    have m3 : Measurable fun Γ : Bool → S05.D => (Γ false,Γ true) := by fun_prop
    have e0 : unitLaw.map Prod.fst = S05.K 2 1 := by unfold unitLaw; rw [Measure.map_fst_prod, measure_univ, one_smul]
    have e1 : twoDisks.map (fun y : LoopDisk × LoopDisk => (y.1.1,y.2.1)) = (S05.K 2 1).prod (S05.K 2 1) := by
      have h := (Measure.map_prod_map unitLaw unitLaw (measurable_fst (α := S05.D) (β := LoopCollection)) (measurable_fst (α := S05.D) (β := LoopCollection))).symm
      rw [e0] at h
      exact h
    have e2 : twoDisks.map B = (twoDisks.map fun y : LoopDisk × LoopDisk => (y.1.1,y.2.1)).map C := by
      rw [Measure.map_map mC m2]
      exact congrArg (fun f => twoDisks.map f) (funext fun y => funext fun b => by cases b <;> rfl)
    rw [e2, e1, ← P494.pi_bool, Measure.map_map mC m3]
    exact (congrArg (fun f => (Measure.pi fun _ : Bool => S05.K 2 1).map f) (funext fun y => funext fun b => by cases b <;> rfl)).trans Measure.map_id
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m1 : Measurable fun v => f (shows v).1 := hf.comp shows_measurable.fst
  rw [lintegral_map hf shows_measurable.fst, pre_lintegral m1]
  unfold sizedLaw
  rw [lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun s => ?_
  have ms : Measurable fun y => f (s,B y) := hf.comp (measurable_const.prodMk mB)
  have e : ∀ x p n, f (shows (((x,p),n),s)).1 = f (s,B (diskPair x)) := fun x p n => by rw [shows_eq]; rfl
  simp only [e, lintegral_const, measure_univ, mul_one]
  have mt : Measurable fun d : Bool → S05.D => f (s,d) := hf.comp measurable_prodMk_left
  rw [rho_disks hκ ms, ← k]
  exact (lintegral_map mt mB).symm
end

end CriticalFK.P1969
#print axioms CriticalFK.P1969.cast_disint
#print axioms CriticalFK.P1969.cast_sized
