import CriticalFK.P494PairIntegral
import CriticalFK.S48DefsSphere
import CriticalFK.P91Length

/-! P494: the window law of `S48.ExactPairs` with an independent uniform label, seen through both side disks: two independent samples of
`S48.unitLaw`, weighted by their total area. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S04 S08 S48

attribute [local instance] standard_state

/-- Uniform numbers. -/
def unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The law of the nested loops of a disk. -/
def loops : Measure ST3.LoopCollection := (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)
instance : IsProbabilityMeasure loops := by unfold loops; infer_instance

/-- A disk with its label and its loops. -/
def rooted (e : DiskState) (r : ℝ × ST3.LoopCollection) : LoopDisk := ((e, boundaryLabel e.2.2 (-1) r.1), r.2)

theorem measurable_labelAt : Measurable fun p : DiskState × ℝ => boundaryLabel (p.1.2.2 : Measure ℂ) (-1) p.2 :=
  P91.measurable_label.comp (measurable_fst.snd.snd.prodMk (measurable_const.prodMk measurable_snd))

theorem measurable_rooted : Measurable fun p : DiskState × (ℝ × ST3.LoopCollection) => rooted p.1 p.2 :=
  (measurable_fst.prodMk (measurable_labelAt.comp (measurable_fst.prodMk measurable_snd.fst))).prodMk measurable_snd.snd

theorem disk_circle : ∀ᵐ d ∂diskLaw 2 1, CircleLength d.2.2 1 := P101.disk_good P158.l44 (Or.inr rfl) one_pos

theorem len_unif {e : DiskState} (he : CircleLength e.2.2 1) :
    P91.lenOf id measurable_id e = unif.map (boundaryLabel (e.2.2 : Measure ℂ) (-1)) := by
  have h1 : (-1 : ℂ) ∈ boundaryCircle := by simp [boundaryCircle]
  have h := P91.map_label one_pos he h1
  exact h.symm

/-- A kernel which is the image of one fixed law. -/
theorem bind_graph {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (κ : Kernel α β) [IsSFiniteKernel κ] (ν : Measure ℝ)
    [SFinite ν] {g : α × ℝ → β} (hg : Measurable g) (h : ∀ᵐ a ∂μ, κ a = ν.map fun u => g (a, u)) :
    (μ.bind fun a => (κ a).map (Prod.mk a)) = (μ.prod ν).map fun p => (p.1, g p) := by
  have mk : Measurable fun a => (κ a).map (Prod.mk a) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have : (fun a => (κ a).map (Prod.mk a) A) = fun a => κ a (Prod.mk a ⁻¹' A) := by
      funext d; exact Measure.map_apply measurable_prodMk_left hA
    rw [this]; exact Kernel.measurable_kernel_prodMk_left hA
  have mg : Measurable fun p : α × ℝ => (p.1, g p) := measurable_fst.prodMk hg
  ext A hA
  rw [Measure.bind_apply hA mk.aemeasurable, Measure.map_apply mg hA, Measure.prod_apply (mg hA)]
  refine lintegral_congr_ae (h.mono fun a ha => ?_)
  have hA' : MeasurableSet (Prod.mk a ⁻¹' A) := measurable_prodMk_left hA
  have hga : Measurable fun u => g (a, u) := hg.comp measurable_prodMk_left
  simp only
  rw [Measure.map_apply measurable_prodMk_left hA, ha, Measure.map_apply hga hA']
  rfl

theorem measurable_graph : Measurable fun p : DiskState × ℝ => (p.1, boundaryLabel (p.1.2.2 : Measure ℂ) (-1) p.2) :=
  measurable_fst.prodMk measurable_labelAt

/-- The root is a uniform label. -/
theorem root_law : sampledRootLaw 2 1 = ((diskLaw 2 1).prod unif).map fun p => (p.1, boundaryLabel (p.1.2.2 : Measure ℂ) (-1) p.2) := by
  rw [P91.sampled_eq]
  exact bind_graph (diskLaw 2 1) (P91.lenOf id measurable_id) unif measurable_labelAt (disk_circle.mono fun e he => len_unif he)

/-- The unit disk of `S48` in terms of a uniform label. -/
theorem unit_integral {H : LoopDisk → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂unitLaw = ∫⁻ e, ∫⁻ r, H (rooted e r) ∂unif.prod loops ∂diskLaw 2 1 := by
  have mg := measurable_graph
  have h0 : unitLaw = (sampledRootLaw 2 1).prod loops := rfl
  have mI : Measurable fun x : S05.D => ∫⁻ Γ, H (x, Γ) ∂loops := Measurable.lintegral_prod_right' hH
  have mI2 : Measurable fun p : DiskState × ℝ => ∫⁻ Γ, H ((p.1, boundaryLabel (p.1.2.2 : Measure ℂ) (-1) p.2), Γ) ∂loops := mI.comp mg
  rw [h0, lintegral_prod _ hH.aemeasurable, root_law, lintegral_map mI mg, lintegral_prod _ mI2.aemeasurable]
  refine lintegral_congr fun e => ?_
  have mR : Measurable fun r : ℝ × ST3.LoopCollection => H (rooted e r) := hH.comp (measurable_rooted.comp measurable_prodMk_left)
  rw [lintegral_prod _ mR.aemeasurable]
  rfl

/-- A shift by a fixed number and a uniform phase, for a function of period 1. -/
theorem phase_shift {g : ℝ → ℝ≥0∞} (hg : ∀ x, g (Int.fract x) = g x) (u : ℝ) :
    ∫⁻ φ, g (φ - u) ∂phaseLaw = ∫⁻ x, g x ∂unif := by
  have hp : ∀ (z : AddSubgroup.zmultiples (1 : ℝ)) (x : ℝ), g (z +ᵥ x) = g x := by
    rintro ⟨_, m, rfl⟩ x
    have : ((⟨m • (1 : ℝ), ⟨m, rfl⟩⟩ : AddSubgroup.zmultiples (1 : ℝ)) +ᵥ x) = x + m := by
      change m • (1 : ℝ) + x = x + m
      rw [zsmul_eq_mul, mul_one, add_comm]
    rw [← hg, ← hg x]
    refine congrArg g ?_
    refine Eq.trans (congrArg Int.fract this) (Int.fract_add_intCast x m)
  have h1 : ∫⁻ φ, g (φ - u) ∂phaseLaw = ∫⁻ φ in Ioc (0 : ℝ) 1, g (φ - u) := by
    rw [phaseLaw, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h2 : ∫⁻ φ in Ioc (0 : ℝ) 1, g (φ - u) = ∫⁻ x in Ioc (-u) (-u + 1), g x := by
    have hm : MeasurePreserving (fun φ : ℝ => φ - u) volume volume := measurePreserving_sub_right volume u
    have he : MeasurableEmbedding (fun φ : ℝ => φ - u) := (MeasurableEquiv.subRight u).measurableEmbedding
    have e : (fun φ : ℝ => φ - u) ⁻¹' Ioc (-u) (-u + 1) = Ioc 0 1 := by
      ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hm.setLIntegral_comp_preimage_emb he g (Ioc (-u) (-u + 1)), e]
  have h3 := (isAddFundamentalDomain_Ioc one_pos (-u)).setLIntegral_eq (isAddFundamentalDomain_Ioc one_pos 0) g hp
  rw [h1, h2, h3, zero_add, unif, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

theorem pi_bool {α : Type} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Bool => ν).map (fun Γ => (Γ false, Γ true)) = ν.prod ν := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  have m : Measurable fun Γ : Bool → α => (Γ false, Γ true) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  rw [Measure.map_apply m (hs.prod ht)]
  have e : (fun Γ : Bool → α => (Γ false, Γ true)) ⁻¹' (s ×ˢ t) = univ.pi fun b : Bool => if b then t else s := by
    ext Γ
    simp only [mem_preimage, mem_prod, mem_univ_pi, Bool.forall_bool, Bool.false_eq_true, ite_false, ite_true]
  rw [e, Measure.pi_pi, Fintype.prod_bool]
  simp [mul_comm]

/-- Scale and first volume of a pair of unit disks, with both disks. -/
abbrev Seen := (ℝ × ℝ) × (LoopDisk × LoopDisk)

/-- The scale at which two disks have total area 1. -/
def scaleOf (y : LoopDisk × LoopDisk) : ℝ := 1 / Real.sqrt (y.1.totalArea + y.2.totalArea)

def place (y : LoopDisk × LoopDisk) : Seen := ((scaleOf y, scaleOf y ^ 2 * y.1.totalArea), y)

/-- **The limit law.** -/
def limitLaw (J : Set ℝ) : Measure Seen :=
  ((unitLaw.prod unitLaw).withDensity fun y => weight J (y.1.totalArea + y.2.totalArea)).map place

/-- What is seen of a pair with the label `u`. -/
def view (q : PairSample × ℝ) : Seen := (q.1.1.1, (sideDisk q.1 false q.2, sideDisk q.1 true (q.1.1.2.2 - q.2)))

theorem measurable_totalArea : Measurable LoopDisk.totalArea := P170.measurable_diskArea.comp measurable_fst.fst

theorem measurable_scaleOf : Measurable scaleOf :=
  (by fun_prop : Measurable fun x : ℝ => 1 / Real.sqrt x).comp
    ((measurable_totalArea.comp measurable_fst).add (measurable_totalArea.comp measurable_snd))

theorem measurable_place : Measurable place :=
  (measurable_scaleOf.prodMk ((measurable_scaleOf.pow_const 2).mul (measurable_totalArea.comp measurable_fst))).prodMk measurable_id

theorem measurable_view : Measurable view := by
  have ms : Measurable fun q : PairSample × ℝ => (q.1.1.1.1 ^ 2)⁻¹ := (measurable_fst.fst.fst.fst.pow_const 2).inv
  have m0 : Measurable fun q : PairSample × ℝ => pairDisk q.1 false := measurable_fst.fst.snd.fst.fst
  have m1 : Measurable fun q : PairSample × ℝ => pairDisk q.1 true := measurable_fst.fst.snd.fst.snd
  have l0 : Measurable fun q : PairSample × ℝ => q.1.2 false := (measurable_pi_apply false).comp measurable_fst.snd
  have l1 : Measurable fun q : PairSample × ℝ => q.1.2 true := (measurable_pi_apply true).comp measurable_fst.snd
  have mφ : Measurable fun q : PairSample × ℝ => q.1.1.2.2 - q.2 := measurable_fst.fst.snd.snd.sub measurable_snd
  exact measurable_fst.fst.fst.prodMk
    ((((measurable_scaleDisk.comp (ms.prodMk m0)).prodMk (measurable_labelAt.comp (m0.prodMk measurable_snd))).prodMk l0).prodMk
      (((measurable_scaleDisk.comp (ms.prodMk m1)).prodMk (measurable_labelAt.comp (m1.prodMk mφ))).prodMk l1))

end CriticalFK.P494
