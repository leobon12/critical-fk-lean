import CriticalFK.P615Plan
import CriticalFK.P1003Condition
import CriticalFK.P1003Transport

/-! P1052: the record `dat` of everything outside one disk, as a measurable function, and the law of the disk given this record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1052
open S49 ST3 P467 P610 S44
open P615 (Dat dat tot)

theorem measurable_tot : Measurable tot := P888.measurable_total

/-- A Borel version of `dat`. -/
def datV (s : Side) (σ : List ℕ) (x : Duo) : Dat :=
  (tot x.1, fun i => off s σ i x, (mc s σ x).elim 0 fun v => S41.sideLens 2 v.2.1)

theorem measurable_datV (s : Side) (σ : List ℕ) : Measurable (datV s σ) := by
  have m3 : Measurable fun x => (mc s σ x).elim (0 : ℝ × ℝ) fun v => S41.sideLens 2 v.2.1 :=
    (S04J0.measurable_elim 0 (measurable_sl.comp measurable_snd.fst)).comp (measurable_mc s σ)
  exact (measurable_tot.comp measurable_fst).prodMk
    ((measurable_pi_iff.2 fun i => measurable_off s σ i).prodMk m3)

theorem datV_ae (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    ∀ᵐ x ∂duoLaw, datV s σ x = dat s σ x := by
  filter_upwards [tree_ok c1 c2, ae_all_iff.2 (root_ok c1)] with x ht hr
  refine Prod.ext rfl (Prod.ext (funext fun i => (off_eq ht hr s σ i).symm) ?_)
  change (mc s σ x).elim 0 _ = (cell s x σ).elim 0 _
  rw [← cell_mc ht s hσ]
  cases cell s x σ <;> rfl

theorem occupied (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    NullMeasurableSet {x | (cell s x σ).isSome} duoLaw := by
  have m : MeasurableSet {x | mc s σ x = none} := measurableSet_eq_fun (measurable_mc s σ) measurable_const
  refine m.compl.nullMeasurableSet.congr ?_
  filter_upwards [tree_ok c1 c2] with x ht
  apply propext
  change ¬ (mc s σ x = none) ↔ (cell s x σ).isSome = true
  rw [← cell_mc ht s hσ]
  cases cell s x σ <;> simp

/-- The disk given the data of `P610.End`, for tests of both together. -/
theorem end_joint {s : Side} {σ : List ℕ} (b : End duoLaw s σ) {F : b.D × Option Duo → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ x, F (b.data x, (mc s σ x).map Prod.snd) ∂duoLaw =
      ∫⁻ x, ∫⁻ y, F (b.data x, y) ∂ko 2 (S41.heights (cellValue s σ.length) (cellValue s σ.length)) (b.lp (b.data x)) ∂duoLaw := by
  obtain ⟨w, mw, hw, hf⟩ := exists_w
  let W : b.D → ℝ≥0∞ := fun d => wl w (b.root d)
  have mW : Measurable W := (measurable_wl mw).comp b.mroot
  have eW : ∀ x, W (b.data x) = w (S41.sideLens 2 x.1) := fun x => by
    change wl w (b.root (b.data x)) = _
    rw [b.eroot, wl_DD]
  let μ := duoLaw.withDensity fun x => W (b.data x)
  have : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    simpa only [eW] using hf.ne
  let κ : Unit → b.D → Measure (Option Duo) := fun _ d =>
    ko 2 (S41.heights (cellValue s σ.length) (cellValue s σ.length)) (b.lp d)
  have mκ : ∀ i, Measurable (κ i) := fun _ => (measurable_ko _ _).comp b.mlp
  have mR : ∀ i : Unit, Measurable (fun x => (mc s σ x).map Prod.snd) :=
    fun _ => (measurable_omap measurable_snd).comp (measurable_mc s σ)
  have h : CI μ b.data (fun _ : Unit => fun x => (mc s σ x).map Prod.snd) κ := CI.weight mW b.mdata mR mκ b.ci
  let G : b.D × Option Duo → ℝ≥0∞ := fun p => (W p.1)⁻¹ * F p
  have mG : Measurable G := (mW.comp measurable_fst).inv.mul mF
  have hp : ∀ d, IsProbabilityMeasure (κ () d) := fun d => by
    change IsProbabilityMeasure (ko 2 _ _)
    infer_instance
  have e := P1003.finite_joint (μ := μ) b.mdata mR mκ h () mG
  let K : Kernel b.D (Option Duo) := ⟨κ (), mκ ()⟩
  have : IsMarkovKernel K := ⟨hp⟩
  have mI : Measurable (fun d => ∫⁻ y, G (d, y) ∂κ () d) := Measurable.lintegral_kernel_prod_right' (κ := K) mG
  have e1 := wd (μ := duoLaw) (w := fun x => W (b.data x)) (f := fun x => G (b.data x, (mc s σ x).map Prod.snd))
    (mW.comp b.mdata) (mG.comp (b.mdata.prodMk (mR ())))
  have e2 := wd (μ := duoLaw) (w := fun x => W (b.data x)) (f := fun x => ∫⁻ y, G (b.data x, y) ∂κ () (b.data x))
    (mW.comp b.mdata) (mI.comp b.mdata)
  have e' := e1.symm.trans (e.trans e2)
  have cancel (x : Duo) (a : ℝ≥0∞) : W (b.data x) * ((W (b.data x))⁻¹ * a) = a := by
    rw [← mul_assoc, eW, ENNReal.mul_inv_cancel (hw _).1 (hw _).2, one_mul]
  calc
    _ = ∫⁻ x, W (b.data x) * G (b.data x, (mc s σ x).map Prod.snd) ∂duoLaw :=
      lintegral_congr fun x => (cancel x _).symm
    _ = _ := e'.trans (lintegral_congr fun x => by
      change W (b.data x) * (∫⁻ y, (W (b.data x))⁻¹ * F (b.data x, y) ∂κ () (b.data x)) = _
      rw [lintegral_const_mul (μ := κ () (b.data x)) (f := fun y => F (b.data x, y)) (W (b.data x))⁻¹
        (mF.comp (measurable_const.prodMk measurable_id)), cancel])

/-- `datV` as a function of the data. -/
theorem data_dat {s : Side} {σ : List ℕ} (b : End duoLaw s σ) : ∃ g : b.D → Dat, Measurable g ∧ ∀ x, g (b.data x) = datV s σ x := by
  refine ⟨fun d => (P1003.totalData (b.root d), fun i => b.read i d, (b.lp d).elim 0 Prod.snd), ?_, fun x => ?_⟩
  · exact (P1003.measurable_totalData.comp b.mroot).prodMk ((measurable_pi_iff.2 b.mread).prodMk
      ((S04J0.measurable_elim 0 measurable_snd).comp b.mlp))
  · refine Prod.ext ?_ (Prod.ext (funext fun i => b.eread x i) ?_)
    · change P1003.totalData (b.root (b.data x)) = _
      rw [b.eroot, P1003.totalData_DD]
      rfl
    · change (b.lp (b.data x)).elim 0 Prod.snd = (mc s σ x).elim 0 _
      rw [b.elp]
      cases mc s σ x <;> rfl

/-- **The disk given `dat`**, without mark. -/
theorem conditional (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) {Ψ : Dat × Duo → ℝ≥0∞} (mΨ : Measurable Ψ) :
    ∫⁻ x, (mc s σ x).elim 0 (fun z => Ψ (datV s σ x, z.2)) ∂duoLaw =
      ∫⁻ x, (mc s σ x).elim 0 (fun z => ∫⁻ y, Ψ (datV s σ x, y)
        ∂kd 2 (S41.heights (cellValue s σ.length) (cellValue s σ.length)) (S41.sideLens 2 z.2.1)) ∂duoLaw := by
  obtain ⟨b⟩ := end_exists c1 c2 s hσ
  obtain ⟨g, mg, eg⟩ := data_dat b
  let F : b.D × Option Duo → ℝ≥0∞ := fun p => p.2.elim 0 fun y => Ψ (g p.1, y)
  have mF : Measurable F := meas_elim (o := Prod.snd) (c := fun _ => 0) (f := fun p => Ψ (g p.2.1, p.1))
    measurable_snd measurable_const (mΨ.comp ((mg.comp measurable_snd.fst).prodMk measurable_fst))
  calc
    _ = ∫⁻ x, F (b.data x, (mc s σ x).map Prod.snd) ∂duoLaw := by
      apply lintegral_congr
      intro x
      simp only [F, eg]
      cases mc s σ x <;> rfl
    _ = _ := (end_joint b mF).trans (lintegral_congr fun x => by
      have mf : Measurable (fun y => F (b.data x, y)) := mF.comp (measurable_const.prodMk measurable_id)
      rw [b.elp]
      cases he : mc s σ x with
      | none => rw [Option.map_none, ko_none _ _ mf]; rfl
      | some z =>
        rw [Option.map_some, ko_some _ _ mf]
        simp only [F, Option.elim_some, eg])

end CriticalFK.P1052
#print axioms CriticalFK.P1052.conditional
