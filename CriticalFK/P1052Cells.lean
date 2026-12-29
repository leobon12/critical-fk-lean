import CriticalFK.P1052Data

/-! P1052: the disk around the mark is a fresh core of its perimeter, given `dat`. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1052
open S49 ST3 P467 P610 S44
open P615 (Dat dat tot)

/-- Change of chart for the mark, with the record `datV` as a parameter (as `P1003.transport`). -/
theorem transport (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) {Ψ : Dat × MDuo → ℝ≥0∞} (mΨ : Measurable Ψ) :
    ∫⁻ p in At s σ, Ψ (datV s σ p.1, content s σ p) ∂markedLaw =
      ∫⁻ x, (mc s σ x).elim 0 (fun z => areaMean (fun p => Ψ (datV s σ x, p)) (Reader.level s σ.length z.2)) ∂duoLaw := by
  obtain ⟨B, mB, aB, A, mA, f, mf, eA, ef⟩ := cell_borel c1 c2 s hσ
  have mH : Measurable (A.indicator (fun p => Ψ (datV s σ p.1, f p))) :=
    (mΨ.comp (((measurable_datV s σ).comp measurable_fst).prodMk mf)).indicator mA
  have hAt := (free_measurable c1 c2 s hσ).1
  rw [← lintegral_indicator₀ hAt]
  have ee : ∫⁻ p, (At s σ).indicator (fun p => Ψ (datV s σ p.1, content s σ p)) p ∂markedLaw =
      ∫⁻ p, A.indicator (fun p => Ψ (datV s σ p.1, f p)) p ∂markedLaw := by
    apply lintegral_congr_ae
    filter_upwards [marked_fst_ae aB] with p hp
    by_cases ha : p ∈ At s σ
    · rw [indicator_of_mem ha, indicator_of_mem ((eA p.1 hp p.2).1 ha), ef p.1 hp p.2 ha]
    · rw [indicator_of_notMem ha, indicator_of_notMem (fun hv => ha ((eA p.1 hp p.2).2 hv))]
  rw [ee, marked_integral mH]
  apply lintegral_congr_ae
  filter_upwards [aB, tree_ok c1 c2, duo_good] with x hx ht hg
  have ei : ∫⁻ u, A.indicator (fun p => Ψ (datV s σ p.1, f p)) (x, u) ∂S41.area 2 x.1 =
      ∫⁻ u in {u : ℂ | (x, u) ∈ At s σ}, Ψ (datV s σ x, content s σ (x, u)) ∂S41.area 2 x.1 := by
    rw [← lintegral_indicator (atFiber_measurable s σ x)]
    apply lintegral_congr
    intro u
    by_cases ha : (x, u) ∈ At s σ
    · rw [indicator_of_mem ((eA x hx u).1 ha), indicator_of_mem (show u ∈ {u : ℂ | (x, u) ∈ At s σ} from ha), ef x hx u ha]
    · rw [indicator_of_notMem (fun hv => ha ((eA x hx u).2 hv)), indicator_of_notMem (show u ∉ {u : ℂ | (x, u) ∈ At s σ} from ha)]
  rw [ei]
  cases hv : cell s x σ with
  | none =>
    have em : mc s σ x = none := by rw [← cell_mc ht s hσ, hv]; rfl
    have ha : {u : ℂ | (x, u) ∈ At s σ} = ∅ := by simp [S49.At, hv]
    simp only [ha, Measure.restrict_empty, lintegral_zero_measure, em, Option.elim_none]
  | some z =>
    have em : mc s σ x = some (nd z) := by rw [← cell_mc ht s hσ, hv]; rfl
    rw [em]
    exact cell_mark_integral (g := fun p => Ψ (datV s σ x, p)) hg hv (mΨ.comp (measurable_const.prodMk measurable_id))

/-- **The cell law with `dat`**, for a Borel version `V` of the view. -/
theorem cells (c1 : S41.C1) (c2 : S41.C2) {V : MDuo → Core} (mV : Measurable V) (hV : P888.KernelLaw V)
    (s : Side) {σ : List ℕ} (hσ : σ ≠ []) {Φ : Dat × Core → ℝ≥0∞} (mΦ : Measurable Φ) :
    ∫⁻ p in At s σ, Φ (dat s σ p.1, V (content s σ p)) ∂markedLaw =
      ∫⁻ x, (cell s x σ).elim 0 (fun v => ∫⁻ y, Φ (dat s σ x, y) ∂coreLaw (tot v.duo.1)) ∂duoLaw := by
  let Ψ : Dat × MDuo → ℝ≥0∞ := fun p => Φ (p.1, V p.2)
  have mΨ : Measurable Ψ := mΦ.comp (measurable_fst.prodMk (mV.comp measurable_snd))
  let J : Dat × Duo → ℝ≥0∞ := fun p => areaMean (fun z => Ψ (p.1, z)) (zeroLevel (cellValue s σ.length) p.2)
  have mJ : Measurable J := by
    let K : Kernel (Dat × Duo) ℂ := areaKernel.comap Prod.snd measurable_snd
    have m : Measurable (fun p : (Dat × Duo) × ℂ => Ψ (p.1.1, (p.1.2, p.2))) :=
      mΨ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have mi := Measurable.lintegral_kernel_prod_right' (κ := K) m
    exact mi.comp (measurable_fst.prodMk ((measurable_zeroLevel _).comp measurable_snd))
  have e0 : ∫⁻ p in At s σ, Φ (dat s σ p.1, V (content s σ p)) ∂markedLaw =
      ∫⁻ p in At s σ, Ψ (datV s σ p.1, content s σ p) ∂markedLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (marked_fst_ae (datV_ae c1 c2 s hσ))] with p hp
    change _ = Φ (datV s σ p.1, _)
    rw [hp]
  rw [e0, transport c1 c2 s hσ mΨ]
  change (∫⁻ x, (mc s σ x).elim 0 (fun z => J (datV s σ x, z.2)) ∂duoLaw) = _
  rw [conditional c1 c2 s hσ mJ]
  apply lintegral_congr_ae
  filter_upwards [cell_lengths_transfer c1 c2 s hσ (hV (cellValue s σ.length)), tree_ok c1 c2, datV_ae c1 c2 s hσ] with x hx ht hd
  rw [← cell_mc ht s hσ, hd]
  cases he : cell s x σ with
  | none => rfl
  | some z =>
    change (∫⁻ y, areaMean (fun p => Φ (dat s σ x, V p)) (zeroLevel (cellValue s σ.length) y)
      ∂kd 2 (S41.heights (cellValue s σ.length) (cellValue s σ.length)) (S41.sideLens 2 z.duo.1)) = _
    exact hx (nd z) (by rw [← cell_mc ht s hσ, he]; rfl) (fun y => Φ (dat s σ x, y)) (mΦ.comp (measurable_const.prodMk measurable_id))

end CriticalFK.P1052
#print axioms CriticalFK.P1052.cells
