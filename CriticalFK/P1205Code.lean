import CriticalFK.P1205Defs
import CriticalFK.P1205Lift
import CriticalFK.P209Names
import CriticalFK.P1207Half
import IGBlueprint.Lib.N78_MhgLaw

/-! P1205: the records are observable, and the walls outside a side have a countable code. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1205
open S10 P38 P203 P1065 P1167

theorem window_cg : MeasurableSpace.CountablyGenerated Window := by
  let f : Window → ℕ → Prop := fun V n => (P201.bl n : Set ℂ) ⊆ points V
  have hf : Measurable f := measurable_pi_iff.2 fun n =>
    measurableSet_setOfPred.1 (P201.meas_sub (P201.bl n).isOpen)
  have h : windowSigma = MeasurableSpace.comap f inferInstance := by
    refine le_antisymm ?_ hf.comap_le
    have h0 (n : ℕ) : MeasurableSet[MeasurableSpace.comap f inferInstance]
        {V : Window | (P201.bl n : Set ℂ) ⊆ points V} :=
      ⟨{g | g n}, measurableSet_setOfPred.2 (measurable_pi_apply n), rfl⟩
    exact fun s hs => @P201.meas_win_iff Window (MeasurableSpace.comap f inferInstance) id h0 s hs
  show @MeasurableSpace.CountablyGenerated Window windowSigma
  rw [h]
  exact MeasurableSpace.CountablyGenerated.comap f

/-- A sigma-finite counting measure has a countable code. -/
theorem exists_code {X T : Type} [MeasurableSpace T] [MeasurableSpace.CountablyGenerated T]
    (ν : X → Measure T) {S : ℕ → Set T} (hS : ∀ m, MeasurableSet (S m))
    (hd : Pairwise (Function.onFun Disjoint S)) :
    ∃ (ℬ : MeasurableSpace X) (ν' : X → Measure T), @MeasurableSpace.CountablyGenerated X ℬ ∧
      (∀ ℰ : MeasurableSpace X, Measurable[ℰ] ν → ℬ ≤ ℰ) ∧ Measurable[ℬ] ν' ∧
      ∀ x, (∀ m, ν x (S m) < ∞) → ν x (⋃ m, S m)ᶜ = 0 → ν' x = ν x := by
  obtain ⟨A, hA, hpi, hg⟩ := Lib.N78_Mhg.exists_pi T
  let code : X → (ℕ × ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞) :=
    fun x => (fun p => ν x (A p.2 ∩ S p.1), fun m => ν x (S m))
  let P (m : ℕ) (x : X) : Measure T := if ν x (S m) < ∞ then (ν x).restrict (S m) else 0
  refine ⟨MeasurableSpace.comap code inferInstance, fun x => Measure.sum fun m => P m x,
    MeasurableSpace.CountablyGenerated.comap code, fun ℰ hν => ?_, ?_, fun x h1 h2 => ?_⟩
  · refine Measurable.comap_le (Measurable.prodMk (measurable_pi_iff.2 fun p => ?_)
      (measurable_pi_iff.2 fun m => ?_))
    · exact (Measure.measurable_coe ((hA p.2).inter (hS p.1))).comp hν
    · exact (Measure.measurable_coe (hS m)).comp hν
  · let : MeasurableSpace X := MeasurableSpace.comap code inferInstance
    have hc : Measurable code := comap_measurable code
    have h1 (m n : ℕ) : Measurable fun x => ν x (A n ∩ S m) :=
      (measurable_pi_apply (m, n)).comp hc.fst
    have h2 (m : ℕ) : Measurable fun x => ν x (S m) := (measurable_pi_apply m).comp hc.snd
    have hP (m : ℕ) : Measurable (P m) := by
      have (x : X) : IsFiniteMeasure (P m x) := by
        by_cases h : ν x (S m) < ∞
        · simp only [P, h, ite_true]
          exact ⟨by rw [Measure.restrict_apply_univ]; exact h⟩
        · simp only [P, h, ite_false]
          infer_instance
      have hm : MeasurableSet {x | ν x (S m) < ∞} := measurableSet_lt (h2 m) measurable_const
      refine Measurable.measure_of_isPiSystem hg hpi ?_ ?_
      · rintro _ ⟨n, rfl⟩
        have h4 : Measurable fun x => if ν x (S m) < ∞ then ν x (A n ∩ S m) else 0 :=
          Measurable.ite hm (h1 m n) measurable_const
        convert h4 using 1
        funext x
        by_cases h : ν x (S m) < ∞
        · simp only [P, h, ite_true, Measure.restrict_apply (hA n)]
        · simp only [P, h, ite_false, Measure.coe_zero, Pi.zero_apply]
      · have h4 : Measurable fun x => if ν x (S m) < ∞ then ν x (S m) else 0 :=
          Measurable.ite hm (h2 m) measurable_const
        convert h4 using 1
        funext x
        by_cases h : ν x (S m) < ∞
        · simp only [P, h, ite_true, Measure.restrict_apply_univ]
        · simp only [P, h, ite_false, Measure.coe_zero, Pi.zero_apply]
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp only [Measure.sum_apply _ hE]
    exact Measurable.tsum fun m => (Measure.measurable_coe hE).comp (hP m)
  · have he : (fun m => P m x) = fun m => (ν x).restrict (S m) := by
      funext m
      simp only [P, h1 m, ite_true]
    show Measure.sum (fun m => P m x) = ν x
    rw [he, ← Measure.restrict_iUnion hd hS]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h2)

/-- A finite union of basis balls. -/
def un (s : Finset ℕ) : Window := ⟨⋃ i ∈ s, (P201.bl i : Set ℂ), isOpen_biUnion fun i _ => (P201.bl i).isOpen⟩

theorem trace_sub_iff (V : Window) (Y : S10.Wall) : Y.loop.trace ⊆ onSphere V ↔
    ∃ s : Finset ℕ, (∀ i ∈ s, (P201.bl i : Set ℂ) ⊆ points V) ∧ Y.loop.trace ⊆ onSphere (un s) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (P170.trace_isCompact Y.loop).elim_finite_subcover
      (fun i : {i // (P201.bl i : Set ℂ) ⊆ points V} => onSphere (P201.bl i))
      (fun i => P202.isOpen_onSphere _) fun x hx => by
        obtain ⟨z, hz, rfl⟩ := h hx
        obtain ⟨i, hi, hs⟩ := P201.exists_bl V.isOpen hz
        exact mem_iUnion.2 ⟨⟨i, hs⟩, z, hi, rfl⟩
    refine ⟨t.image Subtype.val, fun i hi => ?_, fun x hx => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
      exact j.2
    · obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.1 (ht hx)
      exact ⟨z, mem_iUnion₂.2 ⟨i, Finset.mem_image_of_mem _ hi, hz⟩, rfl⟩
  · rintro ⟨s, hs, h⟩
    exact h.trans (image_mono (iUnion₂_subset hs))

theorem measurableSet_inOf :
    MeasurableSet {q : Window × S10.Wall | q.2.loop.trace ⊆ onSphere q.1} := by
  have he : {q : Window × S10.Wall | q.2.loop.trace ⊆ onSphere q.1} =
      ⋃ s : Finset ℕ, (⋂ i ∈ s, {V : Window | (P201.bl i : Set ℂ) ⊆ points V}) ×ˢ
        {Y : S10.Wall | Y.loop.trace ⊆ onSphere (un s)} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_iInter]
    exact trace_sub_iff q.1 q.2
  rw [he]
  exact MeasurableSet.iUnion fun s => (Finset.measurableSet_biInter s fun i _ =>
    P201.meas_sub (P201.bl i).isOpen).prod (P209.measurableSet_inside (un s))

theorem measurableSet_out (V : S10.Wall) :
    MeasurableSet {Y : S10.Wall | ¬ Y.loop.trace ⊆ onSphere (inner V)} :=
  (P209.measurableSet_inside (inner V)).compl

theorem measurable_outside :
    Measurable fun q : S10.Wall × WallSystem => outside q.1 (wallCounting q.2) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have he : (fun q : S10.Wall × WallSystem => outside q.1 (wallCounting q.2) E) =
      fun q => ∑' n, if (q.2 n).isSome ∧ selectedWall q.2 n ∈ E ∧
        ¬ (selectedWall q.2 n).loop.trace ⊆ onSphere (inner q.1) then (1 : ℝ≥0∞) else 0 := by
    funext q
    have hs := hE.inter (measurableSet_out q.1)
    rw [outside, Measure.restrict_apply hE, wallCounting, Measure.sum_apply _ hs]
    refine tsum_congr fun n => ?_
    by_cases hn : (q.2 n).isSome
    · simp only [hn, ite_true, true_and, Measure.dirac_apply' _ hs, indicator, mem_inter_iff,
        mem_ofPred_eq, Pi.one_apply]
    · simp only [hn, false_and, ite_false, Measure.coe_zero, Pi.zero_apply, Bool.false_eq_true]
  rw [he]
  refine Measurable.tsum fun n => Measurable.ite ?_ measurable_const measurable_const
  have h1 : Measurable fun q : S10.Wall × WallSystem => selectedWall q.2 n :=
    (P208.measurable_selectedWall n).comp measurable_snd
  exact (measurable_snd (measurableSet_wallSlot n)).inter ((h1 hE).inter
    (((measurable_inner.comp measurable_fst).prodMk h1) measurableSet_inOf).compl)

section Pieces
variable {X : Type} [MeasurableSpace X]

theorem measurable_cutoff {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) {O : X → Window}
    (hO : Measurable O) {L : X → PlaneField} (hL : Measurable L) (φ : PlaneTest) (k : ℕ) :
    Measurable fun x => L x (cutT φ (χ k (O x))) := by
  intro E hE
  have he : (fun x => L x (cutT φ (χ k (O x)))) ⁻¹' E =
      ⋃ f ∈ range (χ k), (O ⁻¹' {D | χ k D = f}) ∩ {x | L x (cutT φ f) ∈ E} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop, mem_range]
    constructor
    · exact fun h => ⟨_, ⟨O x, rfl⟩, rfl, h⟩
    · rintro ⟨f, -, h1, h2⟩
      rwa [h1]
  rw [he]
  exact MeasurableSet.biUnion (hχ.countable k) fun f _ => (hO (hχ.measurable k f)).inter
    (((LQGMetric.measurable_distOn_apply _).comp hL) hE)

theorem measurable_inn {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) {O : X → Window}
    (hO : Measurable O) {L : X → PlaneField} (hL : Measurable L) (φ : PlaneTest) :
    Measurable fun x => inn χ (O x) φ (L x) :=
  measurable_limUnder fun k => measurable_cutoff hχ hO hL φ k

theorem measurable_layerAt (hF : S43.U6_1a) {W : X → S10.Wall} (hW : Measurable W)
    {L : X → PlaneField} (hL : Measurable L) : Measurable (layerAt W L) := by
  have h := (hF.1.2 ⊤).comp ((measurable_inner.comp hW).prodMk
    ((measurable_innerDatum.comp hW).prodMk ((measurable_const (a := 2 * heightGap)).prodMk
      ((measurable_const (a := 2 * heightGap)).prodMk hL))))
  convert h using 1
  funext x
  exact (ite_eq_left (le_top : inner (W x) ≤ ⊤)).symm

theorem measurable_layerInt {V : X → Window} {A : X → Layer} (hV : Measurable V)
    (hA : Measurable A) (φ : PlaneTest) :
    Measurable fun x => ∫ z, layerMean (V x) (A x) z * φ z := by
  have h : Measurable fun p : X × ℂ => layerMean (V p.1) (A p.1) p.2 * φ p.2 :=
    (P201.meas_lm (hV.comp measurable_fst) (hA.comp measurable_fst) measurable_snd).mul
      (φ.continuous.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_areaInt {V : X → Window} (hV : Measurable V) (φ : PlaneTest) :
    Measurable fun x => ∫ z in points (V x), φ z := by
  have h : Measurable fun p : X × ℂ => if p.2 ∈ points (V p.1) then φ p.2 else 0 :=
    Measurable.ite (((hV.comp measurable_fst).prodMk measurable_snd) P201.meas_mem2)
      (φ.continuous.measurable.comp measurable_snd) measurable_const
  convert (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable using 1
  funext x
  exact (integral_indicator (V x).isOpen.measurableSet).symm

end Pieces

end CriticalFK.P1205
