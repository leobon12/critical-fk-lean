import CriticalFK.P209Law
import CriticalFK.P209Index

/-! P209: sets of physical walls of finite mass, blind to the root. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

theorem Fits.same {W W' : Wall} (hs : SameWall W W') (hW' : W'.Valid) {Q : Measure PlaneField} (h : Fits W Q) :
    Fits W' Q := by
  refine ⟨hW', h.prob, fun φ ψ a b => ?_, h.reg, by rw [← hs.1]; exact h.small⟩
  have e : ∀ s, sideWindow W s = sideWindow W' s := fun s => by unfold sideWindow; rw [P208.sameWall_side hs]
  rw [← e] at a b
  rw [h.law φ ψ a b]
  unfold duo
  rw [e, e, P208.sameWall_datum hs, P208.sameWall_datum hs]

theorem ae_map_aem {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) {R : Y → Prop}
    (h : ∀ᵐ x ∂μ, R (f x)) : ∀ᵐ y ∂μ.map f, R y := by
  rw [Measure.map_congr hf.ae_eq_mk]
  refine ae_map_of hf.measurable_mk ?_
  filter_upwards [h, hf.ae_eq_mk] with x h1 h2
  rwa [← h2]

/-- Almost every wall fits the conditional law. -/
theorem ae_fits (ha : U6_1a) (hb : U6_1b) (p : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) [IsFiniteMeasure (jl p E)] :
    ∀ᵐ W ∂(jl p E).fst, Fits W (lk p E W) := by
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 := U6_1c_loops_of ha hb p
  have h2 : ∀ᵐ y ∂jl p E, NegativeRegularity y.2 := ae_map_aem (aem_pair hb p).restrict
    (ae_restrict_of_ae (h1.mono fun _ h => h.1))
  have h3 : ∀ᵐ W ∂(jl p E).fst, SmallCarpet ⊤ (pt ⁻¹' W.loop.trace) := by
    rw [jl_fst hb]
    exact ae_map_of measurable_snd (ae_restrict_of_ae (h1.mono fun _ h => h.2))
  rw [← lk_joint p E] at h2
  filter_upwards [Measure.ae_ae_of_ae_compProd h2, h3, pair_law hb p hE hfin, ae_fst_valid hb p E] with W a b c d
  exact ⟨d, inferInstance, c, a, b⟩

/-- The fields one of whose first `K + 1` walls is `z`. -/
def Early (p : Bool) (K : ℕ) : Set (AuxiliaryField × Wall) :=
  {x | ∃ n ≤ K, (x.1, n) ∈ On p ∧ canon (wl p (x.1, n)) = x.2}

theorem measurableSet_early (hh : U6_1h) (p : Bool) (K : ℕ) : MeasurableSet (Early p K) := by
  have := P206.wall_standardBorel
  have e : Early p K = ⋃ n ≤ K, {x : AuxiliaryField × Wall | (x.1, n) ∈ On p ∧ canon (wl p (x.1, n)) = x.2} := by
    ext x; simp only [Early, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [e]
  refine MeasurableSet.biUnion (to_countable _) fun n _ => ?_
  have h1 : Measurable fun x : AuxiliaryField × Wall => (x.1, n) := measurable_fst.prodMk measurable_const
  exact (h1 (measurableSet_on hh p)).inter
    (measurableSet_eq_fun (measurable_canon.comp ((measurable_wl hh p).comp h1)) measurable_snd)

/-- The fields with a lift one of whose first walls is `W`. -/
def EarlyAt (p : Bool) (K : ℕ) (W : Wall) : Set PlaneField := {h | (reduceField commonPeriod h, canon W) ∈ Early p K}

/-- The walls which are found early with conditional probability one half. -/
def Dn (p : Bool) (K : ℕ) : Set Wall := {W | ∃ Q, Fits W Q ∧ 2⁻¹ ≤ Q (EarlyAt p K W)}

theorem dn_same {p : Bool} {K : ℕ} {W V : Wall} (hs : SameWall W V) (hV : V.Valid) (h : W ∈ Dn p K) : V ∈ Dn p K := by
  obtain ⟨Q, h1, h2⟩ := h
  exact ⟨Q, h1.same hs hV, by unfold EarlyAt at h2 ⊢; rwa [← canon_eq hs]⟩

theorem dn_mono {p : Bool} {K L : ℕ} (hKL : K ≤ L) : Dn p K ⊆ Dn p L := fun _ ⟨Q, h1, h2⟩ =>
  ⟨Q, h1, h2.trans (measure_mono fun _ ⟨n, a, b⟩ => ⟨n, a.trans hKL, b⟩)⟩

section
variable (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (p : Bool)

theorem measurableSet_joint (hh : U6_1h) (K : ℕ) : MeasurableSet {y : Wall × PlaneField | y.2 ∈ EarlyAt p K y.1} :=
  (((Lib.N22_1Fin.measurable_reduceField commonPeriod).comp measurable_snd).prodMk
    (measurable_canon.comp measurable_fst)) (measurableSet_early hh p K)

/-- On a set of finite mass. -/
theorem dn_ae (ha : U6_1a) (hb : U6_1b) (p : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) [IsFiniteMeasure (jl p E)] (K : ℕ) :
    ∀ᵐ W ∂(jl p E).fst, (W ∈ Dn p K ↔ 2⁻¹ ≤ lk p E W (EarlyAt p K W)) := by
  filter_upwards [ae_fits ha hb p hE hfin] with W hW
  refine ⟨fun ⟨Q, h1, h2⟩ => ?_, fun h => ⟨_, hW, h⟩⟩
  rwa [fits_unique ⟨rfl, rfl, rfl⟩ hW h1]

include hh in
theorem measurable_half {E : Set Wall} [IsFiniteMeasure (jl p E)] (K : ℕ) :
    Measurable fun W => lk p E W (EarlyAt p K W) :=
  Kernel.measurable_kernel_prodMk_left (measurableSet_joint p hh K)

theorem ae_of_fst (hb : U6_1b) {p : Bool} {E : Set Wall} {R : Wall → Prop} (h : ∀ᵐ W ∂(jl p E).fst, R W) :
    ∀ᵐ x ∂(cam p).restrict (Prod.snd ⁻¹' E), R x.2 := by
  rw [jl_fst hb] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

include ha hb hh

theorem dn_cover : ∀ᵐ x ∂cam p, ∃ K, x.2 ∈ Dn p K := by
  refine ae_cam_of hb p fun E hE hfin => ?_
  have := jl_finite hfin
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : ∀ᵐ y ∂jl p E, ∃ K, y.2 ∈ EarlyAt p K y.1 := by
    refine ae_map_aem (aem_pair hb p).restrict (ae_restrict_of_ae ?_)
    filter_upwards [P208.wallCampbell_matches_of hh p, (hb p).1.2.2.2.2.2.2.1] with x ⟨W, hW, hs⟩ hl
    obtain ⟨n, hn, rfl⟩ := occurs_iff.1 hW
    refine ⟨n, n, le_rfl, ?_⟩
    rw [(hl.1 : reduceField commonPeriod (liftAtWall x.1.1 x.2) = x.1.1)]
    exact ⟨hn, (canon_eq hs).symm⟩
  rw [← lk_joint p E] at h1
  refine ae_of_fst hb (R := fun W => ∃ K, W ∈ Dn p K) ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, ae_all_iff.2 fun K => dn_ae ha hb p hE hfin K] with W h2 h3
  have hmono : Monotone fun K => EarlyAt p K W := fun K L hKL h ⟨n, a, b⟩ => ⟨n, a.trans hKL, b⟩
  have h4 : Tendsto (fun K => lk p E W (EarlyAt p K W)) atTop (𝓝 (lk p E W (⋃ K, EarlyAt p K W))) :=
    tendsto_measure_iUnion_atTop hmono
  have h5 : lk p E W (⋃ K, EarlyAt p K W) = 1 := by
    rw [← measure_univ (μ := lk p E W)]
    refine measure_congr (eventuallyEqSet_iff.2 (h2.mono fun h hh => ?_))
    simp only [mem_iUnion, mem_univ, iff_true]; exact hh
  rw [h5] at h4
  obtain ⟨K, hK⟩ := (h4.eventually (lt_mem_nhds ENNReal.one_half_lt_one)).exists
  exact ⟨K, (h3 K).2 hK.le⟩

theorem dn_null (K : ℕ) : NullMeasurableSet (Prod.snd ⁻¹' Dn p K) (cam p) := by
  have hs : SigmaFinite ((cam p).map Prod.snd) := (hb p).1.2.2.2.2.2.2.2.2.2
  have hu : ⋃ k, (Prod.snd ⁻¹' spanningSets ((cam p).map Prod.snd) k : Set PalmSample) = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  have h : ∀ k, NullMeasurableSet (Prod.snd ⁻¹' Dn p K ∩ Prod.snd ⁻¹' spanningSets ((cam p).map Prod.snd) k) (cam p) := by
    intro k
    have hE := measurableSet_spanningSets ((cam p).map Prod.snd) k
    have hfin : cam p (Prod.snd ⁻¹' spanningSets ((cam p).map Prod.snd) k) < ∞ := by
      rw [← Measure.map_apply measurable_snd hE]; exact measure_spanningSets_lt_top _ k
    have := jl_finite hfin
    have h1 := (ae_restrict_iff' (measurable_snd hE)).1 (ae_of_fst hb (dn_ae ha hb p hE hfin K))
    have h2 : MeasurableSet {W : Wall | 2⁻¹ ≤ lk p (spanningSets ((cam p).map Prod.snd) k) W (EarlyAt p K W)} :=
      measurableSet_le measurable_const (measurable_half hh p K)
    refine NullMeasurableSet.congr ((measurable_snd h2).inter (measurable_snd hE)).nullMeasurableSet
      (eventuallyEqSet_iff.2 ?_)
    filter_upwards [h1] with x hx
    exact ⟨fun a => ⟨(hx a.2).2 a.1, a.2⟩, fun a => ⟨(hx a.2).1 a.1, a.2⟩⟩
  rw [← inter_univ (Prod.snd ⁻¹' Dn p K), ← hu, inter_iUnion]
  exact NullMeasurableSet.iUnion h

omit ha in
theorem early_mass (K : ℕ) : cam p {x | (x.1.1, canon x.2) ∈ Early p K} ≤ K + 1 := by
  have hA := measurableSet_early hh p K
  have m1 : Measurable fun x : PalmSample => (x.1.1, x.2) := measurable_fst.fst.prodMk measurable_snd
  have m2 : Measurable fun x : AuxiliaryField × ℕ => (x.1, wl p x) := measurable_fst.prodMk (measurable_wl hh p)
  have e := congrArg (fun μ => μ (Early p K)) (count_same hb hh p)
  simp only [Measure.map_apply measurable_cod hA, Measure.map_apply m1 (measurable_cod hA),
    Measure.map_apply m2 (measurable_cod hA)] at e
  refine (e.le : cam p {x | (x.1.1, canon x.2) ∈ Early p K} ≤ _).trans ?_
  have h1 : ∀ᵐ x ∂ct.restrict (On p), (x.1, canon (wl p x)) ∈ Early p K → x.2 ≤ K := by
    refine (ae_restrict_iff' (measurableSet_on hh p)).2 (ae_ct.2 ?_)
    filter_upwards [(hh p).1.2.2] with J hJ n hn ⟨m, hm, hm1, hm2⟩
    have e : (canon (wl p (J, m))).loop = (canon (wl p (J, n))).loop := by
      have h := congrArg Wall.loop hm2; exact h
    have h3 : m = n := hJ.2.1 _ _ _ _ (on_occurs hm1) (on_occurs hn) e
    show n ≤ K
    rw [← h3]; exact hm
  refine (measure_mono_ae (t := {x | x.2 ≤ K}) ?_).trans ((Measure.restrict_apply_le _ _).trans ?_)
  · filter_upwards [h1] with x hx h using hx h
  unfold ct
  have hm : MeasurableSet {x : AuxiliaryField × ℕ | x.2 ≤ K} := measurable_snd (measurableSet_Iic (a := K))
  have := (inferInstance : IsProbabilityMeasure auxiliaryLaw)
  rw [Measure.sum_apply _ hm]
  have h2 : ∀ n : ℕ, auxiliaryLaw.map (fun J => (J, n)) {x : AuxiliaryField × ℕ | x.2 ≤ K} = if n ≤ K then 1 else 0 := by
    intro n
    rw [Measure.map_apply (emb n).measurable hm]
    by_cases h : n ≤ K <;> simp [h]
  simp only [h2]
  rw [tsum_eq_sum (s := Finset.range (K + 1)) fun n hn => ite_eq_right (by simpa using hn)]
  rw [Finset.sum_congr rfl fun n hn => ite_eq_left (by simpa [Nat.lt_succ_iff] using hn)]
  simp

theorem dn_mass (K : ℕ) : cam p (Prod.snd ⁻¹' Dn p K) ≤ 2 * (K + 1) := by
  have hs : SigmaFinite ((cam p).map Prod.snd) := (hb p).1.2.2.2.2.2.2.2.2.2
  have hu : ⋃ k, (Prod.snd ⁻¹' spanningSets ((cam p).map Prod.snd) k : Set PalmSample) = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  have hmono : Monotone fun k => (Prod.snd ⁻¹' Dn p K ∩ Prod.snd ⁻¹' spanningSets ((cam p).map Prod.snd) k : Set PalmSample) :=
    fun a b hab => inter_subset_inter_right _ (preimage_mono (monotone_spanningSets _ hab))
  rw [← inter_univ (Prod.snd ⁻¹' Dn p K), ← hu, inter_iUnion, hmono.measure_iUnion]
  refine iSup_le fun k => ?_
  set E := spanningSets ((cam p).map Prod.snd) k with hEdef
  have hE : MeasurableSet E := measurableSet_spanningSets _ k
  have hfin : cam p (Prod.snd ⁻¹' E) < ∞ := by
    rw [← Measure.map_apply measurable_snd hE]; exact measure_spanningSets_lt_top _ k
  have := jl_finite hfin
  let D' : Set Wall := {W | 2⁻¹ ≤ lk p E W (EarlyAt p K W)}
  have hD' : MeasurableSet D' := measurableSet_le measurable_const (measurable_half hh p K)
  have h1 := (ae_restrict_iff' (measurable_snd hE)).1 (ae_of_fst hb (dn_ae ha hb p hE hfin K))
  have h2 : cam p (Prod.snd ⁻¹' Dn p K ∩ Prod.snd ⁻¹' E) = (jl p E).fst D' := by
    rw [jl_fst hb, Measure.map_apply measurable_snd hD', Measure.restrict_apply (measurable_snd hD')]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [h1] with x hx
    exact ⟨fun a => ⟨(hx a.2).1 a.1, a.2⟩, fun a => ⟨(hx a.2).2 a.1, a.2⟩⟩
  have hT := measurableSet_joint p hh K
  have h3 : jl p E {y | y.2 ∈ EarlyAt p K y.1} = ∫⁻ W, lk p E W (EarlyAt p K W) ∂(jl p E).fst := by
    conv_lhs => rw [← lk_joint p E]
    exact Measure.compProd_apply hT
  have h4 : jl p E {y | y.2 ∈ EarlyAt p K y.1} ≤ K + 1 := by
    unfold jl
    rw [Measure.map_apply_of_aemeasurable (aem_pair hb p).restrict hT]
    refine le_trans ?_ (early_mass hb hh p K)
    refine (Measure.restrict_apply_le _ _).trans (measure_mono_ae ?_)
    filter_upwards [(hb p).1.2.2.2.2.2.2.1] with x hx h
    change (reduceField commonPeriod (liftAtWall x.1.1 x.2), canon x.2) ∈ Early p K at h
    show (x.1.1, canon x.2) ∈ Early p K
    rwa [(hx.1 : reduceField commonPeriod (liftAtWall x.1.1 x.2) = x.1.1)] at h
  have h5 : 2⁻¹ * (jl p E).fst D' ≤ K + 1 := by
    refine le_trans ?_ (h3 ▸ h4)
    exact mul_meas_ge_le_lintegral (measurable_half hh p K) _
  rw [h2]
  calc (jl p E).fst D' = 2 * (2⁻¹ * (jl p E).fst D') := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (K + 1) := by gcongr
end

/-- **Sets of physical walls of finite mass.** -/
theorem exists_fin (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (p : Bool) : ∃ D : ℕ → Set Wall, Monotone D ∧
    (∀ K W V, SameWall W V → V.Valid → W ∈ D K → V ∈ D K) ∧
    (∀ K, NullMeasurableSet (Prod.snd ⁻¹' D K) (cam p)) ∧ (∀ K, cam p (Prod.snd ⁻¹' D K) < ∞) ∧
    ∀ᵐ x ∂cam p, ∃ K, x.2 ∈ D K :=
  ⟨Dn p, fun _ _ h => dn_mono h, fun _ _ _ => dn_same, dn_null ha hb hh p, fun K =>
    (dn_mass ha hb hh p K).trans_lt (by finiteness), dn_cover ha hb hh p⟩

end CriticalFK.P209
