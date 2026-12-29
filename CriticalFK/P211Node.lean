import CriticalFK.P211FreshLaw
import CriticalFK.P202Fibre
import CriticalFK.P202Dirichlet

/-! P211: the coupling identity of one two-valued layer, tested on finitely many of its cells. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {U V : Window}

/-- A test of `U` which is carried by `D`, as a test of `D`. -/
def sh {D : Window} (φ : Test U) (h : tsupport φ ⊆ points D) : Test D :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩

theorem sh_apply {D : Window} (φ : Test U) (h : tsupport φ ⊆ points D) (z : ℂ) : sh φ h z = φ z := rfl

theorem incl_sh {D : Window} (hD : D ≤ U) (φ : Test U) (h : tsupport φ ⊆ points D) :
    testIncl D U (sh φ h) = φ := by
  apply DFunLike.coe_injective
  rw [coe_testIncl hD]; rfl

theorem cells_disj (V : Window) (A : Layer) {r : ℕ} {q : Fin r → ℕ} (hq : Function.Injective q) :
    Disj fun k => cell V A (q k) := fun _ _ hij => disjoint_left.2 fun _ h1 h2 =>
  hij (hq (P202.cell_unique h1 h2))

theorem cells_clopen (V : Window) (A : Layer) {r : ℕ} (q : Fin r → ℕ) :
    IsOpen (points (P202.offL V A) \ points (un fun k => cell V A (q k))) := by
  have e : points (P202.offL V A) \ points (un fun k => cell V A (q k)) =
      ⋃ n : ℕ, ⋃ _ : ∀ k, q k ≠ n, points (cell V A n) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rw [P202.points_offL] at h1
      obtain ⟨n, hn⟩ := P202.exists_cell h1
      exact mem_iUnion₂.2 ⟨n, fun k hk => h2 (mem_un.2 ⟨k, hk ▸ hn⟩), hn⟩
    · intro h
      obtain ⟨n, hn, hz⟩ := mem_iUnion₂.1 h
      refine ⟨P202.cell_le V A n hz, fun h2 => ?_⟩
      obtain ⟨k, hk⟩ := mem_un.1 h2
      exact hn k (P202.cell_unique hk hz)
  rw [e]
  exact isOpen_iUnion fun n => isOpen_iUnion fun _ => (cell V A n).isOpen

theorem test_integrable (φ : Test V) : Integrable (fun z => φ z) :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem coe_sum {r : ℕ} (ψ : Fin r → Test V) (z : ℂ) : (∑ k, ψ k : Test V) z = ∑ k, ψ k z := by
  have := sum_apply (U := V) (fun _ : Fin r => V) (fun _ => le_rfl) ψ z
  rw [← this]
  congr 2
  funext k
  apply DFunLike.coe_injective
  rw [coe_testIncl le_rfl]

/-- Green's function of the complement of a layer is additive over its cells. -/
theorem green_cells (hV : ZBAdmissible V) (A : Layer) {r : ℕ} {q : Fin r → ℕ}
    (hq : Function.Injective q) (ψ : Fin r → Test V)
    (h : ∀ k, tsupport (ψ k) ⊆ points (cell V A (q k))) :
    greenCov (points V \ A.trace) (∑ k, ψ k : Test V) (∑ k, ψ k : Test V) =
      ∑ k, greenCov (points (cell V A (q k))) (ψ k) (ψ k) := by
  set O : Window := P202.offL V A
  have hO : ZBAdmissible O := InteractingSLE.GFF.zbAdmissible_mono (P202.offL_le V A) hV
  have hd := cells_disj V A hq
  have hle : (un fun k => cell V A (q k)) ≤ O := iSup_le fun k => P202.cell_le V A _
  have hw := pw_harmonic hd (fun _ : Fin r => (0 : ℝ))
  have e0 : pw (fun k => cell V A (q k)) (fun _ => 0) = fun _ => (0 : ℝ) := by
    funext z; simp [pw]
  have hJ : (gffLaw O (fun _ => (0 : ℝ))).map (restrictField (un fun k => cell V A (q k))) =
      gffLaw (un fun k => cell V A (q k)) (pw (fun k => cell V A (q k)) fun _ => 0) := by
    rw [e0]
    refine Lib.N79_1Rul.Rdg.gff_part hO (fun z _ => ?_) hle (cells_clopen V A q)
    have := InnerProductSpace.harmonicAt_const (x := z) (0 : ℝ)
    exact this
  have h1 := char_sum hd hO hle (fun _ => 0) hJ fun k => sh (ψ k) (h k)
  set Ψ : Test O := ∑ k, testIncl (cell V A (q k)) O (sh (ψ k) (h k))
  have h2 := char_const hO 0 Ψ
  have h3 : ∀ T : Fld O, ∑ k, T (testIncl (cell V A (q k)) O (sh (ψ k) (h k))) = T Ψ := fun T =>
    (map_sum T _ _).symm
  simp only [h3] at h1
  rw [h1] at h2
  simp only [zero_mul, Finset.sum_const_zero, charG_eq] at h2
  have h4 := congrArg norm h2
  simp only [Complex.norm_exp] at h4
  have h5 := Real.exp_injective h4
  have h6 : ∀ v : ℝ, (Complex.I * ((0 : ℝ) : ℂ) - (v : ℂ) / 2).re = -(v / 2) := fun v => by
    rw [show Complex.I * ((0 : ℝ) : ℂ) - (v : ℂ) / 2 = ((-(v / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [h6, h6] at h5
  have hΨ : (Ψ : ℂ → ℝ) = (∑ k, ψ k : Test V) := by
    funext z
    rw [sum_apply _ (fun k => P202.cell_le V A _)]
    exact (coe_sum ψ z).symm
  have h7 : greenCov (points O) Ψ Ψ = greenCov (points V \ A.trace) (∑ k, ψ k : Test V) (∑ k, ψ k : Test V) := by
    rw [hΨ, P202.points_offL]
  rw [← h7]
  have h8 : ∑ k, greenCov (points (cell V A (q k))) (sh (ψ k) (h k)) (sh (ψ k) (h k)) =
      ∑ k, greenCov (points (cell V A (q k))) (ψ k) (ψ k) := rfl
  linarith

/-- The mean of a layer on tests carried by its cells. -/
theorem mean_cells (A : Layer) {r : ℕ} {q : Fin r → ℕ} (ψ : Fin r → Test V)
    (h : ∀ k, tsupport (ψ k) ⊆ points (cell V A (q k))) :
    ∫ z, layerMean V A z * (∑ k, ψ k : Test V) z = ∑ k, A.label (q k) * mass (ψ k) := by
  have e : ∀ z, layerMean V A z * (∑ k, ψ k : Test V) z = ∑ k, A.label (q k) * ψ k z := by
    intro z
    rw [coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hz : ψ k z = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [P202.layerMean_of_mem (h k (subset_tsupport _ hz))]
  simp only [e]
  rw [integral_finsetSum _ fun k _ => (test_integrable (ψ k)).const_mul _]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-- **The coupling identity on cells.** -/
theorem node_id (hV : ZBAdmissible V) {c α β : ℝ} {F : Fld V → Layer} (hF : TwoValuedMap V c α β F)
    {r : ℕ} {q : Fin r → ℕ} (hq : Function.Injective q) (ψ : Fin r → Test V) {B : Set Layer}
    (hB : MeasurableSet B) (h : ∀ A ∈ B, ∀ k, tsupport (ψ k) ⊆ points (cell V A (q k))) :
    ∫ T in F ⁻¹' B, cis (∑ k, T (ψ k)) ∂gffLaw V (fun _ => c) =
      ∫ T in F ⁻¹' B, charGaussian (∑ k, (F T).label (q k) * mass (ψ k))
        (∑ k, greenCov (points (cell V (F T) (q k))) (ψ k) (ψ k)) ∂gffLaw V (fun _ => c) := by
  obtain ⟨hFm, -, -, -, hid⟩ := hF
  have hp : Measurable fun T : Fld V => (T, F T) := measurable_id.prodMk hFm
  have h1 := hid B hB (∑ k, ψ k)
  have hs : MeasurableSet (Prod.snd ⁻¹' B : Set (Fld V × Layer)) := measurable_snd hB
  rw [setIntegral_map hs ?_ hp.aemeasurable, setIntegral_map hs ?_ hp.aemeasurable] at h1
  · have h2 : ∀ T : Fld V, ∑ k, T (ψ k) = T (∑ k, ψ k) := fun T => (map_sum T _ _).symm
    simp only [h2]
    refine h1.trans (setIntegral_congr_fun (hFm hB) fun T hT => ?_)
    have hT' : F T ∈ B := hT
    show charGaussian (∫ z, layerMean V (F T) z * _) (greenCov (points V \ (F T).trace) _ _) = _
    rw [mean_cells (F T) ψ (h _ hT'), green_cells hV (F T) hq ψ (h _ hT')]
  · have hm : Measurable fun x : Fld V × Layer => ∫ z, layerMean V x.2 z * (∑ k, ψ k : Test V) z :=
      (P202.measurable_mean (U := V) (∑ k, ψ k)).comp measurable_snd
    have hg := P202.aemeasurable_off (((gffLaw V (fun _ => c)).map fun T => (T, F T)).map Prod.snd) (∑ k, ψ k)
    have hc : Measurable fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
      have : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
      exact this.measurable
    exact (hc.comp_aemeasurable (hm.aemeasurable.prodMk (hg.comp_measurable measurable_snd))).aestronglyMeasurable
  · exact (meas_cis.comp ((measurable_distOn_apply _).comp measurable_fst)).aestronglyMeasurable

/-- The same identity for a finite set of indices. -/
theorem node_id' (hV : ZBAdmissible V) {c α β : ℝ} {F : Fld V → Layer} (hF : TwoValuedMap V c α β F)
    {m : ℕ} {s : Finset (Fin m)} {q : Fin m → ℕ} (hq : InjOn q s) (ψ : Fin m → Test V) {B : Set Layer}
    (hB : MeasurableSet B) (h : ∀ A ∈ B, ∀ k ∈ s, tsupport (ψ k) ⊆ points (cell V A (q k))) :
    ∫ T in F ⁻¹' B, cis (∑ k ∈ s, T (ψ k)) ∂gffLaw V (fun _ => c) =
      ∫ T in F ⁻¹' B, charGaussian (∑ k ∈ s, (F T).label (q k) * mass (ψ k))
        (∑ k ∈ s, greenCov (points (cell V (F T) (q k))) (ψ k) (ψ k)) ∂gffLaw V (fun _ => c) := by
  let e := s.equivFin
  have hs : ∀ f : Fin m → ℝ, ∑ k ∈ s, f k = ∑ l : Fin s.card, f (e.symm l) := fun f => by
    rw [← Finset.sum_coe_sort s f, ← e.symm.sum_comp]
  simp only [hs]
  exact node_id hV hF (q := fun l => q (e.symm l))
    (fun a b hab => e.symm.injective (Subtype.ext (hq (e.symm a).2 (e.symm b).2 hab)))
    (fun l => ψ (e.symm l)) hB fun A hA l => h A hA _ (e.symm l).2

end CriticalFK.P211
