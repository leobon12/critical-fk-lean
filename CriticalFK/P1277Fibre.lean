import CriticalFK.P1277Cell
import CriticalFK.P203GenerationCells
import CriticalFK.P1165Record

/-! P1277: the conditional law of the field given one generation layer, and the three facts at the
cell with a given name: the limit, the independence, and the independence together with the first
layer of the cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open IGBlueprint.Lib.N27_1Fin (norm_cis_one)
open scoped Classical ENNReal
namespace CriticalFK.P1277
open S10 P38 P201 P203 P1205

variable {χ : ℕ → Window → PlaneTest} {U : Window}

/-- The cell of the layer with the name `i`. -/
def Vc (U : Window) (i : ℕ) (a : Layer) : Window := cel (off U a) i

theorem Vc_le (i : ℕ) (a : Layer) : Vc U i a ≤ U := (cel_le _ _).trans (off_le _ _)

/-- The full layer put into this cell. -/
def LL (U : Window) (i : ℕ) (x : Layer × Fld U) : Layer :=
  FF U univ (HH (2 * heightGap) (2 * heightGap)) i x.1 x.2

/-- The remainder. -/
def Rm (χ : ℕ → Window → PlaneTest) (V : Window) (ψ : Test U) (T : Fld U) : ℝ := T ψ - inn χ V ψ T

/-- The character of the full cell. -/
def cA (i : ℕ) (φ : Test U) (a : Layer) : ℂ :=
  charGaussian (a.label i * ∫ z in points (Vc U i a), φ z) (gv (Vc U i a : Set ℂ) φ)

/-- The character of the cell with a layer. -/
def cL (φ : Test U) (V : Window) (b : Layer) : ℂ :=
  charGaussian (∫ z, layerMean V b z * φ z) (gv (off V b : Set ℂ) φ)

/-- The three facts at one value of the layer. -/
structure Facts (χ : ℕ → Window → PlaneTest) (U : Window) (i : ℕ) (a : Layer)
    (κ : Measure (Fld U)) : Prop where
  lim : ∀ φ : Test U, ∀ᵐ T ∂κ,
    Tendsto (fun k => T (cutT φ (χ k (Vc U i a)))) atTop (𝓝 (inn χ (Vc U i a) φ T))
  first : ∀ ψ φ : Test U, ∫ T, cis (Rm χ (Vc U i a) ψ T) * cis (inn χ (Vc U i a) φ T) ∂κ =
    ∫ T, cis (Rm χ (Vc U i a) ψ T) * cA i φ a ∂κ
  layer : ∀ C : Set Layer, MeasurableSet C → ∀ ψ φ : Test U,
    ∫ T, cis (Rm χ (Vc U i a) ψ T) *
        {T | LL U i (a, T) ∈ C}.indicator (fun T => cis (inn χ (Vc U i a) φ T)) T ∂κ =
      ∫ T, cis (Rm χ (Vc U i a) ψ T) *
        {T | LL U i (a, T) ∈ C}.indicator (fun T => cL φ (Vc U i a) (LL U i (a, T))) T ∂κ

/-- The facts hold in every good fibre. -/
theorem facts_of (hF : TV) (hχ : IsCut χ) (hU : Bornology.IsBounded (points U)) {i : ℕ} {a : Layer}
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ] {B : ℝ} (hB : 0 ≤ B)
    (hc : Chars κ (fun z => clip B (layerMean U a z)) (off U a)) (hreg : Reg U a)
    (hi : idx (off U a) i) (hl : |a.label i| ≤ B - 2 * heightGap) : Facts χ U i a κ := by
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) gap_pos
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hlB : |a.label i| ≤ B := hl.trans (by linarith)
  let V := Vc U i a
  let D := P201.rest (off U a) i
  let m : ℂ → ℝ := fun z => clip B (layerMean U a z)
  have hW := off_le U a
  have hV : V ≤ U := Vc_le i a
  have hVW : V ≤ off U a := cel_le _ _
  have hD : D ≤ U := fun z hz => hW hz.1
  have hDV : Disjoint (D : Set ℂ) V := disjoint_left.2 fun z h1 h2 => h1.2 (mem_cel.1 h2).2.1
  have hWe : (off U a : Set ℂ) = (D : Set ℂ) ∪ V := by
    ext z
    refine ⟨fun hz => ?_, fun hz => hz.elim (fun h => h.1) fun h => hVW h⟩
    by_cases h : ix (off U a) z = i
    · have hv := mem_cel_ix hz; rw [h] at hv; exact Or.inr hv
    · exact Or.inl ⟨hz, h⟩
  have hm : Measurable m := clip_meas.comp (meas_lm measurable_const measurable_const measurable_id)
  have hmB : ∀ z, |m z| ≤ B := fun z => clip_abs hB _
  have hℓ : ∀ z ∈ (V : Set ℂ), m z = a.label i := by
    intro z hz
    obtain ⟨h1, h2, -⟩ := mem_cel.1 (show z ∈ cel (off U a) i from hz)
    show clip B (layerMean U a z) = _
    rw [layerMean_eq, ite_eq_left h1, h2, clip_eq hlB]
  have hVb : Bornology.IsBounded (points V) := hU.subset hV
  have hlaw : κ.map (restrictField V) = gffLaw V (fun _ => a.label i) :=
    cell_law hU hW hD hV hDV hWe hℓ hc
  refine ⟨ae_lim hχ hU hW hV hmB hc, fun ψ φ => ?_, fun C hC ψ φ => ?_⟩
  · have hp : Presc (R := Unit) V B (fun _ _ => a.label i) (fun _ => V) :=
      ⟨fun _ => measurable_const, fun _ _ => hlB, fun _ => le_rfl, fun _ => measurable_const,
        fun _ => measurable_const⟩
    have hR : Reveals (S := Unit) V (a.label i) (fun _ => ()) (fun _ _ => a.label i) (fun _ => V) := by
      intro C _ θ
      have := gff_prob hVb (a.label i)
      rcases Subsingleton.set_cases (p := fun C : Set Unit => C = ∅ ∨ C = univ) (Or.inl rfl)
        (Or.inr rfl) C with rfl | rfl
      · simp
      · have h1 := Lib.N26_1Fin.gff_char (adm hVb) (Lib.N25_2.gff_gffLaw (adm hVb)
          ((locallyIntegrable_const (a.label i)).locallyIntegrableOn _)) θ
        simp only [preimage_univ, Measure.restrict_univ, integral_const, probReal_univ, one_smul]
        exact h1
    have h := cell_identity hχ hU hW hD hV hDV hWe hm hmB hℓ hc measurable_const hp hR
      MeasurableSet.univ ψ φ
    simp only [preimage_univ, indicator_univ] at h
    refine h.trans (integral_congr_ae (ae_of_all _ fun T => ?_))
    show _ * charGaussian _ _ = _ * charGaussian _ _
    rw [integral_indicator V.isOpen.measurableSet, integral_const_mul]
    rfl
  · have hjm := (filler hF U hg hg (by linarith)).map
    obtain ⟨h4, h5⟩ := cell_dirichlet hU hreg hi
    have hmap := hjm V h4 h5 (a.label i)
    have hrev : IsRev V (gffLaw V fun _ => a.label i)
        {a.label i - 2 * heightGap, a.label i + 2 * heightGap}
        (HH (2 * heightGap) (2 * heightGap) V (a.label i)) := tv_rev h5 hmap
    have hS : ∀ s ∈ ({a.label i - 2 * heightGap, a.label i + 2 * heightGap} : Set ℝ), |s| ≤ B := by
      rintro s (rfl | rfl) <;> rw [abs_le] <;> constructor <;> linarith
    have hR : Reveals V (a.label i) (HH (2 * heightGap) (2 * heightGap) V (a.label i))
        (fun b z => clip B (layerMean V b z)) (fun b => off V b) := hrev.idt hB hS
    have hLL (T : Fld U) : LL U i (a, T) =
        HH (2 * heightGap) (2 * heightGap) V (a.label i) (restrictField V T) :=
      ite_eq_left (show SelAt U univ a i from ⟨hi, mem_univ _⟩)
    have h := cell_identity hχ hU hW hD hV hDV hWe hm hmB hℓ hc hmap.1 (presc_layer hVb hB) hR hC ψ φ
    have hlab : ∀ᵐ T ∂κ, ∀ n, idx (off V (LL U i (a, T))) n → |(LL U i (a, T)).label n| ≤ B := by
      have h6 := hrev.lab
      rw [← hlaw] at h6
      filter_upwards [ae_of_ae_map (res_meas hV).aemeasurable h6] with T hT n hn
      rw [hLL] at hn ⊢
      exact hS _ (hT n hn)
    have hset : {T | LL U i (a, T) ∈ C} =
        (fun T => HH (2 * heightGap) (2 * heightGap) V (a.label i) (restrictField V T)) ⁻¹' C := by
      ext T
      show LL U i (a, T) ∈ C ↔ _
      rw [hLL]; rfl
    rw [hset]
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [hlab] with T hT
    congr 1
    by_cases hTC : T ∈ (fun T => HH (2 * heightGap) (2 * heightGap) V (a.label i)
        (restrictField V T)) ⁻¹' C
    · rw [indicator_of_mem hTC, indicator_of_mem hTC, ← hLL]
      show charGaussian _ _ = charGaussian _ _
      congr 1
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ (V : Set ℂ)
      · rw [indicator_of_mem hz, clip_eq (mean_abs hB hT z)]
      · have h0 : layerMean V (LL U i (a, T)) z = 0 := by
          rw [layerMean_eq, ite_eq_right fun h' => hz h'.1]
        rw [indicator_of_notMem hz]
        show 0 = layerMean V (LL U i (a, T)) z * φ z
        rw [h0, zero_mul]
    · rw [indicator_of_notMem hTC, indicator_of_notMem hTC]

/-- **The fibres of one generation.** -/
theorem exists_fibres (hF : S43.U6_1a) (hχ : IsCut χ) (hU : S43.BoundedDisk U) (c : ℝ) (n i : ℕ) :
    ∃ K : Kernel Layer (Fld U), IsMarkovKernel K ∧
      (gffLaw U fun _ => c).map (fun h => (generationLayer U c n h, h)) =
        ((gffLaw U fun _ => c).map (generationLayer U c n)) ⊗ₘ K ∧
      ∀ᵐ a ∂(gffLaw U fun _ => c).map (generationLayer U c n), idx (off U a) i →
        Facts χ U i a (K a) := by
  have := gff_prob hU.2 c
  have hr := generationLayer_reveals hF hU c n
  have hB := generationBound_nonneg c (n + 1)
  have hb (s : ℝ) (hs : s ∈ Icc (-generationBound c n) (generationBound c n)) :
      |s| ≤ generationBound c (n + 1) - 2 * heightGap := by
    rw [generationBound_succ, add_sub_cancel_right]; exact abs_le.2 hs
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) gap_pos
  obtain ⟨K, hK, hj, hch⟩ := exists_kernel hU.2 measurable_id hr.meas (presc_layer hU.2 hB)
    (hr.idt hB fun s hs => (hb s hs).trans (by linarith))
  refine ⟨K, hK, hj, ?_⟩
  filter_upwards [hch, ae_val hU.2 measurableSet_Icc hr] with a h1 h2 hi
  exact facts_of ⟨hF.1, hF.2.1⟩ hχ hU.2 hB h1 h2.1 hi (hb _ (h2.2 i hi))

end CriticalFK.P1277
