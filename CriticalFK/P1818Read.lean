import CriticalFK.P639Read
import CriticalFK.P291Inv

/-! P1818, part 1: the total critical length of the edge of a window in the half-plane, a Borel function of the field in the window.
`P639.Lam` reads it on the whole half-plane; here only the field near the line is used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1818
open MoT.S03A2 MoT.S03A1B P62.Boundary P291 P639

/-- The total length of the line, read in V along dyadic intervals; large masses (exceptional points) are left out. -/
def total (V : Window) (k : Fld V) : ℝ≥0∞ :=
  ⨅ j : ℕ, liminf (fun n => ∑' i : ℤ, P639.cut ((j : ℝ≥0∞) + 1)⁻¹ (S04.boundaryCritical V (Dy n i) k (Dy n i))) atTop

theorem flat_part {V : Window} (hV : FlatEdge V univ) {I : Set ℝ} (hI : IsOpen I) : FlatEdge V I :=
  ⟨hI, fun x _ => hV.2 x (mem_univ x)⟩

theorem measurable_total {V : Window} (hV : FlatEdge V univ) : Measurable (total V) := by
  refine Measurable.iInf fun j => Measurable.liminf fun n => Measurable.tsum fun i => (P639.measurable_cut _).comp ?_
  exact (Measure.measurable_coe measurableSet_Ioo).comp
    (selected_measurable (flat_part hV (I := Dy n i) isOpen_Ioo) fun n => (sq_mem n).2)

/-- **The value**, if the field has a critical length off finitely many points. -/
theorem total_eq {V : Window} (hVW : V ≤ hWin) (hV : FlatEdge V univ) {h : HField} {F : Set ℝ} (hF : F.Finite) (H : Ev Fᶜ h)
    (hfin : S04.boundaryCritical hWin Fᶜ h univ ≠ ⊤) (h0 : ∀ x, S04.boundaryCritical hWin Fᶜ h {x} = 0) :
    total V (restrictField V h) = S04.boundaryCritical hWin Fᶜ h univ := by
  have hFo : IsOpen Fᶜ := hF.isClosed.isOpen_compl
  set ν := S04.boundaryCritical hWin Fᶜ h with hν
  have : IsFiniteMeasure ν := ⟨hfin.lt_top⟩
  have hr : ν.restrict Fᶜ = ν := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact (H.spec hFo).1)
  have hL : Lam h = ν univ := lam_eq h0 hF fun x hx => ⟨Fᶜ, hFo, hx, H, by rw [hr]⟩
  have key : ∀ (n : ℕ) (i : ℤ), Dy n i ∩ F = ∅ → S04.boundaryCritical V (Dy n i) (restrictField V h) (Dy n i) = ν (Dy n i) :=
    fun n i hi => by
      have h1 : Dy n i ⊆ Fᶜ := fun x hx hf => by
        have : x ∈ Dy n i ∩ F := ⟨hx, hf⟩
        rw [hi] at this; exact this
      rw [(H.sub hVW (flat_part hV (I := Dy n i) isOpen_Ioo) h1).2, Measure.restrict_apply_self]
  have hlow : ∀ (t : ℝ≥0∞) (n : ℕ) (i : ℤ), P639.cut t (P639.mass (Dy n i) h) ≤
      P639.cut t (S04.boundaryCritical V (Dy n i) (restrictField V h) (Dy n i)) := fun t n i => by
    by_cases he : Ev (Dy n i) h
    · rw [P639.mass, ite_eq_left he, (he.sub hVW (flat_part hV (I := Dy n i) isOpen_Ioo) le_rfl).2, Measure.restrict_apply_self]
    · rw [P639.mass, ite_eq_right he]; simp [P639.cut]
  have hsum : ∀ (n : ℕ) (s : Finset ℤ), ∑ k ∈ s, ν (Dy n k) ≤ ν univ := fun n s => by
    rw [← measure_biUnion_finset (fun a _ b _ hab => dy_disj n hab) fun _ _ => measurableSet_Ioo]
    exact measure_mono (subset_univ _)
  have hup : ∀ (t : ℝ≥0∞) (n : ℕ), ∑' i : ℤ, P639.cut t (S04.boundaryCritical V (Dy n i) (restrictField V h) (Dy n i)) ≤
      ν univ + hF.toFinset.card * t := by
    intro t n
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← Finset.sum_filter_add_sum_filter_not s fun k => Dy n k ∩ F = ∅]
    refine add_le_add ((Finset.sum_le_sum fun k hk => ?_).trans (hsum n (s.filter fun k => Dy n k ∩ F = ∅))) ?_
    · rw [key n k (Finset.mem_filter.1 hk).2]
      unfold P639.cut; split_ifs <;> simp
    · refine (Finset.sum_le_card_nsmul _ _ t fun k _ => ?_).trans ?_
      · unfold P639.cut; split_ifs with h1
        · exact h1
        · exact zero_le
      · rw [nsmul_eq_mul]
        gcongr
        have hx : ∀ k ∈ s.filter fun k => ¬ Dy n k ∩ F = ∅, ∃ x, x ∈ Dy n k ∩ F := fun k hk =>
          nonempty_iff_ne_empty.2 (Finset.mem_filter.1 hk).2
        choose! f hf using hx
        refine Finset.card_le_card_of_injOn f (fun k hk => hF.mem_toFinset.2 (hf k hk).2) fun a ha b hb hab => ?_
        by_contra hne
        exact Set.disjoint_left.1 (dy_disj n hne) (hf a ha).1 (hab ▸ (hf b hb).1)
  refine le_antisymm ?_ ?_
  · have hT : Tendsto (fun j : ℕ => ν univ + hF.toFinset.card * ((j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (ν univ + hF.toFinset.card * 0)) := by
      refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.natCast_ne_top _)))
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    rw [mul_zero, add_zero] at hT
    refine ge_of_tendsto' hT fun j => (iInf_le _ j).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall fun n => hup _ n)).trans_eq (liminf_const _)
  · rw [← hL]
    exact iInf_mono fun j => liminf_le_liminf (Eventually.of_forall fun n => ENNReal.tsum_le_tsum fun i => hlow _ n i)

/-- **The total length does not depend on the chart**, and it is read near the line. -/
theorem total_chart {V : Window} (hVW : V ≤ hWin) (hV : FlatEdge V univ) {k : HField} (N : Nice k) (hfin : cr k univ ≠ ⊤)
    {ψ : ℂ → ℂ} (hψ : ConfOnto ψ hWin hWin) : total V (restrictField V (chg 2 hWin ψ k)) = cr k univ := by
  obtain ⟨g, hg⟩ := MoT.S03J2.half_eq hψ
  have hdet := MoT.S03J2.det_pos g
  rw [S03S2.chg_congr' 2 hg k]
  change total V (restrictField V (chg 2 hWin (QuantumZipper.CA.realMobius (g 0 0) (g 0 1) (g 1 0) (g 1 1)) k)) = _
  generalize g 0 0 = p at hdet ⊢
  generalize g 0 1 = q at hdet ⊢
  generalize g 1 0 = r at hdet ⊢
  generalize g 1 1 = s at hdet ⊢
  set F : Set ℝ := {x | r * x + s = 0} ∪ {x | p * x + q = 0} with hFd
  have hF : F.Finite := by
    refine Set.Finite.union (Set.Subsingleton.finite fun x hx y hy => ?_) (Set.Subsingleton.finite fun x hx y hy => ?_)
    · have hx : r * x + s = 0 := hx
      have hy : r * y + s = 0 := hy
      have hr : r ≠ 0 := fun h => by rw [h] at hx hdet; simp at hx; rw [hx] at hdet; simp at hdet
      exact mul_left_cancel₀ hr (by linarith)
    · have hx : p * x + q = 0 := hx
      have hy : p * y + q = 0 := hy
      have hr : p ≠ 0 := fun h => by rw [h] at hx hdet; simp at hx; rw [hx] at hdet; simp at hdet
      exact mul_left_cancel₀ hr (by linarith)
  have hFo : IsOpen Fᶜ := hF.isClosed.isOpen_compl
  have hmem : ∀ {x : ℝ}, x ∈ Fᶜ → r * x + s ≠ 0 ∧ p * x + q ≠ 0 := fun hx => ⟨fun h => hx (.inl h), fun h => hx (.inr h)⟩
  have E := MoT.S34J1.edgeChart_mob hdet
  have E' : EdgeChart (QuantumZipper.CA.realMobius p q r s) hWin hWin Fᶜ {0}ᶜ (MoT.S34J1.lineMob p q r s) :=
    ⟨E.1, MoT.S34J1.flat hFo, fun x hx => ⟨div_ne_zero (hmem hx).2 (hmem hx).1, (E.2.2 x (hmem hx).1).2⟩⟩
  obtain ⟨h1, h2⟩ := cg_chart flat N.cg E'
  have hoff : S04.boundaryCritical hWin Fᶜ (chg 2 hWin (QuantumZipper.CA.realMobius p q r s) k) Fᶜᶜ = 0 := (h1.spec hFo).1
  have htot : S04.boundaryCritical hWin Fᶜ (chg 2 hWin (QuantumZipper.CA.realMobius p q r s) k) univ = cr k univ := by
    have e1 : ∀ μ : Measure ℝ, ∀ A : Set ℝ, μ Aᶜ = 0 → μ univ = μ A := fun μ A h => by
      refine le_antisymm ?_ (measure_mono (subset_univ _))
      rw [← union_compl_self A]
      exact (measure_union_le _ _).trans_eq (by rw [h, add_zero])
    rw [e1 _ _ hoff, h2 _ le_rfl hFo.measurableSet, e1 (cr k) (MoT.S34J1.lineMob p q r s '' Fᶜ)]
    have hs : {y : ℝ | r * y = p}.Subsingleton := fun x hx y hy => by
      have hx : r * x = p := hx
      have hy : r * y = p := hy
      have hr : r ≠ 0 := fun h => by rw [h] at hx hdet; simp at hx; rw [← hx] at hdet; simp at hdet
      exact mul_left_cancel₀ hr (hx.trans hy.symm)
    have hna : NullSingletonClass (cr k) := ⟨N.atom⟩
    refine measure_mono_null (t := {0} ∪ {y : ℝ | r * y = p}) (fun y hy => ?_) (measure_union_null (N.atom 0) (hs.measure_zero _))
    by_contra hc
    simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, not_or] at hc
    obtain ⟨hy0, hy1⟩ := hc
    have hd : p - r * y ≠ 0 := fun h => hy1 (by linarith)
    have a1 : r * ((s * y - q) / (p - r * y)) + s = (p * s - q * r) / (p - r * y) := by
      rw [eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]; ring
    have a2 : p * ((s * y - q) / (p - r * y)) + q = (p * s - q * r) * y / (p - r * y) := by
      rw [eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]; ring
    refine hy ⟨(s * y - q) / (p - r * y), ?_, ?_⟩
    · rintro (h | h)
      · have h : r * ((s * y - q) / (p - r * y)) + s = 0 := h
        rw [a1] at h; exact div_ne_zero hdet.ne' hd h
      · have h : p * ((s * y - q) / (p - r * y)) + q = 0 := h
        rw [a2] at h; exact div_ne_zero (mul_ne_zero hdet.ne' hy0) hd h
    · rw [MoT.S34J1.lineMob, a1, a2]
      have := hdet.ne'
      field_simp
  rw [← htot]
  refine total_eq hVW hV hF h1.ev (by rw [htot]; exact hfin) fun x => ?_
  by_cases hx : x ∈ Fᶜ
  · rw [h2 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact N.atom _
  · exact measure_mono_null (singleton_subset_iff.2 hx) hoff

end CriticalFK.P1818
#print axioms CriticalFK.P1818.total_chart
