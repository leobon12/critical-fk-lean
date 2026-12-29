import CriticalFK.P1752Clock

/-! P1752: if all realized pairs (ranks, spots) of one key have the same axes and stay off the edges of
their windows, the mark cell has mass (their number) times one product. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01

variable {c : FiniteChartCode}

/-- Realized pairs of one key whose cuts of rings are proper. -/
def proper (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) : Set (List ℕ × (Mark c → Spot)) :=
  {z ∈ types c bound P k | ∀ κ l, (z.2 κ).2 = some l → (z.2 κ).1 < l}

theorem type_map {bound : ℕ} {P : ℝ} {k : RawChartKey c} {z : List ℕ × (Mark c → Spot)}
    (hz : z ∈ types c bound P k) : ∃ x u, c.Realized x P (u,z.1) ∧ P1300.Balanced c P x (u,z.1) ∧
      rawChartKey c x P (u,z.1) = k ∧ spots c x P (u,z.1) = z.2 := by
  obtain ⟨u, -, hz⟩ := hz
  obtain ⟨x, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := nonempty_of_measure_ne_zero hz
  exact ⟨x, u, h1, h2, h3, h4⟩

theorem spots_use {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) (κ : Mark c) {i : ℕ}
    {a : MosaicRequest} {b : Bool} {lo hi : ℚ} (ha : (reqs c)[i]? = some a)
    (hb : timeAt a b = some (.mark lo hi κ.1)) :
    low κ = lo ∧ high κ = hi ∧ spots c x P m κ = spotAt (pieceOf c x P m i a) b :=
  spot_same hx (use_spec κ).1 ha (use_spec κ).2 hb

theorem type_side {bound : ℕ} {P : ℝ} {k : RawChartKey c} {z : List ℕ × (Mark c → Spot)}
    (hz : z ∈ types c bound P k) (κ : Mark c) : low κ < high κ ∧ ∀ l, (z.2 κ).2 = some l → 0 < l := by
  obtain ⟨x, u, hx, -, -, h⟩ := type_map hz
  obtain ⟨h1, -, h3⟩ := spot_floor hx (use_spec κ).1 (use_spec κ).2
  refine ⟨h1.2.1, fun l hl => ?_⟩
  rw [← h] at hl
  exact (h3 l hl).1

instance : Countable (List ℕ × (Mark c → Spot)) := inferInstance

/-- Up to a null set only the proper pairs count. -/
theorem cell_proper {P : ℝ} (hP : 1 < P) (bound : ℕ) (k : RawChartKey c) :
    mosaicMarkLaw (P1300.markCell P1300.At.now c bound P k) =
      mosaicMarkLaw (⋃ z ∈ proper c bound P k, box c P z.2 ×ˢ {z.1}) := by
  rw [cell_eq hP]
  refine le_antisymm ?_ (measure_mono (biUnion_subset_biUnion_left fun z hz => hz.1))
  have hn : mosaicMarkLaw (⋃ z ∈ types c bound P k \ proper c bound P k, box c P z.2 ×ˢ {z.1}) = 0 := by
    refine (measure_biUnion_null_iff (to_countable _)).2 fun z hz => ?_
    have h2 : ¬ ∀ κ l, (z.2 κ).2 = some l → (z.2 κ).1 < l := fun h => hz.2 ⟨hz.1, h⟩
    push Not at h2
    obtain ⟨κ, l, h1, h2⟩ := h2
    obtain ⟨h3, h4⟩ := type_side hz.1 κ
    rw [slab_mass, box_mass]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (side_null h3 h1 (h4 l h1) h2)
  calc _ ≤ mosaicMarkLaw ((⋃ z ∈ proper c bound P k, box c P z.2 ×ˢ {z.1}) ∪
        ⋃ z ∈ types c bound P k \ proper c bound P k, box c P z.2 ×ˢ {z.1}) := by
        refine measure_mono (iUnion₂_subset fun z hz => ?_)
        by_cases h : z ∈ proper c bound P k
        · exact subset_union_of_subset_left (subset_biUnion_of_mem (u := fun z => box c P z.2 ×ˢ {z.1}) h) _
        · exact subset_union_of_subset_right
            (subset_biUnion_of_mem (u := fun z => box c P z.2 ×ˢ {z.1}) (s := types c bound P k \ proper c bound P k) ⟨hz, h⟩) _
    _ ≤ _ := (measure_union_le _ _).trans (by rw [hn, add_zero])

theorem boxes_apart {P : ℝ} {z z' : List ℕ × (Mark c → Spot)} (h : ∀ κ, (z.2 κ).2 = (z'.2 κ).2) (hne : z ≠ z') :
    Disjoint (box c P z.2 ×ˢ {z.1}) (box c P z'.2 ×ˢ {z'.1}) := by
  refine Set.disjoint_left.2 ?_
  rintro ⟨u, r⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
  have e1 : r = z.1 := h2
  have e2 : r = z'.1 := h4
  refine hne (Prod.ext (e1.symm.trans e2) (funext fun κ => Prod.ext ?_ (h κ)))
  obtain ⟨-, ⟨a1, a2⟩, -⟩ := h1 κ
  obtain ⟨-, ⟨b1, b2⟩, -⟩ := h3 κ
  have e : spotLen P (z.2 κ) = spotLen P (z'.2 κ) := by unfold spotLen; rw [h κ]
  rw [e] at a1 a2
  have c1 : (z.2 κ).1 < (z'.2 κ).1 + 1 := by exact_mod_cast a1.trans_lt b2
  have c2 : (z'.2 κ).1 < (z.2 κ).1 + 1 := by exact_mod_cast b1.trans_lt a2
  omega

/-- EXACT MASS OF A CELL. -/
theorem cell_mass {P : ℝ} (hP : 1 < P) {bound : ℕ} {k : RawChartKey c} (D : Mark c → Option ℕ)
    (hD : ∀ z ∈ proper c bound P k, ∀ κ, (z.2 κ).2 = D κ)
    (hedge : ∀ z ∈ proper c bound P k, ∀ κ, 0 < spotLen P (z.2 κ) ∧ spotLen P (z.2 κ) * low κ ≤ (z.2 κ).1 ∧
      ((z.2 κ).1:ℝ) + 1 ≤ spotLen P (z.2 κ) * high κ) :
    mosaicMarkLaw.real (P1300.markCell P1300.At.now c bound P k) =
      (proper c bound P k).ncard * ∏ κ : Mark c, 1 / (spotLen P (0, D κ) * ((high κ:ℝ) - low κ)) := by
  rcases (proper c bound P k).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [measureReal_def, cell_proper hP, h0]; simp
  have hS : ∀ z ∈ proper c bound P k, ∀ κ, spotLen P (z.2 κ) = spotLen P (0, D κ) := fun z hz κ => by
    unfold spotLen; rw [hD z hz κ]
  set w : ℝ≥0∞ := ∏ κ : Mark c, ENNReal.ofReal (1 / (spotLen P (0, D κ) * ((high κ:ℝ) - low κ))) with hw
  have hpos : ∀ κ : Mark c, 0 < 1 / (spotLen P (0, D κ) * ((high κ:ℝ) - low κ)) := fun κ => by
    have h1 := (hedge z₀ hz₀ κ).1
    rw [hS z₀ hz₀] at h1
    have h2 : (0:ℝ) < (high κ:ℝ) - low κ := sub_pos.2 (by exact_mod_cast (type_side hz₀.1 κ).1)
    positivity
  have hbox : ∀ z ∈ proper c bound P k, mosaicMarkLaw (box c P z.2 ×ˢ {z.1}) = w := fun z hz => by
    rw [slab_mass, box_mass]
    refine Finset.prod_congr rfl fun κ _ => ?_
    obtain ⟨h1, h2, h3⟩ := hedge z hz κ
    rw [side_eq (type_side hz.1 κ).1 h1 h2 h3 (hz.2 κ), hS z hz]
  have hsum : mosaicMarkLaw (P1300.markCell P1300.At.now c bound P k) = ENat.card (proper c bound P k) * w := by
    rw [cell_proper hP, measure_biUnion (to_countable _)
      (fun z hz z' hz' hne => boxes_apart (fun κ => (hD z hz κ).trans (hD z' hz' κ).symm) hne)
      fun z _ => (box_measurable P z.2).prod (measurableSet_singleton _)]
    rw [tsum_congr fun z : proper c bound P k => hbox z.1 z.2, ENNReal.tsum_const]
  have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.2 fun κ _ => (ENNReal.ofReal_pos.2 (hpos κ)).ne'
  have hfin : (proper c bound P k).Finite := by
    have h1 : mosaicMarkLaw (P1300.markCell P1300.At.now c bound P k) < ∞ :=
      (measure_mono fun m hm => hm.1).trans_lt (P1300.bounded_finite c bound)
    rw [hsum] at h1
    by_contra h
    have : Infinite (proper c bound P k) := infinite_coe_iff.2 h
    rw [ENat.card_eq_top_of_infinite, ENat.toENNReal_top, ENNReal.top_mul hw0] at h1
    exact lt_irrefl _ h1
  have : Finite (proper c bound P k) := hfin
  rw [measureReal_def, hsum, ENNReal.toReal_mul, hw, ENNReal.toReal_prod]
  congr 1
  · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]; rfl
  · exact Finset.prod_congr rfl fun κ _ => ENNReal.toReal_ofReal (hpos κ).le

end CriticalFK.P1752
