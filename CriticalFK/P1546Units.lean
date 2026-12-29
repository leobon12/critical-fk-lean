import CriticalFK.P1685

/-! P1546: the bounded half of Lemma 7.11 WITHOUT buffers. A slot, or two neighbours on one slice, has row counts of size at
most 4 in every block. So the coordinate vectors with small rows generate all integer vectors, for every good sample
of a chart. That such a vector touches one block only is not needed for the number of local types. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1546
open CriticalFK.F07 I01 S03 ST1 S08 P872 P1312 P875 P1630 P1685

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Even weights whose rows are at most 4 in every block. -/
def Small (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Set Weight :=
  {u | u ∈ even c x P m ∧ ∀ b, rowsCount c x P m u b ∈ intBox (c.dim b) 4}

/-- Coordinate vectors whose compiled rows are at most 4 in every block. -/
def smallVectors (c : FiniteChartCode) : Set (IntVec c.key.schema.first.length) :=
  {y | ∀ b, (compiledProgram c).compile.M y b ∈ intBox (c.dim b) 4}

section main
variable (hx : c.Realized x P m)
include hx

theorem single_small {n : ℕ} (hn : ¬ Taboo c x P m n) (hs : ∀ p ∈ Slices c x P m, ∀ o, n ∉ sliceLabels p o) :
    Finsupp.single n (1 : ℤ) ∈ Small c x P m := by
  refine ⟨⟨fun t ht => ?_, fun j _ => ?_⟩, fun b k => ?_⟩
  · exact Finsupp.single_eq_of_ne fun h => hn (h ▸ ht)
  · rw [ring_eq, ring_eq]
    cases hp : (Slices c x P m)[j]? with
    | none => rfl
    | some p =>
      have h1 := hs p (List.mem_of_getElem? hp)
      simp only [Option.map_some, Option.getD_some, total_one]
      rw [List.count_eq_zero_of_not_mem (h1 _), List.count_eq_zero_of_not_mem (h1 _)]
  · obtain ⟨h1, h2⟩ := (row_good hx b k hn).1
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩

theorem pair_small {p : MosaicPiece x} (hp : p ∈ Slices c x P m) {v v' : ℕ} (h : Next (free c P m p) v v') :
    (Finsupp.single v (sign p v) - Finsupp.single v' (sign p v') : Weight) ∈ Small c x P m := by
  obtain ⟨hf, -⟩ := slice_fine hx hp
  have m1 : v ∈ free c P m p := by obtain ⟨l₁, l₂, e⟩ := h; rw [e]; simp
  have m2 : v' ∈ free c P m p := by obtain ⟨l₁, l₂, e⟩ := h; rw [e]; simp
  obtain ⟨o1, n1⟩ := free_mem.1 m1
  obtain ⟨o2, n2⟩ := free_mem.1 m2
  have sg : ∀ (n : ℕ) (w : Weight →ₗ[ℤ] ℤ), w (Finsupp.single n (sign p n)) = sign p n * w (Finsupp.single n 1) := by
    intro n w
    rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have s1 : ∀ n, sign p n = 1 ∨ sign p n = -1 := fun n => by unfold sign; split_ifs <;> simp
  have rows : ∀ (b : Fin c.blocks) (k : Fin (c.dim b)), rowsCount c x P m (Finsupp.single v (sign p v) - Finsupp.single v' (sign p v')) b k =
      sign p v * rowsCount c x P m (Finsupp.single v 1) b k - sign p v' * rowsCount c x P m (Finsupp.single v' 1) b k := by
    intro b k
    have := fun n => sg n ((LinearMap.proj k).comp ((LinearMap.proj b).comp (rowsCount c x P m)))
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at this
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, this, this]
  refine ⟨⟨fun t ht => ?_, fun j _ => ?_⟩, fun b k => ?_⟩
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne fun h : t = v => n1 (h ▸ ht), Finsupp.single_eq_of_ne fun h : t = v' => n2 (h ▸ ht), sub_zero]
  · rw [ring_eq, ring_eq]
    cases hq : (Slices c x P m)[j]? with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.getD_some, map_sub, sg, total_one]
      obtain ⟨j₀, hj₀⟩ := List.mem_iff_getElem?.1 hp
      by_cases hj : j = j₀
      · subst hj
        obtain rfl := Option.some.inj (hq.symm.trans hj₀)
        have one : ∀ n, (∃ o, n ∈ sliceLabels q o) →
            sign q n * ((sliceLabels q true).count n : ℤ) - sign q n * ((sliceLabels q false).count n : ℤ) = 1 := by
          rintro n ⟨o, ho⟩
          by_cases h1 : n ∈ sliceLabels q true
          · rw [sign, ite_eq_left h1, List.count_eq_one_of_mem (slice_nodup hf _) h1,
              List.count_eq_zero_of_not_mem fun h2 => sides_apart hf h1 h2]; rfl
          · have h2 : n ∈ sliceLabels q false := by cases o; exacts [ho, absurd ho h1]
            rw [sign, ite_eq_right h1, List.count_eq_one_of_mem (slice_nodup hf _) h2, List.count_eq_zero_of_not_mem h1]; rfl
        have := one v o1
        have := one v' o2
        linarith
      · have zero : ∀ n, (∃ o, n ∈ sliceLabels p o) → ∀ o, (sliceLabels q o).count n = 0 := by
          rintro n ⟨o, ho⟩ o'
          exact List.count_eq_zero_of_not_mem fun h2 => slices_apart hx hj hq hj₀ h2 ho
        simp only [zero v o1, zero v' o2]
  · rw [rows]
    obtain ⟨h1, h2⟩ := (row_good hx b k n1).1
    obtain ⟨h3, h4⟩ := (row_good hx b k n2).1
    push_cast
    rcases s1 v with e | e <;> rcases s1 v' with e' | e' <;> rw [e, e'] <;> constructor <;> linarith

/-- Every even weight is an integer combination of small ones. -/
theorem even_le_small : even c x P m ≤ Submodule.span ℤ (Small c x P m) := by
  intro w hw
  set W : Submodule ℤ Weight := Submodule.span ℤ (Small c x P m) with hW
  have inW : ∀ u ∈ Small c x P m, u ∈ W := fun u hu => Submodule.subset_span hu
  refine peel W ((Slices c x P m).map (free c P m)) ?_ w ?_ ?_
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro j j' hj hj' hlt n h1 h2
    obtain ⟨⟨o, h1⟩, -⟩ := free_mem.1 h1
    obtain ⟨⟨o', h2⟩, -⟩ := free_mem.1 h2
    exact slices_apart hx hlt.ne (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hj') h1 h2
  · intro S hS'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hS'
    obtain ⟨hf, -⟩ := slice_fine hx hp
    have h0 : ((free c P m p).map fun n => sign p n * w n).sum = 0 := by
      rw [signed_sum hf w hw.1]
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
      have hlt : j < c.key.schema.chunks := by
        rw [← slices_length (x := x) (P := P) (m := m)]
        exact (List.getElem?_eq_some_iff.1 hj).1
      have h1 := hw.2 j hlt
      rw [ring_eq, ring_eq, hj] at h1
      simp only [Option.map_some, Option.getD_some] at h1
      rw [h1, sub_self]
    have h1 := chain_span (sign_sq p) (free c P m p) (free_nodup hf) (w.filter (· ∈ free c P m p))
      (fun n hn => by simp [hn]) (by
        rw [← h0]
        congr 1
        refine List.map_congr_left fun n hn => ?_
        rw [Finsupp.filter_apply_pos (· ∈ free c P m p) w hn])
    refine (Submodule.span_le.2 ?_ : _ ≤ W) h1
    rintro u ⟨v, v', h, rfl⟩
    exact inW _ (pair_small hx hp h)
  · intro w' h1 h2
    rw [← Finsupp.sum_single w']
    refine Submodule.sum_mem _ fun n hn => ?_
    have h3 : w' n ≠ 0 := Finsupp.mem_support_iff.1 hn
    have h4 : ¬ Taboo c x P m n := fun h => h3 (h2 n (hw.1 n h))
    have h5 : ∀ p ∈ Slices c x P m, ∀ o, n ∉ sliceLabels p o := fun p hp o h =>
      h3 (h1 _ (List.mem_map_of_mem hp) n (free_mem.2 ⟨⟨o, h⟩, h4⟩))
    have h6 : (Finsupp.single n (w' n) : Weight) = w' n • Finsupp.single n 1 := by simp
    rw [h6]
    exact W.smul_mem _ (inW _ (single_small hx h4 h5))

end main

/-- **One good sample gives every unit**, by vectors with small rows; `P1630.units_of_sample` without the locality. -/
theorem small_units (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (hc : c.Compilable)
    (hx : c.Realized x P m) (F F' : Finset (P881.Expr c)) (h1 : Unrelated c F x P m) (h1' : Unrelated c F' x P m)
    (h2 : RowsBy c x P m F fun q => ∃ t, q = .terminal t)
    (h3 : RowsBy c x P m F' fun q => ∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r)
    (hs : ∀ f : Fin 4, Straddles c x P m f) :
    Submodule.span ℤ (smallVectors c) = ⊤ := by
  have hc' : P876.Compilable c := (compilable_eq c).symm ▸ hc
  have hM : ∀ w ∈ even c x P m, (compiledProgram c).compile.M (coordinateCount c x P m w) = rowsCount c x P m w := by
    intro w hw
    rw [← program_eq]
    funext b q
    have ret : c.rows[b][q].isRetainedCoordinate = true →
        (P876.program c).compile.M (coordinateCount c x P m w) b q = rowsCount c x P m w b q :=
      fun h => retained_count c x P m hc' b q h w
    have use : ∀ {G : Finset (P881.Expr c)}, Unrelated c G x P m → (∃ e ∈ G,
        slotRowValue c.key x P m c.rows[b][q] =
          some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e) ∧
        ∀ w ∈ even c x P m, e.compile.first (coordinateCount c x P m w) = rowsCount c x P m w b q) →
        (P876.program c).compile.M (coordinateCount c x P m w) b q = rowsCount c x P m w b q := by
      rintro G hG ⟨e, he, hv, hw'⟩
      rw [program_eq, ← hw' w hw, ← first_of_value hc hx hG he b q hv]
      rfl
    cases hq : c.rows[b][q] with
    | outer _ | left _ | right _ => exact ret (by rw [hq]; rfl)
    | terminal t => exact use h1 (h2 b q ⟨t, hq⟩)
    | transport s t rev r => exact use h1' (h3 b q ⟨s, t, rev, r, .inl hq⟩)
    | threshold s t rev r => exact use h1' (h3 b q ⟨s, t, rev, r, .inr hq⟩)
  refine P553.span_top_of_units _ (units_of_order (fun l => birthRank c.key.requests x P m c.key.schema.first[l]) _ fun i => ?_)
  obtain ⟨w, hw, h5, h6⟩ := hs _ i rfl
  refine ⟨coordinateCount c x P m w, ?_, h5, h6⟩
  have h7 : Submodule.span ℤ (Small c x P m) ≤ (Submodule.span ℤ (smallVectors c)).comap (coordinateCount c x P m) := by
    refine Submodule.span_le.2 fun u hu => Submodule.subset_span fun b => ?_
    rw [hM u hu.1]
    exact hu.2 b
  exact h7 (even_le_small hx hw)

end CriticalFK.P1546
#print axioms CriticalFK.P1546.small_units
