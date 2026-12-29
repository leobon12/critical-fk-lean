import CriticalFK.P1335Defs

/-! P1335: a neutral mark does not keep the prefix discrepancy of a long thin ring at a value which it does not read. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

/-- A set of seeds all of whose sections in one coordinate are null is null (as `P1681.single_null`). -/
theorem section_null (q : SeedKey) {A : Set Seeds} (hA : MeasurableSet A)
    (h : ∀ u : Seeds, volume {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ Function.update u q s ∈ A} = 0) : seedsLaw A = 0 := by
  have : IsProbabilityMeasure seedLaw := P659.seed_probability
  let e : Option {p : SeedKey // p ≠ q} → SeedKey := fun o => o.elim q (·.val)
  have he : Function.Injective e := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (hb h.symm).elim
    · exact (ha h).elim
    · exact congrArg some (Subtype.ext h)
  let g : Seeds → ℝ × ({p : SeedKey // p ≠ q} → ℝ) := fun u => (u q, fun p => u p.val)
  have m1 : Measurable fun (u : Seeds) o => u (e o) := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have m2 : Measurable fun u : Option {p : SeedKey // p ≠ q} → ℝ => (u none, fun p => u (some p)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  have hg : Measurable g := m2.comp m1
  have hlaw : seedsLaw.map g = seedLaw.prod (Measure.infinitePi fun _ : {p : SeedKey // p ≠ q} => seedLaw) := by
    change seedsLaw.map ((fun u : Option {p : SeedKey // p ≠ q} → ℝ => (u none, fun p => u (some p))) ∘ fun (u : Seeds) o => u (e o)) = _
    rw [← Measure.map_map m2 m1, seedsLaw, P348.infinitePi_reindex seedLaw he]
    exact P480.split_none seedLaw
  let b : ℝ × ({p : SeedKey // p ≠ q} → ℝ) → Seeds := fun w p => if h : p ≠ q then w.2 ⟨p, h⟩ else w.1
  have hb : Measurable b := measurable_pi_iff.2 fun p => by
    by_cases h : p ≠ q
    · simp only [b, dite_eq_left h]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [b, dite_eq_right h]; exact measurable_fst
  have hbg : ∀ u, b (g u) = u := fun u => funext fun p => by
    by_cases h : p ≠ q
    · simp only [b, g, dite_eq_left h]
    · simp only [b, g, dite_eq_right h]; rw [not_not.1 h]
  have e1 : A = g ⁻¹' (b ⁻¹' A) := by ext u; simp only [mem_preimage, hbg]
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : {p : SeedKey // p ≠ q} => seedLaw) := inferInstance
  rw [e1, ← Measure.map_apply hg (hb hA), hlaw, Measure.prod_apply_symm (hb hA), lintegral_eq_zero_iff (measurable_measure_prodMk_right (hb hA))]
  refine .of_forall fun w => ?_
  change (volume.restrict (Ico (0:ℝ) 1)) _ = 0
  rw [Measure.restrict_apply ((hb hA).preimage measurable_prodMk_right)]
  refine measure_mono_null ?_ (h (b (0, w)))
  rintro s ⟨hs, hs'⟩
  refine ⟨hs', ?_⟩
  have e2 : Function.update (b (0, w)) q s = b (s, w) := by
    funext p
    by_cases hp : p = q
    · subst hp; simp [b]
    · simp [b, hp]
  rw [e2]; exact hs

/-- One size: the marks which cut at one level have measure at most (number of places)/(length). -/
theorem level_small {n : ℕ} {D : ℕ → ℤ} {c : ℤ} {lo hi : ℝ} (hlo : 0 ≤ lo) (hlt : lo < hi) (hn : 0 < n) :
    volume {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ ⌊(n:ℝ) * (lo + (hi - lo) * s)⌋₊ ≤ n ∧ D ⌊(n:ℝ) * (lo + (hi - lo) * s)⌋₊ = c} ≤
      ENNReal.ofReal ((((Finset.range (n + 1)).filter fun o => D o = c).card : ℝ) * (1 / (n * (hi - lo)))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ) * (hi - lo) := mul_pos hn' (sub_pos.2 hlt)
  have h1 : {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ ⌊(n:ℝ) * (lo + (hi - lo) * s)⌋₊ ≤ n ∧ D ⌊(n:ℝ) * (lo + (hi - lo) * s)⌋₊ = c} ⊆
      ⋃ o ∈ (Finset.range (n + 1)).filter fun o => D o = c,
        Icc (((o:ℝ) - n * lo) / (n * (hi - lo))) (((o:ℝ) - n * lo) / (n * (hi - lo)) + 1 / (n * (hi - lo))) := by
    rintro s ⟨hs, h2, h3⟩
    refine mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h2), h3⟩, ?_⟩
    have h4 : 0 ≤ (n:ℝ) * (lo + (hi - lo) * s) :=
      mul_nonneg hn'.le (add_nonneg hlo (mul_nonneg (sub_pos.2 hlt).le hs.1))
    have h5 := Nat.floor_le h4
    have h6 := Nat.lt_floor_add_one ((n:ℝ) * (lo + (hi - lo) * s))
    rw [← add_div]
    refine ⟨(div_le_iff₀ hd).2 (by linarith), (le_div_iff₀ hd).2 (by linarith)⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_Icc, add_sub_cancel_left]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Sections are null.** -/
theorem level_null {n : ℕ → ℕ} {D : ℕ → ℕ → ℤ} {c : ℕ → ℤ} {lo hi : ℝ} (hlo : 0 ≤ lo) (hlt : lo < hi) {P : ℕ → ℝ} {η : ℝ}
    (hη : 0 < η) (hP : ∀ᶠ j in atTop, 0 < P j) (hn : ∀ᶠ j in atTop, η * P j ≤ n j)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∀ c : ℤ, (((Finset.range (n j + 1)).filter fun o => D j o = c).card : ℝ) < ε * P j) :
    volume {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ ∀ᶠ j in atTop, ⌊(n j:ℝ) * (lo + (hi - lo) * s)⌋₊ ≤ n j ∧
      D j ⌊(n j:ℝ) * (lo + (hi - lo) * s)⌋₊ = c j} = 0 := by
  have hw := sub_pos.2 hlt
  have e : {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ ∀ᶠ j in atTop, ⌊(n j:ℝ) * (lo + (hi - lo) * s)⌋₊ ≤ n j ∧
      D j ⌊(n j:ℝ) * (lo + (hi - lo) * s)⌋₊ = c j} ⊆ ⋃ a : ℕ, {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ ∀ j ≥ a, ⌊(n j:ℝ) * (lo + (hi - lo) * s)⌋₊ ≤ n j ∧
      D j ⌊(n j:ℝ) * (lo + (hi - lo) * s)⌋₊ = c j} := by
    rintro s ⟨hs, h⟩
    obtain ⟨a, ha⟩ := eventually_atTop.1 h
    exact mem_iUnion.2 ⟨a, hs, ha⟩
  refine measure_mono_null e (measure_iUnion_null fun a => ?_)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hε' : (0:ℝ) < ε := hε
  obtain ⟨j, h1, h2, h3, h4⟩ := ((ht (ε * (η * (hi - lo))) (by positivity)).and_eventually
    (hP.and (hn.and (eventually_ge_atTop a)))).exists
  have h0 : (0:ℝ) < n j := lt_of_lt_of_le (by positivity) h3
  refine (measure_mono ?_).trans ((level_small (n := n j) (D := D j) (c := c j) hlo hlt (by exact_mod_cast h0)).trans ?_)
  · rintro s ⟨hs, h⟩; exact ⟨hs, h j h4⟩
  · rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    refine (h1 (c j)).le.trans ?_
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (ε:ℝ) * (hi - lo) by positivity)
    nlinarith

end CriticalFK.P1335
