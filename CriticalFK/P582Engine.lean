import CriticalFK.P420Weights
import Mathlib.MeasureTheory.Integral.Marginal

/-! Integration of a finite word in pieces: a function which does not read the
letters of a set `S` comes out of the integral over `S`. Then the nested
integration of a laminar family of shells, from the outermost one inwards. -/
noncomputable section
open MeasureTheory Function
open scoped BigOperators ENNReal
namespace CriticalFK.P582

variable {δ M ι : Type*} [Fintype δ] [DecidableEq δ]
  [Countable M] [MeasurableSpace M] [DiscreteMeasurableSpace M]

/-- `f` does not read the letters of `S`. -/
def Free {β : Type*} (S : Finset δ) (f : (δ → M) → β) : Prop :=
  ∀ x y : δ → M, (∀ m, m ∉ S → x m = y m) → f x = f y

omit [Fintype δ] [DecidableEq δ] [Countable M] [MeasurableSpace M]
  [DiscreteMeasurableSpace M] in
theorem Free.mono {β : Type*} {S T : Finset δ} {f : (δ → M) → β} (h : Free T f)
    (hs : S ⊆ T) : Free S f := fun x y hxy => h x y fun m hm => hxy m fun hm' => hm (hs hm')

omit [Fintype δ] [Countable M] [MeasurableSpace M] [DiscreteMeasurableSpace M] in
theorem Free.update {β : Type*} {S : Finset δ} {f : (δ → M) → β} (h : Free S f)
    (x : δ → M) (y : ∀ _ : S, M) : f (updateFinset x S y) = f x :=
  h _ _ fun m hm => by simp [updateFinset, hm]

variable (μ : Measure M) [IsProbabilityMeasure μ]

omit [Fintype δ] [Countable M] [DiscreteMeasurableSpace M] in
theorem lmarginal_free {S : Finset δ} {f : (δ → M) → ℝ≥0∞} (h : Free S f) :
    (∫⋯∫⁻_S, f ∂fun _ => μ) = f := by
  funext x
  simp [lmarginal, h.update]

theorem tower (S : Finset δ) (f : (δ → M) → ℝ≥0∞) :
    (∫⁻ x, (∫⋯∫⁻_S, f ∂fun _ => μ) x ∂Measure.pi fun _ => μ) =
      ∫⁻ x, f x ∂Measure.pi fun _ => μ := by
  refine lintegral_eq_of_lmarginal_eq S .of_discrete .of_discrete ?_
  exact lmarginal_free μ fun x y h => lmarginal_congr _ _ h

theorem step (S : Finset δ) {h g k : (δ → M) → ℝ≥0∞} (hh : Free S h)
    (hg : ∀ x, (∫⋯∫⁻_S, g ∂fun _ => μ) x ≤ k x) :
    (∫⁻ x, h x * g x ∂Measure.pi fun _ => μ) ≤ ∫⁻ x, h x * k x ∂Measure.pi fun _ => μ := by
  rw [← tower μ S]
  refine lintegral_mono fun x => ?_
  have : (∫⋯∫⁻_S, (fun x => h x * g x) ∂fun _ => μ) x =
      h x * (∫⋯∫⁻_S, g ∂fun _ => μ) x := by
    simp only [lmarginal, hh.update]
    exact lintegral_const_mul _ .of_discrete
  rw [this]
  exact mul_le_mul' le_rfl (hg x)

/-- Factors on disjoint sets of letters, in the presence of an outside factor. -/
theorem prod_le (s : Finset ι) (A : ι → Finset δ) (g : ι → (δ → M) → ℝ≥0∞) (c : ι → ℝ≥0∞)
    (hg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Free (A i) (g j))
    (hc : ∀ i ∈ s, ∀ x, (∫⋯∫⁻_A i, g i ∂fun _ => μ) x ≤ c i) :
    ∀ h : (δ → M) → ℝ≥0∞, (∀ i ∈ s, Free (A i) h) →
    (∫⁻ x, h x * ∏ i ∈ s, g i x ∂Measure.pi fun _ => μ) ≤
      (∏ i ∈ s, c i) * ∫⁻ x, h x ∂Measure.pi fun _ => μ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h _; simp
  | @insert a s ha ih =>
    intro h hh
    have h1 : Free (A a) fun x => h x * ∏ i ∈ s, g i x := by
      intro x y hxy
      dsimp only
      rw [hh a (by simp) x y hxy]
      congr 1
      exact Finset.prod_congr rfl fun i hi => hg a (by simp) i (by simp [hi])
        (fun he => ha (he ▸ hi)) x y hxy
    calc
      _ = ∫⁻ x, (h x * ∏ i ∈ s, g i x) * g a x ∂Measure.pi fun _ => μ := by
        simp_rw [Finset.prod_insert ha]
        exact lintegral_congr fun x => by ring
      _ ≤ ∫⁻ x, (h x * ∏ i ∈ s, g i x) * c a ∂Measure.pi fun _ => μ :=
        step μ (A a) h1 (hc a (by simp))
      _ = c a * ∫⁻ x, h x * ∏ i ∈ s, g i x ∂Measure.pi fun _ => μ := by
        rw [lintegral_mul_const _ .of_discrete, mul_comm]
      _ ≤ c a * ((∏ i ∈ s, c i) * ∫⁻ x, h x ∂Measure.pi fun _ => μ) :=
        mul_le_mul' le_rfl (ih (fun i hi j hj => hg i (by simp [hi]) j (by simp [hj]))
          (fun i hi => hc i (by simp [hi])) h fun i hi => hh i (by simp [hi]))
      _ = _ := by rw [Finset.prod_insert ha, mul_assoc]

section Forest
open scoped Classical
variable (below : ι → ι → Prop) (e s : ι → (δ → M) → ℝ)

/-- Upper bound of the oscillation in the core of `i`, reading only windows in `W`. -/
def coreSum (W : Finset ι) (i : ι) (x : δ → M) : ℝ :=
  e i x + ∑ j ∈ W.filter (below · i), (e j x + s j x)

def tops (W : Finset ι) : Finset ι := W.filter fun i => ∀ j ∈ W, ¬ below i j

variable {below e s}

omit [Fintype δ] [DecidableEq δ] [Countable M] [MeasurableSpace M]
  [DiscreteMeasurableSpace M] in
theorem coreSum_nonneg (he : ∀ i x, 0 ≤ e i x) (hs : ∀ i x, 0 ≤ s i x) (W : Finset ι)
    (i : ι) (x : δ → M) : 0 ≤ coreSum below e s W i x :=
  add_nonneg (he i x) (Finset.sum_nonneg fun j _ => add_nonneg (he j x) (hs j x))

omit [Fintype δ] [DecidableEq δ] [Countable M] [MeasurableSpace M]
  [DiscreteMeasurableSpace M] in
/-- The core of a window with least level is covered by the outermost windows in it. -/
theorem coreSum_le (he : ∀ i x, 0 ≤ e i x) (hs : ∀ i x, 0 ≤ s i x) {lvl : ι → ℕ}
    (hl : ∀ i j, below i j → lvl j < lvl i)
    (ht : ∀ i j k, below i j → below j k → below i k)
    (hf : ∀ i j k, below i j → below i k → j = k ∨ below j k ∨ below k j)
    {W : Finset ι} {j : ι} (hmin : ∀ i ∈ W, lvl j ≤ lvl i) (x : δ → M) :
    coreSum below e s W j x ≤ e j x +
      ∑ c ∈ (tops below (W.erase j)).filter (below · j),
        (coreSum below e s (W.erase j) c x + s c x) := by
  unfold coreSum
  refine add_le_add le_rfl ?_
  set ch := (tops below (W.erase j)).filter (below · j)
  let f : ι → ℝ := fun i => e i x + s i x
  have hf0 (i) : 0 ≤ f i := add_nonneg (he i x) (hs i x)
  have hcov : ∀ i ∈ W.filter (below · j), ∃ c ∈ ch, i = c ∨ below i c := by
    intro i hi
    obtain ⟨hiW, hij⟩ := Finset.mem_filter.mp hi
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ (hl _ _ hij)
    obtain ⟨c, hc, hcm⟩ := Finset.exists_min_image
      ((W.erase j).filter fun k => i = k ∨ below i k) lvl
      ⟨i, by simp [hne, hiW]⟩
    obtain ⟨hcW, hc⟩ := Finset.mem_filter.mp hc
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcW, fun k hk hck => ?_⟩, ?_⟩, hc⟩
    · have hik : below i k := by
        rcases hc with rfl | hc
        · exact hck
        · exact ht _ _ _ hc hck
      have := hcm k (Finset.mem_filter.mpr ⟨hk, .inr hik⟩)
      have := hl _ _ hck
      omega
    · rcases hc with rfl | hc
      · exact hij
      · rcases hf _ _ _ hc hij with h | h | h
        · exact absurd h (Finset.ne_of_mem_erase hcW)
        · exact h
        · have := hl _ _ h
          have := hmin c (Finset.mem_of_mem_erase hcW)
          omega
  have hB (c) (hc : c ∈ ch) : e c x + ∑ i ∈ (W.erase j).filter (below · c), f i + s c x =
      ∑ i ∈ (W.erase j).filter (fun i => i = c ∨ below i c), f i := by
    have hcW : c ∈ W.erase j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
    have : (W.erase j).filter (fun i => i = c ∨ below i c) =
        insert c ((W.erase j).filter (below · c)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h, h' | h'⟩ <;> simp [*]
      · rintro (rfl | ⟨h, h'⟩) <;> simp [*]
    rw [this, Finset.sum_insert]
    · simp only [f]; ring
    · intro h
      exact lt_irrefl _ (hl _ _ (Finset.mem_filter.mp h).2)
  calc
    _ = ∑ i ∈ W.filter (below · j), f i := rfl
    _ ≤ ∑ i ∈ W.filter (below · j), ∑ c ∈ ch, if i = c ∨ below i c then f i else 0 := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨c, hc, hic⟩ := hcov i hi
      refine le_trans (by rw [ite_eq_left hic]) (Finset.single_le_sum
        (f := fun c => if i = c ∨ below i c then f i else 0) (fun c _ => ?_) hc)
      split_ifs <;> simp [hf0]
    _ = ∑ c ∈ ch, ∑ i ∈ (W.filter (below · j)).filter (fun i => i = c ∨ below i c), f i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ c ∈ ch, ∑ i ∈ (W.erase j).filter (fun i => i = c ∨ below i c), f i := by
      refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun i _ _ => hf0 i
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase] at hi ⊢
      refine ⟨⟨?_, hi.1.1⟩, hi.2⟩
      rintro rfl
      exact lt_irrefl _ (hl _ _ hi.1.2)
    _ = _ := Finset.sum_congr rfl fun c hc => (hB c hc).symm

/-- Nested integration of all shells, with everything else held fixed: each window
is charged once, and passes one fractional weight to each window directly inside. -/
theorem forest {lvl : ι → ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (he : ∀ i x, 0 ≤ e i x) (hs : ∀ i x, 0 ≤ s i x)
    (hl : ∀ i j, below i j → lvl j < lvl i)
    (ht : ∀ i j k, below i j → below j k → below i k)
    (hf : ∀ i j k, below i j → below i k → j = k ∨ below j k ∨ below k j)
    (S : ι → Finset δ) (T : ι → ℝ → (δ → M) → Prop) (P P' : ι → ℝ) (G : ι → ℝ≥0∞)
    (hP : ∀ i, 0 < P i) (hP' : ∀ i, 0 < P' i) (hPP : ∀ i j, below i j → P i ≤ P' j)
    (heS : ∀ i j, Free (S i) (e j)) (hsS : ∀ i j, i ≠ j → Free (S i) (s j))
    (hTS : ∀ i j, i ≠ j → ∀ d, Free (S i) (T j d))
    (hloc : ∀ i x d, 0 ≤ d → (∫⋯∫⁻_S i, (fun y => if T i d y then
      S22.momentWeight θ (d + s i y) (P i) else 0) ∂fun _ => μ) x ≤
        G i * S22.momentWeight θ d (P' i)) (W : Finset ι) :
    ∀ h : (δ → M) → ℝ≥0∞, (∀ i, Free (S i) h) →
    (∫⁻ x, h x * ((∏ i ∈ W, if T i (coreSum below e s W i x) x then 1 else 0) *
      ∏ i ∈ tops below W, S22.momentWeight θ (coreSum below e s W i x + s i x) (P i))
        ∂Measure.pi fun _ => μ) ≤
      (∏ i ∈ W, G i) * ∫⁻ x, h x * ∏ i ∈ W, S22.momentWeight θ (e i x) (P' i)
        ∂Measure.pi fun _ => μ := by
  induction W using Finset.strongInduction with
  | H W ih =>
  intro h hh
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp [tops]
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image W lvl hne
  have hnot (i) (hi : i ∈ W) : ¬ below j i := fun hb => by
    have := hl _ _ hb; have := hmin i hi; omega
  have hD (i) (hi : i ∈ W) (x) : coreSum below e s W i x = coreSum below e s (W.erase j) i x := by
    unfold coreSum
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun hk => ⟨⟨?_, hk.1⟩, hk.2⟩, fun hk => ⟨hk.1.2, hk.2⟩⟩
    rintro rfl
    exact hnot i hi hk.2
  have hDfree (i) : Free (S j) (coreSum below e s (W.erase j) i) := by
    intro x y hxy
    unfold coreSum
    rw [heS j i x y hxy]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [heS j k x y hxy, hsS j k (Ne.symm (Finset.ne_of_mem_erase (Finset.mem_filter.mp hk).1))
      x y hxy]
  have hjt : j ∈ tops below W := Finset.mem_filter.mpr ⟨hj, hnot⟩
  let D := fun i => coreSum below e s (W.erase j) i
  let A : (δ → M) → ℝ≥0∞ := fun x => h x * ((∏ i ∈ W.erase j, if T i (D i x) x then 1 else 0) *
    ∏ i ∈ (tops below W).erase j, S22.momentWeight θ (D i x + s i x) (P i))
  have hA : Free (S j) A := by
    intro x y hxy
    dsimp only [A, D]
    rw [hh j x y hxy]
    congr 2
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hT : T i (coreSum below e s (W.erase j) i x) x =
          T i (coreSum below e s (W.erase j) i y) y := by
        rw [hDfree i x y hxy]
        exact hTS j i (Ne.symm (Finset.ne_of_mem_erase hi)) _ x y hxy
      simp only [hT]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [hDfree i x y hxy, hsS j i (Ne.symm (Finset.ne_of_mem_erase hi)) x y hxy]
  have h1 : ∀ x, h x * ((∏ i ∈ W, if T i (coreSum below e s W i x) x then 1 else 0) *
      ∏ i ∈ tops below W, S22.momentWeight θ (coreSum below e s W i x + s i x) (P i)) =
      A x * if T j (D j x) x then S22.momentWeight θ (D j x + s j x) (P j) else 0 := by
    intro x
    have e1 : (∏ i ∈ W, if T i (coreSum below e s W i x) x then (1:ℝ≥0∞) else 0) =
        ∏ i ∈ W, if T i (D i x) x then 1 else 0 :=
      Finset.prod_congr rfl fun i hi => by rw [hD i hi]
    have e2 : (∏ i ∈ tops below W, S22.momentWeight θ (coreSum below e s W i x + s i x) (P i)) =
        ∏ i ∈ tops below W, S22.momentWeight θ (D i x + s i x) (P i) :=
      Finset.prod_congr rfl fun i hi => by rw [hD i (Finset.mem_filter.mp hi).1]
    rw [e1, e2, ← Finset.mul_prod_erase W _ hj, ← Finset.mul_prod_erase _ _ hjt]
    dsimp only [A]
    by_cases hT : T j (D j x) x
    · simp only [hT, ite_true]; ring
    · simp [hT]
  have h2 : ∀ x, (∫⋯∫⁻_S j, (fun y => if T j (D j y) y then
      S22.momentWeight θ (D j y + s j y) (P j) else 0) ∂fun _ => μ) x ≤
        G j * S22.momentWeight θ (D j x) (P' j) := by
    intro x
    refine le_trans (le_of_eq ?_) (hloc j x (D j x) (coreSum_nonneg he hs _ _ _))
    simp only [lmarginal]
    refine lintegral_congr fun y => ?_
    have hu : D j (updateFinset x (S j) y) = D j x := (hDfree j).update x y
    simp only [hu]
  have h3 : ∀ x, A x * (G j * S22.momentWeight θ (D j x) (P' j)) ≤
      G j * ((h x * S22.momentWeight θ (e j x) (P' j)) *
        ((∏ i ∈ W.erase j, if T i (D i x) x then 1 else 0) *
        ∏ i ∈ tops below (W.erase j), S22.momentWeight θ (D i x + s i x) (P i))) := by
    intro x
    set ch := (tops below (W.erase j)).filter (below · j) with hch
    have hDs (i) : 0 ≤ D i x + s i x := add_nonneg (coreSum_nonneg he hs _ _ _) (hs i x)
    have hw : S22.momentWeight θ (D j x) (P' j) ≤ S22.momentWeight θ (e j x) (P' j) *
        ∏ c ∈ ch, S22.momentWeight θ (D c x + s c x) (P c) := by
      have hle : D j x ≤ e j x + ∑ c ∈ ch, (D c x + s c x) := by
        have := coreSum_le he hs hl ht hf hmin x
        rwa [hD j hj] at this
      refine (P419.weight_mono hθ.le (coreSum_nonneg he hs _ _ _) hle (hP' j)).trans ?_
      refine (P420.weight_add hθ.le hθ1 (he j x) (Finset.sum_nonneg fun c _ => hDs c)
        (hP' j)).trans (mul_le_mul' le_rfl ?_)
      refine (P420.weight_sum ch _ hθ hθ1 (fun c _ => hDs c) (hP' j)).trans ?_
      exact Finset.prod_le_prod fun c hc => P419.weight_scale hθ.le (hDs c) (hP c)
        (hPP c j (Finset.mem_filter.mp hc).2)
    have hsub : (∏ i ∈ (tops below W).erase j, S22.momentWeight θ (D i x + s i x) (P i)) *
        ∏ c ∈ ch, S22.momentWeight θ (D c x + s c x) (P c) ≤
        ∏ i ∈ tops below (W.erase j), S22.momentWeight θ (D i x + s i x) (P i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (tops below (W.erase j)) (below · j), mul_comm]
      refine mul_le_mul' le_rfl (Finset.prod_le_prod_of_subset_of_one_le ?_
        fun i _ _ => P420.weight_one_le (hDs i) (hP i))
      intro i hi
      obtain ⟨hij, hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨hiW, hi⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hij, hiW⟩,
        fun k hk => hi k (Finset.mem_of_mem_erase hk)⟩, hi j hj⟩
    dsimp only [A]
    calc
      _ ≤ h x * ((∏ i ∈ W.erase j, if T i (D i x) x then 1 else 0) *
          ∏ i ∈ (tops below W).erase j, S22.momentWeight θ (D i x + s i x) (P i)) *
          (G j * (S22.momentWeight θ (e j x) (P' j) *
            ∏ c ∈ ch, S22.momentWeight θ (D c x + s c x) (P c))) := by gcongr
      _ = G j * ((h x * S22.momentWeight θ (e j x) (P' j)) *
        ((∏ i ∈ W.erase j, if T i (D i x) x then 1 else 0) *
          ((∏ i ∈ (tops below W).erase j, S22.momentWeight θ (D i x + s i x) (P i)) *
            ∏ c ∈ ch, S22.momentWeight θ (D c x + s c x) (P c)))) := by ring
      _ ≤ _ := by gcongr
  have h4 := ih (W.erase j) (Finset.erase_ssubset hj)
    (fun x => h x * S22.momentWeight θ (e j x) (P' j)) (fun i x y hxy => by
      dsimp only
      rw [hh i x y hxy, heS i j x y hxy])
  calc
    _ = ∫⁻ x, A x * (if T j (D j x) x then S22.momentWeight θ (D j x + s j x) (P j) else 0)
        ∂Measure.pi fun _ => μ := lintegral_congr h1
    _ ≤ _ := step μ (S j) hA h2
    _ ≤ _ := lintegral_mono h3
    _ = G j * _ := lintegral_const_mul _ .of_discrete
    _ ≤ G j * _ := mul_le_mul' le_rfl h4
    _ = _ := by
      rw [← Finset.mul_prod_erase W _ hj, ← mul_assoc]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [← Finset.mul_prod_erase W _ hj, mul_assoc]

end Forest
end CriticalFK.P582
