import CriticalFK.P182Law

/-! The selected pair of equal occurrences between two arcs keeps a fresh inner disk;
its further equal pairs bound the probability of any equality. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P182
open S03 S09

def eqEvent (p i j : ℕ) : Set (Disk p) := {D | boundaryEqual D i j}

/-- `(i,j)` is the pair with least first and then greatest second index. -/
def selEvent (p : ℕ) (I J : Finset ℕ) (i j : ℕ) : Set (Disk p) :=
  {D | boundaryEqual D i j ∧ (∀ i' ∈ I, ∀ j' ∈ J, boundaryEqual D i' j' → i ≤ i') ∧
    ∀ j' ∈ J, boundaryEqual D i j' → j' ≤ j}

theorem sel_unique {p : ℕ} {I J : Finset ℕ} {i j i' j' : ℕ} (hi : i ∈ I) (hj : j ∈ J)
    (hi' : i' ∈ I) (hj' : j' ∈ J) {D : Disk p} (h : D ∈ selEvent p I J i j)
    (h' : D ∈ selEvent p I J i' j') : i = i' ∧ j = j' := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨a', b', c'⟩ := h'
  obtain rfl : i = i' := le_antisymm (b _ hi' _ hj' a') (b' _ hi _ hj a)
  exact ⟨rfl, le_antisymm (c' _ hj a) (c _ hj' a')⟩

theorem sel_exists {p : ℕ} {I J : Finset ℕ} {D : Disk p}
    (h : ∃ i ∈ I, ∃ j ∈ J, boundaryEqual D i j) : ∃ i ∈ I, ∃ j ∈ J, D ∈ selEvent p I J i j := by
  obtain ⟨i₀, hi₀, j₀, hj₀, h₀⟩ := h
  obtain ⟨i, hi, hmin⟩ := (I.filter fun i => ∃ j ∈ J, boundaryEqual D i j).exists_min_image id
    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, j₀, hj₀, h₀⟩⟩
  obtain ⟨hi, j₁, hj₁, h₁⟩ := Finset.mem_filter.mp hi
  obtain ⟨j, hj, hmax⟩ := (J.filter fun j => boundaryEqual D i j).exists_max_image id
    ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, h₁⟩⟩
  obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
  exact ⟨i, hi, j, hj, he, fun i' hi' j' hj' h => hmin i' (Finset.mem_filter.mpr ⟨hi', j', hj', h⟩),
    fun j' hj' h => hmax j' (Finset.mem_filter.mpr ⟨hj', h⟩)⟩

section
variable (H : CriticalFinite)
include H

theorem equal_real {p i j : ℕ} (hij : i < j) (hj : j < p) :
    (criticalDisk p).real (eqEvent p i j) = f (j - i) * f (p - (j - i)) / f p := by
  have h := equal_prob H (p := p) (i := i) (d := j - i) (j := j) (by omega) (by omega) (by omega)
    (by rw [Nat.add_sub_cancel' hij.le, Nat.mod_eq_of_lt hj])
  unfold Measure.real eqEvent
  rw [h, ENNReal.toReal_ofReal (div_pos (mul_pos (f_pos H _) (f_pos H _)) (f_pos H _)).le]

/-- Freshness of the inner disk at the selected pair. -/
theorem sel_inner {p : ℕ} {I J : Finset ℕ} (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j ∧ j < p)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ J) {s t : ℕ} (hst : s < t) (ht : t < j - i) :
    (criticalDisk p).real (selEvent p I J i j ∩ eqEvent p (i + s) (i + t)) =
      (criticalDisk p).real (selEvent p I J i j) *
        (f (t - s) * f (j - i - (t - s)) / f (j - i)) := by
  have hij := hIJ i hi j hj
  have := criticalDisk_prob H (j - i)
  obtain ⟨cut, hc⟩ := exists_diskCut (p := p) (i := i) (d := j - i) (j := j) (by omega) (by omega)
    (by omega) (by rw [Nat.add_sub_cancel' hij.1.le, Nat.mod_eq_of_lt hij.2])
  have h1 : selEvent p I J i j = {D | ∃ h : boundaryEqual D i j,
      (cut ⟨D, h⟩).1 ∈ (univ : Set (Disk (j - i))) ∧ (cut ⟨D, h⟩).2 ∈ exterior I J i j} := by
    ext D
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, trivial, (selection_iff I J hIJ hi hj D _ (hc ⟨D, h⟩)).mp h'⟩
    · rintro ⟨h, -, h'⟩
      exact ⟨h, (selection_iff I J hIJ hi hj D _ (hc ⟨D, h⟩)).mpr h'⟩
  have h2 : selEvent p I J i j ∩ eqEvent p (i + s) (i + t) = {D | ∃ h : boundaryEqual D i j,
      (cut ⟨D, h⟩).1 ∈ eqEvent (j - i) s t ∧ (cut ⟨D, h⟩).2 ∈ exterior I J i j} := by
    rw [h1]
    ext D
    constructor
    · rintro ⟨⟨h, -, h'⟩, h''⟩
      exact ⟨h, ((hc ⟨D, h⟩).inner s t (by omega) ht).mp h'', h'⟩
    · rintro ⟨h, h'', h'⟩
      exact ⟨⟨h, trivial, h'⟩, ((hc ⟨D, h⟩).inner s t (by omega) ht).mpr h''⟩
  rw [← equal_real H hst ht, h2, h1]
  unfold Measure.real
  rw [cut_prob H (by omega) cut hc, cut_prob H (by omega) cut hc, measure_univ]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_one]
  ring

/-- Pairs which stay separated by the fraction `δ`. -/
def farPairs (p : ℕ) (δ : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range p) ×ˢ (Finset.range p)).filter fun x =>
    x.1 < x.2 ∧ δ * p ≤ (x.2 : ℝ) - x.1 ∧ δ * p ≤ (p : ℝ) - ((x.2 : ℝ) - x.1)

theorem sel_count {p m : ℕ} {δ L : ℝ} {I J : Finset ℕ} (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j ∧ j < p)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ J) (h1 : δ * p + m ≤ (j : ℝ) - i)
    (h2 : δ * p ≤ (p : ℝ) - ((j : ℝ) - i)) (hm : 2 * m ≤ j - i) (hm1 : 1 ≤ m)
    (hL : L ≤ ∑ k ∈ Finset.Ico 2 (m + 1), ((k : ℝ) - 1) * (f k * f (j - i - k) / f (j - i))) :
    (criticalDisk p).real (selEvent p I J i j) * L ≤
      ∑ x ∈ farPairs p δ, (criticalDisk p).real (selEvent p I J i j ∩ eqEvent p x.1 x.2) := by
  have hij := hIJ i hi j hj
  have := criticalDisk_prob H p
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.Ico 2 (m + 1)).sigma fun k => Finset.Ico 1 k
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun y => (i + y.2, i + (j - i - y.1 + y.2))
  have hT : ∀ y ∈ T, (2 ≤ y.1 ∧ y.1 ≤ m) ∧ 1 ≤ y.2 ∧ y.2 < y.1 := by
    intro y hy
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.mp hy
    rw [Finset.mem_Ico] at h3 h4
    exact ⟨⟨h3.1, by omega⟩, h4⟩
  have hinj : Set.InjOn φ T := by
    intro y hy z hz h
    have hy' := hT y hy
    have hz' := hT z hz
    obtain ⟨y1, y2⟩ := y
    obtain ⟨z1, z2⟩ := z
    simp only [φ, Prod.mk.injEq] at h hy' hz'
    obtain rfl : y2 = z2 := by omega
    obtain rfl : y1 = z1 := by omega
    rfl
  have hsub : T.image φ ⊆ farPairs p δ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := hT y hy
    have hc : ((i + (j - i - y.1 + y.2) : ℕ) : ℝ) - ((i + y.2 : ℕ) : ℝ) = (j : ℝ) - i - y.1 := by
      rw [show i + (j - i - y.1 + y.2) = j + y.2 - y.1 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    have hle : (y.1 : ℝ) ≤ m := by exact_mod_cast hy'.1.2
    have h0 : (0 : ℝ) ≤ y.1 := Nat.cast_nonneg _
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, ?_, ?_, ?_⟩
    · change i + y.2 < p; omega
    · change i + (j - i - y.1 + y.2) < p; omega
    · change i + y.2 < i + (j - i - y.1 + y.2); omega
    · change _ ≤ ((i + (j - i - y.1 + y.2) : ℕ) : ℝ) - ((i + y.2 : ℕ) : ℝ); rw [hc]; linarith
    · change _ ≤ (p : ℝ) - (((i + (j - i - y.1 + y.2) : ℕ) : ℝ) - ((i + y.2 : ℕ) : ℝ))
      rw [hc]; linarith
  calc _ ≤ (criticalDisk p).real (selEvent p I J i j) *
        ∑ k ∈ Finset.Ico 2 (m + 1), ((k : ℝ) - 1) * (f k * f (j - i - k) / f (j - i)) := by gcongr
    _ = ∑ y ∈ T, (criticalDisk p).real (selEvent p I J i j) *
          (f y.1 * f (j - i - y.1) / f (j - i)) := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := (Finset.mem_Ico.mp hk).1
        dsimp only
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]
        push_cast; ring
    _ = ∑ y ∈ T, (criticalDisk p).real (selEvent p I J i j ∩ eqEvent p (φ y).1 (φ y).2) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy' := hT y hy
        rw [sel_inner H hIJ hi hj (s := y.2) (t := j - i - y.1 + y.2) (by omega) (by omega),
          show j - i - y.1 + y.2 - y.2 = j - i - y.1 by omega,
          show j - i - (j - i - y.1) = y.1 by omega, mul_comm (f y.1)]
    _ = ∑ x ∈ T.image φ, (criticalDisk p).real (selEvent p I J i j ∩ eqEvent p x.1 x.2) :=
        (Finset.sum_image (f := fun x : ℕ × ℕ =>
          (criticalDisk p).real (selEvent p I J i j ∩ eqEvent p x.1 x.2)) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => measureReal_nonneg

/-- Any equality between the two arcs costs the expected number of separated pairs. -/
theorem arcs_bound {p m : ℕ} {δ L : ℝ} {I J : Finset ℕ} (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j ∧ j < p)
    (h1 : ∀ i ∈ I, ∀ j ∈ J, δ * p + m ≤ (j : ℝ) - i)
    (h2 : ∀ i ∈ I, ∀ j ∈ J, δ * p ≤ (p : ℝ) - ((j : ℝ) - i))
    (hm : ∀ i ∈ I, ∀ j ∈ J, 2 * m ≤ j - i) (hm1 : 1 ≤ m) (hL0 : 0 ≤ L)
    (hL : ∀ d, 2 * m ≤ d →
      L ≤ ∑ k ∈ Finset.Ico 2 (m + 1), ((k : ℝ) - 1) * (f k * f (d - k) / f d)) :
    (criticalDisk p).real {D | ∃ i ∈ I, ∃ j ∈ J, boundaryEqual D i j} * L ≤
      ∑ x ∈ farPairs p δ, (criticalDisk p).real (eqEvent p x.1 x.2) := by
  have := criticalDisk_prob H p
  have hsub : {D | ∃ i ∈ I, ∃ j ∈ J, boundaryEqual D i j} ⊆
      ⋃ y ∈ I ×ˢ J, selEvent p I J y.1 y.2 := by
    intro D hD
    obtain ⟨i, hi, j, hj, h⟩ := sel_exists hD
    exact mem_iUnion₂.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, h⟩
  calc _ ≤ (∑ y ∈ I ×ˢ J, (criticalDisk p).real (selEvent p I J y.1 y.2)) * L := by
        gcongr
        exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ y ∈ I ×ˢ J, ∑ x ∈ farPairs p δ,
          (criticalDisk p).real (selEvent p I J y.1 y.2 ∩ eqEvent p x.1 x.2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hy
        exact sel_count H hIJ hi hj (h1 _ hi _ hj) (h2 _ hi _ hj) (hm _ hi _ hj) hm1
          (hL _ (hm _ hi _ hj))
    _ = ∑ x ∈ farPairs p δ, ∑ y ∈ I ×ˢ J,
          (criticalDisk p).real (selEvent p I J y.1 y.2 ∩ eqEvent p x.1 x.2) := Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← measureReal_biUnion_finset]
        · exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)
        · intro y hy z hz hyz
          refine disjoint_left.mpr fun D hD hD' => hyz ?_
          obtain ⟨a, b⟩ := Finset.mem_product.mp hy
          obtain ⟨a', b'⟩ := Finset.mem_product.mp hz
          obtain ⟨e1, e2⟩ := sel_unique a b a' b' hD.1 hD'.1
          exact Prod.ext e1 e2
        · exact fun _ _ => MeasurableSpace.measurableSet_top
end
end CriticalFK.P182
