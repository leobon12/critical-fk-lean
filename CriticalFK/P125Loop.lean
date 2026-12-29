import CriticalFK.P125Cross
import LQGMetric.Metric.InternalLimitC

/-! P125. Lengths of `S06` for a continuous metric are the lengths of the library; a finite chain
of paths is covered by one loop; the winding cost is at most three times the sum of the lengths
of four strip crossings. -/

noncomputable section
open Set Topology LQGMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace CriticalFK.P125

/-- The extended distance of a continuous metric. -/
def ext (d : ContMetric) (u v : ℂ) : ℝ≥0∞ := ENNReal.ofReal (d.1 (u, v))

theorem length_ext (d : ContMetric) (p : ℝ → ℂ) (a b : ℝ) :
    S06.length (ext d) p a b = d.len p a b := by
  have e : ∀ u v, ext d u v = edist (d.pt u) (d.pt v) := fun u v => (ContMetric.edist_pt d u v).symm
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    have hm : Monotone fun i => t (min i n) := fun i j hij => ht (min_le_min_right n hij)
    have hmem : ∀ i, t (min i n) ∈ Icc a b := fun i =>
      ⟨h0 ▸ ht (Nat.zero_le _), hn ▸ ht (min_le_right _ _)⟩
    refine le_trans (le_of_eq ?_) (eVariationOn.sum_le (f := d.pt ∘ p) (n := n) hm hmem)
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [min_eq_left (by omega), min_eq_left (by omega), e, edist_comm]; rfl
  · unfold ContMetric.len
    rw [curveLength_eq_partitionLengthSup]
    refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    refine le_iSup_of_le n (le_iSup_of_le (fun i => t (min i n)) (le_iSup_of_le ?_
      (le_iSup_of_le (by simpa using h0) (le_iSup_of_le (by simpa using hn) ?_))))
    · exact fun i j hij => ht.monotoneOn (mem_Iic.2 (min_le_right _ _)) (mem_Iic.2 (min_le_right _ _))
        (min_le_min_right n hij)
    · refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
      rw [Finset.mem_range] at hi
      simp only [min_eq_left (show i ≤ n by omega), min_eq_left (show i + 1 ≤ n by omega)]
      rw [e, edist_comm]; rfl

section Cover
variable {X : Type*} [PseudoEMetricSpace X]

/-- A curve on `[a, b]` as a path with the same image and length. -/
lemma exists_path {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hP : Continuous P) :
    ∃ γ : Path (P a) (P b), pathLength γ = curveLength P a b ∧ range γ = P '' Icc a b := by
  let φ : ℝ → ℝ := fun t => a + t * (b - a)
  have hφ : Continuous φ := by fun_prop
  have hm : Monotone φ := fun s t hst => by simp only [φ]; nlinarith [sub_nonneg.2 hab]
  have hi : φ '' Icc 0 1 = Icc a b := by
    have := hφ.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotoneOn (Icc 0 1))
    simpa [φ] using this
  let γ : Path (P a) (P b) :=
    { toFun := fun t => P (φ t)
      continuous_toFun := hP.comp (hφ.comp continuous_subtype_val)
      source' := by simp [φ]
      target' := by simp [φ] }
  refine ⟨γ, ?_, ?_⟩
  · unfold pathLength
    rw [curveLength_congr (Q := P ∘ φ) (fun t ht => by simp [γ, Path.extend_apply _ ht]),
      curveLength_comp_of_monotoneOn P (hm.monotoneOn _) hi]
  · rw [← hi, image_image]
    ext x
    exact ⟨fun ⟨t, h⟩ => ⟨t, t.2, h⟩, fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩⟩

/-- `I` is covered by a loop of length at most `ℓ` from each of its points. -/
def Cov (I : Set X) (ℓ : ℝ≥0∞) : Prop := ∀ x ∈ I, ∃ γ : Path x x, range γ = I ∧ pathLength γ ≤ ℓ

lemma range_trans {x y z : X} (γ : Path x y) (γ' : Path y z) :
    range (γ.trans γ') = range γ ∪ range γ' := Path.trans_range γ γ'

lemma cov_path {P : ℝ → X} (hP : Continuous P) :
    Cov (P '' Icc 0 1) (3 * curveLength P 0 1) := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨a, ha, ha'⟩ := exists_path ht.1 hP
  obtain ⟨b, hb, hb'⟩ := exists_path ht.2 hP
  obtain ⟨c, hc, hc'⟩ := exists_path (zero_le_one' ℝ) hP
  refine ⟨(b.trans c.symm).trans a, ?_, ?_⟩
  · rw [range_trans, range_trans, Path.symm_range, ha', hb', hc']
    have h1 : P '' Icc t 1 ⊆ P '' Icc 0 1 := image_mono (Icc_subset_Icc ht.1 le_rfl)
    have h2 : P '' Icc 0 t ⊆ P '' Icc 0 1 := image_mono (Icc_subset_Icc le_rfl ht.2)
    rw [union_eq_self_of_subset_left h1, union_eq_self_of_subset_right h2]
  · rw [pathLength_trans, pathLength_trans, pathLength_symm, ha, hb, hc]
    have h1 : curveLength P t 1 ≤ curveLength P 0 1 := curveLength_mono P ht.1 le_rfl
    have h2 : curveLength P 0 t ≤ curveLength P 0 1 := curveLength_mono P le_rfl ht.2
    calc _ ≤ curveLength P 0 1 + curveLength P 0 1 + curveLength P 0 1 := by gcongr
      _ = _ := by ring

lemma cov_aux {I J : Set X} {ℓ m : ℝ≥0∞} (hI : Cov I ℓ) (hJ : Cov J m) {c : X} (hcI : c ∈ I)
    (hcJ : c ∈ J) {x : X} (hx : x ∈ I) :
    ∃ γ : Path x x, range γ = I ∪ J ∧ pathLength γ ≤ ℓ + m := by
  obtain ⟨γ, hγ, hl⟩ := hI x hx
  obtain ⟨δ, hδ, hm⟩ := hJ c hcJ
  obtain ⟨t, rfl⟩ : c ∈ range γ := hγ ▸ hcI
  obtain ⟨a, ha, ha'⟩ := exists_path t.2.1 γ.continuous_extend
  obtain ⟨b, hb, hb'⟩ := exists_path t.2.2 γ.continuous_extend
  have et : γ.extend t = γ t := γ.extend_apply t.2
  let a' : Path x (γ t) := a.cast γ.extend_zero.symm et.symm
  let b' : Path (γ t) x := b.cast et.symm γ.extend_one.symm
  have hr : range γ = γ.extend '' Icc 0 1 := by
    ext y
    exact ⟨fun ⟨s, h⟩ => ⟨s, s.2, by rw [γ.extend_apply s.2]; exact h⟩,
      fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, by rw [← γ.extend_apply hs]; exact h⟩⟩
  refine ⟨(a'.trans δ).trans b', ?_, ?_⟩
  · rw [range_trans, range_trans, hδ]
    have h1 : range a' = γ.extend '' Icc 0 t := ha'
    have h2 : range b' = γ.extend '' Icc t 1 := hb'
    rw [h1, h2, ← hγ, hr, ← Icc_union_Icc_eq_Icc t.2.1 t.2.2, image_union]
    ext y; simp only [mem_union]; tauto
  · have h1 : pathLength a' = curveLength γ.extend 0 t := ha
    have h2 : pathLength b' = curveLength γ.extend t 1 := hb
    rw [pathLength_trans, pathLength_trans, h1, h2, add_right_comm,
      curveLength_add _ t.2.1 t.2.2]
    exact add_le_add hl hm

lemma Cov.union {I J : Set X} {ℓ m : ℝ≥0∞} (hI : Cov I ℓ) (hJ : Cov J m)
    (h : (I ∩ J).Nonempty) : Cov (I ∪ J) (ℓ + m) := by
  obtain ⟨c, h1, h2⟩ := h
  rintro x (hx | hx)
  · exact cov_aux hI hJ h1 h2 hx
  · rw [union_comm, add_comm]; exact cov_aux hJ hI h2 h1 hx

end Cover

/-- The round annulus of the winding cost. -/
def ann (z : ℂ) (r : ℝ) : Set ℂ := {w | r < dist w z ∧ dist w z < 2 * r}

/-- The frame of the `k`-th side of the ring. -/
def fr (r : ℝ) (k : Fin 4) : ℂ := (-Complex.I) ^ (k : ℕ) * r

lemma fr_ne {r : ℝ} (hr : 0 < r) (k : Fin 4) : fr r k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)) (Complex.ofReal_ne_zero.2 hr.ne')

/-- **The winding cost from four crossings.** -/
theorem winding_le (d : ContMetric) {z : ℂ} {r : ℝ} (hr : 0 < r) (P : Fin 4 → C(ℝ, ℂ))
    (hP : ∀ k, Top z (fr r k) (P k)) (hA : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, P k t ∈ ann z r) :
    S06.windingCost (ext d) z r ≤ 3 * ∑ k, d.len (P k) 0 1 := by
  let Q : Fin 4 → ℝ → d.Space := fun k t => d.pt (P k t)
  have hQ : ∀ k, Continuous (Q k) := fun k => d.continuous_pt.comp (P k).continuous
  have hc : ∀ k, Cov (Q k '' Icc 0 1) (3 * d.len (P k) 0 1) := fun k => cov_path (hQ k)
  have hm : ∀ k k' : Fin 4, fr r k' = -Complex.I * fr r k →
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, Q k s = Q k' t := fun k k' h => by
    obtain ⟨s, hs, t, ht, e⟩ := (hP k).meet (fr_ne hr k) (h ▸ hP k')
    exact ⟨s, hs, t, ht, congrArg d.pt e⟩
  have h01 := hm 0 1 (by simp [fr])
  have h12 := hm 1 2 (by simp only [fr]; show (-Complex.I) ^ 2 * _ = -Complex.I * ((-Complex.I) ^ 1 * _); ring)
  have h23 := hm 2 3 (by simp only [fr]; show (-Complex.I) ^ 3 * _ = -Complex.I * ((-Complex.I) ^ 2 * _); ring)
  obtain ⟨s, hs, t, ht, e1⟩ := h01
  obtain ⟨s', hs', t', ht', e2⟩ := h12
  obtain ⟨s'', hs'', t'', ht'', e3⟩ := h23
  have c1 := (hc 0).union (hc 1) ⟨Q 0 s, ⟨s, hs, rfl⟩, ⟨t, ht, e1.symm⟩⟩
  have c2 := c1.union (hc 2) ⟨Q 1 s', Or.inr ⟨s', hs', rfl⟩, ⟨t', ht', e2.symm⟩⟩
  have c3 := c2.union (hc 3) ⟨Q 2 s'', Or.inr ⟨s'', hs'', rfl⟩, ⟨t'', ht'', e3.symm⟩⟩
  obtain ⟨γ, hγ, hl⟩ := c3 (Q 0 0) (Or.inl (Or.inl (Or.inl ⟨0, by simp, rfl⟩)))
  have hsub : ∀ k, Q k '' Icc 0 1 ⊆ range γ := by
    rw [hγ]
    intro k
    fin_cases k
    · exact fun x h => Or.inl (Or.inl (Or.inl h))
    · exact fun x h => Or.inl (Or.inl (Or.inr h))
    · exact fun x h => Or.inl (Or.inr h)
    · exact fun x h => Or.inr h
  have hsup : ∀ x ∈ range γ, ∃ k, x ∈ Q k '' Icc 0 1 := by
    rw [hγ]
    rintro x (((h | h) | h) | h)
    exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
  let p : C(ℝ, ℂ) := ⟨fun t => d.unpt (γ.extend t), d.continuous_unpt.comp γ.continuous_extend⟩
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ ann z r := fun t ht => by
    obtain ⟨k, s, hs, h⟩ := hsup (γ.extend t) ⟨⟨t, ht⟩, (γ.extend_apply ht).symm⟩
    have : p t = P k s := h.symm
    rw [this]; exact hA k s hs
  have hs : S06.Separates p z (3 * r) := separates hr hP fun k => by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := hsub k ⟨s, hs, rfl⟩
    exact ⟨t, t.2, by show d.unpt (γ.extend t) = _; rw [γ.extend_apply t.2]; exact ht⟩
  refine iInf_le_of_le ⟨p, hp⟩ (iInf_le_of_le ?_ (iInf_le_of_le hs ?_))
  · show d.unpt (γ.extend 0) = d.unpt (γ.extend 1)
    rw [γ.extend_zero, γ.extend_one]
  · rw [length_ext]
    refine le_trans (le_of_eq ?_) (hl.trans (le_of_eq ?_))
    · rfl
    · rw [Fin.sum_univ_four]; ring

end CriticalFK.P125
