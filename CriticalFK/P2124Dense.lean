import CriticalFK.P2124Names

/-! P2124: old slots of an inherited list at the start of a route: near each of them, on the side of the target, there is one of finitely
many labels. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2124
open S03 S08 S48 I01 P656 P799 P1153 P1291 P1879
open P1691 (exists_side Goes Here)
open P1880 (lb)
open P1825 (Arc)

section
variable {k : ℕ} {x : FiniteSample k} {d : FanCaller (ST1.representative x.1.1)} {t a : ℕ}

/-- Between the target and an old slot all slots are old. -/
theorem between (S : Spots x d t a) (hC : P964.Clear x d) (hA : Arc d.originalRim d.disk.boundary) (ht : t ∈ d.eligible)
    {s : F14.Side} {m u : ℕ} (hm : ((P872.start x d).frame.sideList s)[m]? = some u) (hu : u ∈ d.eligible) :
    let R := d.originalRim
    (s = .left → R.idxOf u + (m + 1) = R.idxOf t) ∧ (s = .right → R.idxOf t + (m + 1) = R.idxOf u) ∧
      ∀ u' ∈ R, (s = .left → R.idxOf u ≤ R.idxOf u' ∧ R.idxOf u' < R.idxOf t) → (s = .right → R.idxOf t < R.idxOf u' ∧ R.idxOf u' ≤ R.idxOf u) →
        u' ∈ d.eligible ∧ ∃ i ≤ m, ((P872.start x d).frame.sideList s)[i]? = some u' ∧
          (m : ℤ) - i = |(R.idxOf u' : ℤ) - R.idxOf u| := by
  intro R
  obtain ⟨x0, n, b, p1, -, p3⟩ := arc_place hA hC.nodup S.nodup
  obtain ⟨u1, u2⟩ := (hC.el u).1 hu
  obtain ⟨t1, t2⟩ := (hC.el t).1 ht
  have e1 := p3 u u1 u2
  have e2 := p3 t t1 t2
  have e3 := (p1 u u1).1 u2
  have e4 := (p1 t t1).1 t2
  have e5 := S.target.2
  change List.idxOf u R + n = _ at e1
  change List.idxOf t R + n = _ at e2
  change x0 ≤ List.idxOf u R ∧ List.idxOf u R < x0 + b at e3
  change x0 ≤ List.idxOf t R ∧ List.idxOf t R < x0 + b at e4
  cases s with
  | left =>
    obtain ⟨h1, -, h2⟩ := (S.left m u).1 hm
    refine ⟨fun _ => by omega, fun h => (nomatch h), fun u' hu' h3 _ => ?_⟩
    obtain ⟨h3, h4⟩ := h3 rfl
    have h5 : u' ∈ d.disk.boundary := (p1 u' hu').2 ⟨by change x0 ≤ List.idxOf u' R; omega, by change List.idxOf u' R < _; omega⟩
    have h6 := p3 u' hu' h5
    change List.idxOf u' R + n = _ at h6
    refine ⟨(hC.el u').2 ⟨hu', h5⟩, a - d.disk.boundary.idxOf u', by omega, (S.left _ u').2 ⟨by omega, h5, by omega⟩, ?_⟩
    rw [abs_of_nonneg (by omega)]; omega
  | right =>
    obtain ⟨-, h2⟩ := (S.right m u).1 hm
    refine ⟨fun h => (nomatch h), fun _ => by omega, fun u' hu' _ h3 => ?_⟩
    obtain ⟨h3, h4⟩ := h3 rfl
    have h5 : u' ∈ d.disk.boundary := (p1 u' hu').2 ⟨by change x0 ≤ List.idxOf u' R; omega, by change List.idxOf u' R < _; omega⟩
    have h6 := p3 u' hu' h5
    change List.idxOf u' R + n = _ at h6
    refine ⟨(hC.el u').2 ⟨hu', h5⟩, d.disk.boundary.idxOf u' - (a + 2), by omega, (S.right _ u').2 ⟨h5, by omega⟩, ?_⟩
    rw [abs_of_nonpos (by omega)]; omega
end

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- **Finitely many labels are dense among the old slots.** -/
theorem dense_labels (H : Calm p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) (h0 : v.2.2.2.1 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Finset ℕ, (∀ k ∈ M, lb v k < 1) ∧ ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d →
      d.fresh = false ∧ ∀ t, d.target (p.finite j ω).2.1 = some t → ∀ (s : F14.Side) (m u : ℕ),
        ((P872.start (p.finite j ω).2.1 d).frame.sideList s)[m]? = some u → u ∈ d.eligible → (m : ℝ) ≤ ε * p.scale j ∨
          ∃ k ∈ M, ∃ u' i, d.targetAt (p.finite j ω).2.1 k = some u' ∧ u' ∈ d.eligible ∧ ((P872.start (p.finite j ω).2.1 d).frame.sideList s)[i]? = some u' ∧
            i ≤ m ∧ (m : ℝ) ≤ i + ε * p.scale j := by
  obtain ⟨q, a, rfl⟩ := exists_side A
  have hG : Goes (lim p ω q) a := by
    refine ⟨?_, ?_⟩
    · change (P1691.slim ((p.limit ω).tree (sideAddress q a))).1 = true
      unfold P1691.slim; rw [hv]; rfl
    · change (P1691.slim ((p.limit ω).tree (sideAddress q a))).2.1 = 0
      unfold P1691.slim; rw [hv]; exact h0
  obtain ⟨b, hb⟩ := exists_born H q a
  obtain ⟨C, hC, hP⟩ := per_high H.typ (sideAddress q b)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  have hN0 : 0 < N := by
    have : 0 < 2 * C / ε := by positivity
    exact_mod_cast this.trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  -- one label in each cell
  have cell : ∀ i : ℕ, ∃ k : ℕ, i < N → (i : ℝ) / N < ent (lim p ω q) b k ∧ ent (lim p ω q) b k < (i + 1) / N := fun i => by
    by_cases hi : i < N
    · obtain ⟨k, h1, h2⟩ := (H.neat q).thick b hb.root ((i : ℚ) / N) (((i : ℚ) + 1) / N) (by positivity)
        (by have : (0 : ℚ) < N := by exact_mod_cast hN0
            gcongr; linarith)
        (by have : (0 : ℚ) < N := by exact_mod_cast hN0
            rw [div_le_one this]; exact_mod_cast hi)
      push_cast at h1 h2
      exact ⟨k, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose κ hκ using cell
  have hlb : ∀ k, Here (lim p ω q) a k ↔ lb v k < 1 := fun k => by
    unfold Here
    have : P1691.lab (lim p ω q) a k = lb v k := by
      refine (P1691.lab_eq _ _ _ _).symm.trans ?_
      unfold P560.labelAt; rw [hv]; rfl
    rw [this]
  have place : ∀ᶠ j in atTop, ∀ i ∈ Finset.range N, ∀ c, finiteCaller (p.finite j ω) (sideAddress q b) = some c → ∀ u,
      c.targetAt (p.finite j ω).2.1 (κ i) = some u → (i : ℝ) / N < (c.originalRim.idxOf u : ℝ) / c.disk.filling.1 ∧
        (c.originalRim.idxOf u : ℝ) / c.disk.filling.1 < (i + 1) / N := by
    refine (Finset.eventually_all _).2 fun i hi => ?_
    obtain ⟨h1, h2⟩ := hκ i (Finset.mem_range.1 hi)
    have h3 : 0 < min (ent (lim p ω q) b (κ i) - i / N) ((i + 1) / N - ent (lim p ω q) b (κ i)) := lt_min (sub_pos.2 h1) (sub_pos.2 h2)
    filter_upwards [place_lim H.typ hb.root (lt_of_le_of_lt (by positivity) h1) h3] with j hj c hc u hu
    obtain ⟨k1, k2⟩ := abs_lt.1 (hj c hc u hu)
    constructor
    · linarith [min_le_left (ent (lim p ω q) b (κ i) - i / N) ((i + 1) / N - ent (lim p ω q) b (κ i))]
    · linarith [min_le_right (ent (lim p ω q) b (κ i) - i / N) ((i + 1) / N - ent (lim p ω q) b (κ i))]
  have here : ∀ᶠ j in atTop, ∀ i ∈ Finset.range N, ∀ c, finiteCaller (p.finite j ω) (sideAddress q a) = some c →
      ∃ u, c.targetAt (p.finite j ω).2.1 (κ i) = some u ∧ u ∈ c.originalRim ∧ (u ∈ c.disk.boundary ↔ Here (lim p ω q) a (κ i)) :=
    (Finset.eventually_all _).2 fun i _ => here_ev H.typ q a (κ i)
  refine ⟨((Finset.range N).image κ).filter fun k => lb v k < 1, fun k hk => (Finset.mem_filter.1 hk).2, ?_⟩
  filter_upwards [clear_ev H.typ (sideAddress q b), place, here, hP, kin_ev H.typ hb, fresh_ev H.typ q a, H.good.scale.eventually_gt_atTop 1]
    with j ⟨c', q1, _, hcl⟩ h1 h2 h3 ⟨d', c, c1, c2, c3⟩ h4 hj d hd
  obtain rfl := Option.some.inj (c1.symm.trans hd)
  obtain rfl := Option.some.inj (c2.symm.trans q1)
  have hf : d'.fresh = false := (h4 d' hd).2 hG
  refine ⟨hf, fun t ht s m u hm hu => ?_⟩
  have hP0 : 0 < p.scale j := by linarith
  have hcv := P964.finite_valid hd
  have hs0 : d'.sourceIndex = 0 := by
    rcases c3.clear.shape with ⟨h, -⟩ | ⟨-, h⟩
    · rw [hf] at h; cases h
    · exact h
  obtain ⟨a0, S⟩ := spots hcv ht hs0
  have hA : Arc d'.originalRim d'.disk.boundary := by have := c3.lined; unfold Lined at this; rwa [hs0, List.rotate_zero] at this
  have htE : t ∈ d'.eligible := (target_spec ht).1
  obtain ⟨b1, b2, b3⟩ := between S c3.clear hA htE hm hu
  by_cases hme : (m : ℝ) ≤ ε * p.scale j
  · exact .inl hme
  right
  have hme := not_le.1 hme
  -- the length of the rim
  set R := d'.originalRim with hR
  have hRc : (R.length : ℝ) = c.disk.filling.1 := by
    rw [hR, c3.rim]
    rcases hcl.shape with ⟨-, D, b', rfl⟩ | ⟨h, -⟩
    · simp only [freshCaller, List.length_rotate]; rw [P656.boundary_length]
    · rw [c3.fresh] at h; cases h
  have hu1 := ((c3.clear.el u).1 hu).1
  have ht1 := ((c3.clear.el t).1 htE).1
  have lu : R.idxOf u < R.length := List.idxOf_lt_length_iff.2 hu1
  have lt : R.idxOf t < R.length := List.idxOf_lt_length_iff.2 ht1
  have hR0 : (0 : ℝ) < R.length := by exact_mod_cast (by omega : 0 < R.length)
  have hRP : (R.length : ℝ) ≤ C * p.scale j := by
    rw [hRc]; exact h3 c c2
  have hcellP : 2 * (R.length : ℝ) / N < m := by
    refine lt_of_le_of_lt ?_ hme
    rw [div_le_iff₀ hNr]
    have h5 : 2 * C < N * ε := (div_lt_iff₀ hε).1 hN
    nlinarith
  -- the cell of a place
  have found : ∀ r : ℝ, 0 ≤ r → r + 2 * R.length / N < R.length → ∃ i < N, ∃ w, d'.targetAt (p.finite j ω).2.1 (κ i) = some w ∧ w ∈ R ∧
      (w ∈ d'.disk.boundary ↔ lb v (κ i) < 1) ∧ r < R.idxOf w ∧ (R.idxOf w : ℝ) < r + 2 * R.length / N := by
    intro r hr0 hrr
    set i := ⌊r * N / R.length⌋₊ + 1 with hi
    have f1 : r * N / R.length < i := by rw [hi]; push_cast; exact Nat.lt_floor_add_one _
    have f2 : (i : ℝ) ≤ r * N / R.length + 1 := by rw [hi]; push_cast; gcongr; exact Nat.floor_le (by positivity)
    have f3 : r * N / R.length + 2 < N := by
      have h5 : (r * N / R.length + 2) * (R.length / N) < N * (R.length / N) := by
        have e1 : (r * N / R.length + 2) * (R.length / N) = r + 2 * R.length / N := by field_simp
        have e2 : (N : ℝ) * (R.length / N) = R.length := by field_simp
        rw [e1, e2]; linarith
      exact lt_of_mul_lt_mul_right h5 (by positivity)
    have hiN : i < N := by
      have : (i : ℝ) < N := by linarith
      exact_mod_cast this
    obtain ⟨w, w1, w2, w3⟩ := h2 i (Finset.mem_range.2 hiN) d' hd
    have w1' : c.targetAt (p.finite j ω).2.1 (κ i) = some w := by rw [← P1879.same_target c3.key c3.rim]; exact w1
    obtain ⟨g1, g2⟩ := h1 i (Finset.mem_range.2 hiN) c c2 w w1'
    rw [← hRc, ← c3.rim, ← hR] at g1 g2
    refine ⟨i, hiN, w, w1, w2, w3.trans (hlb _), ?_, ?_⟩
    · have h5 : r / R.length < (R.idxOf w : ℝ) / R.length := by
        refine lt_of_le_of_lt ?_ g1
        rw [le_div_iff₀ hNr]
        calc r / R.length * N = r * N / R.length := by ring
          _ ≤ i := f1.le
      exact (div_lt_div_iff_of_pos_right hR0).1 h5
    · have h5 : (R.idxOf w : ℝ) / R.length < r / R.length + 2 / N := by
        refine g2.trans_le ?_
        rw [div_le_iff₀ hNr]
        have : (r / R.length + 2 / N) * N = r * N / R.length + 2 := by field_simp
        rw [this]; linarith
      have h6 := mul_lt_mul_of_pos_right h5 hR0
      rw [div_mul_cancel₀ _ hR0.ne'] at h6
      refine h6.trans_le (le_of_eq ?_)
      field_simp
  have done : ∀ i < N, ∀ w, d'.targetAt (p.finite j ω).2.1 (κ i) = some w → w ∈ R → (w ∈ d'.disk.boundary ↔ lb v (κ i) < 1) →
      (s = .left → R.idxOf u ≤ R.idxOf w ∧ R.idxOf w < R.idxOf t) → (s = .right → R.idxOf t < R.idxOf w ∧ R.idxOf w ≤ R.idxOf u) →
      |(R.idxOf w : ℝ) - R.idxOf u| ≤ 2 * R.length / N → ∃ k ∈ ((Finset.range N).image κ).filter fun k => lb v k < 1, ∃ u' i,
        d'.targetAt (p.finite j ω).2.1 k = some u' ∧ u' ∈ d'.eligible ∧ ((P872.start (p.finite j ω).2.1 d').frame.sideList s)[i]? = some u' ∧
          i ≤ m ∧ (m : ℝ) ≤ i + ε * p.scale j := by
    intro i hi w w1 w2 w3 w4 w5 w6
    obtain ⟨g1, i', g2, g3, g4⟩ := b3 w w2 w4 w5
    refine ⟨κ i, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem κ (Finset.mem_range.2 hi), w3.1 ((c3.clear.el w).1 g1).2⟩, w, i', w1, g1, g3, g2, ?_⟩
    have g5 : (m : ℝ) - i' = |(R.idxOf w : ℝ) - R.idxOf u| := by exact_mod_cast g4
    have : 2 * (R.length : ℝ) / N ≤ ε * p.scale j := by
      rw [div_le_iff₀ hNr]
      have h5 : 2 * C < N * ε := (div_lt_iff₀ hε).1 hN
      nlinarith
    linarith
  cases s with
  | left =>
    have e := b1 rfl
    have e' : (R.idxOf u : ℝ) + (m + 1) = R.idxOf t := by exact_mod_cast e
    have lt' : (R.idxOf t : ℝ) < R.length := by exact_mod_cast lt
    obtain ⟨i, hi, w, w1, w2, w3, w4, w5⟩ := found (R.idxOf u) (Nat.cast_nonneg _) (by linarith)
    refine done i hi w w1 w2 w3 (fun _ => ⟨by exact_mod_cast w4.le, ?_⟩) (fun h => (nomatch h)) ?_
    · have : (R.idxOf w : ℝ) < R.idxOf t := by linarith
      exact_mod_cast this
    · rw [abs_of_pos (by linarith)]; linarith
  | right =>
    have e := b2 rfl
    have e' : (R.idxOf t : ℝ) + (m + 1) = R.idxOf u := by exact_mod_cast e
    have lu' : (R.idxOf u : ℝ) < R.length := by exact_mod_cast lu
    have h0 : (0 : ℝ) ≤ R.idxOf t := Nat.cast_nonneg _
    obtain ⟨i, hi, w, w1, w2, w3, w4, w5⟩ := found (R.idxOf u - 2 * R.length / N) (by linarith) (by linarith)
    refine done i hi w w1 w2 w3 (fun h => (nomatch h)) (fun _ => ⟨?_, ?_⟩) ?_
    · have : (R.idxOf t : ℝ) < R.idxOf w := by linarith
      exact_mod_cast this
    · have : (R.idxOf w : ℝ) < R.idxOf u := by linarith
      exact_mod_cast this.le
    · rw [abs_of_neg (by linarith)]; linarith

end CriticalFK.P2124
