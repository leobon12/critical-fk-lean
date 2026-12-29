import CriticalFK.P1645Tame
import CriticalFK.P1649Basic

/-! P1986. Integer combinations of sequences whose limits, in the unit of the scale, have no integer relation: they are constant from some
index on or of the order of the scale, and they are closed under differences, minima and reduction modulo a length. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P1986
open P965 (Fixed)
open P1645 (Tame)
open P1649 (Settles)

variable {I : Type} [Fintype I] {P : ℕ → ℝ} {R : I → ℕ → ℤ} {l : I → ℝ} {E E' : Set I} {y y' z L : ℕ → ℤ}

/-- Sequences of integers with limits in the unit P, which satisfy no integer relation. -/
structure Free (P : ℕ → ℝ) (R : I → ℕ → ℤ) (l : I → ℝ) : Prop where
  scale : Tendsto P atTop atTop
  lim : ∀ i, Tendsto (fun j => (R i j : ℝ) / P j) atTop (𝓝 (l i))
  free : ∀ w : I → ℤ, w ≠ 0 → ∑ i, (w i : ℝ) * l i ≠ 0

/-- From some index on y is ONE integer combination of the R i with i outside of E, and a constant. -/
def Comb (R : I → ℕ → ℤ) (E : Set I) (y : ℕ → ℤ) : Prop :=
  ∃ w : I → ℤ, (∀ i ∈ E, w i = 0) ∧ ∃ q : ℤ, ∀ᶠ j in atTop, y j = ∑ i, w i * R i j + q

theorem Comb.const (R : I → ℕ → ℤ) (E : Set I) (q : ℤ) : Comb R E fun _ => q :=
  ⟨0, fun _ _ => rfl, q, .of_forall fun j => by simp⟩

theorem Comb.congr (h : Comb R E y) (e : ∀ᶠ j in atTop, y' j = y j) : Comb R E y' := by
  obtain ⟨w, h1, q, h2⟩ := h
  exact ⟨w, h1, q, (h2.and e).mono fun j hj => hj.2.trans hj.1⟩

theorem Comb.of_fixed (h : Fixed y) : Comb R E y := by
  obtain ⟨q, h⟩ := h
  exact (Comb.const R E q).congr h

theorem Comb.mono (h : Comb R E y) (hE : E' ⊆ E) : Comb R E' y := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨w, fun i hi => h1 i (hE hi), h2⟩

theorem Comb.base {i : I} (hi : i ∉ E) : Comb R E (R i) := by
  refine ⟨Pi.single i 1, fun k hk => Pi.single_eq_of_ne (fun h => hi (by rw [← h]; exact hk)) _, 0, .of_forall fun j => ?_⟩
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

theorem Comb.add (h : Comb R E y) (h' : Comb R E y') : Comb R E fun j => y j + y' j := by
  obtain ⟨w, h1, q, h2⟩ := h
  obtain ⟨w', h1', q', h2'⟩ := h'
  refine ⟨w + w', fun i hi => by simp [h1 i hi, h1' i hi], q + q', (h2.and h2').mono fun j hj => ?_⟩
  change y j + y' j = _
  rw [hj.1, hj.2]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem Comb.neg (h : Comb R E y) : Comb R E fun j => - y j := by
  obtain ⟨w, h1, q, h2⟩ := h
  refine ⟨-w, fun i hi => by simp [h1 i hi], -q, h2.mono fun j hj => ?_⟩
  change - y j = _
  rw [hj]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

theorem Comb.sub (h : Comb R E y) (h' : Comb R E y') : Comb R E fun j => y j - y' j :=
  (h.add h'.neg).congr (.of_forall fun _ => sub_eq_add_neg _ _)

theorem Comb.addc (h : Comb R E y) (c : ℤ) : Comb R E fun j => y j + c := h.add (.const R E c)
theorem Comb.subc (h : Comb R E y) (c : ℤ) : Comb R E fun j => y j - c := h.sub (.const R E c)

theorem Comb.sum {ι : Type} (S : Finset ι) {f : ι → ℕ → ℤ} (h : ∀ i ∈ S, Comb R E (f i)) : Comb R E fun j => ∑ i ∈ S, f i j := by
  induction S using Finset.induction_on with
  | empty => exact (Comb.const R E 0).congr (.of_forall fun j => by simp)
  | insert a S ha ih =>
    exact ((h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr
      (.of_forall fun j => by rw [Finset.sum_insert ha])

theorem Comb.zsmul (h : Comb R E y) (c : ℤ) : Comb R E fun j => c * y j := by
  obtain ⟨w, h1, q, h2⟩ := h
  refine ⟨fun i => c * w i, fun i hi => by simp [h1 i hi], c * q, h2.mono fun j hj => ?_⟩
  change c * y j = _
  rw [hj, mul_add, Finset.mul_sum]
  simp only [mul_assoc]

/-- The limit of a combination. -/
theorem comb_limit (F : Free P R l) {w : I → ℤ} {q : ℤ} (h : ∀ᶠ j in atTop, y j = ∑ i, w i * R i j + q) :
    Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 (∑ i, (w i : ℝ) * l i)) := by
  have h1 : Tendsto (fun j => ∑ i, (w i : ℝ) * ((R i j : ℝ) / P j) + (q : ℝ) / P j) atTop (𝓝 (∑ i, (w i : ℝ) * l i + 0)) :=
    (tendsto_finsetSum _ fun i _ => (F.lim i).const_mul _).add (tendsto_const_nhds.div_atTop F.scale)
  rw [add_zero] at h1
  refine h1.congr' (h.mono fun j hj => ?_)
  change _ = (y j : ℝ) / P j
  rw [hj]
  push_cast
  rw [add_div, Finset.sum_div]
  simp only [mul_div_assoc]

/-- **A combination is constant from some index on, or of the order of the scale.** -/
theorem Comb.tame (F : Free P R l) (h : Comb R E y) : Tame P y := by
  obtain ⟨w, -, q, h⟩ := h
  by_cases hw : w = 0
  · exact .inl ⟨q, h.mono fun j hj => by rw [hj, hw]; simp⟩
  · exact .inr ⟨_, F.free w hw, comb_limit F h⟩

/-- A combination with a coefficient which is not 0 is not small. -/
theorem Comb.not_fixed (F : Free P R l) {i : I} (hi : i ∈ E) {ε : ℤ} (hε : ε ≠ 0) (h : Comb R E fun j => y j - ε * R i j) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c) := by
  obtain ⟨w, h1, q, h⟩ := h
  have h2 : ∀ᶠ j in atTop, y j = ∑ k, (w + (Pi.single i ε : I → ℤ)) k * R k j + q := h.mono fun j hj => by
    have e : ∑ k, (Pi.single i ε : I → ℤ) k * R k j = ε * R i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, e]
    linarith
  refine ⟨_, F.free _ fun h0 => hε ?_, comb_limit F h2⟩
  have := congrFun h0 i
  simpa [h1 i hi] using this

theorem to_top (hP : Tendsto P atTop atTop) {c : ℝ} (hc : c ≠ 0) (h : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c))
    (h0 : ∀ᶠ j in atTop, 0 ≤ y j) : Tendsto y atTop atTop := by
  have h1 : 0 ≤ c := ge_of_tendsto h ((h0.and (hP.eventually_gt_atTop 0)).mono fun j hj =>
    div_nonneg (by exact_mod_cast hj.1) hj.2.le)
  exact tendsto_intCast_atTop_iff.1 (P1645.top_of hP (lt_of_le_of_ne h1 hc.symm) h)

/-- The order of two combinations settles. -/
theorem Comb.lt (F : Free P R l) (h : Comb R E y) (h' : Comb R E y') : Settles fun j => y j < y' j := by
  rcases (h'.sub h).tame F with ⟨d, h1⟩ | ⟨c, hc, h1⟩
  · by_cases hd : 0 < d
    · exact .inl (h1.mono fun j hj => by have hj : y' j - y j = d := hj; omega)
    · exact .inr (h1.mono fun j hj => by have hj : y' j - y j = d := hj; omega)
  · rcases lt_or_gt_of_ne hc with hc | hc
    · refine .inr ?_
      have := (P1645.top_of (y := fun j => - (y' j - y j)) F.scale (neg_pos.2 hc)
        (h1.neg.congr fun j => by push_cast; ring)).eventually_gt_atTop 0
      exact this.mono fun j hj => by
        have hj : (0 : ℤ) < -(y' j - y j) := by exact_mod_cast hj
        omega
    · refine .inl ?_
      have := (P1645.top_of F.scale hc h1).eventually_gt_atTop 0
      exact this.mono fun j hj => by
        have hj : (0 : ℤ) < y' j - y j := by exact_mod_cast hj
        omega

/-- **The minimum of two combinations is one of them.** -/
theorem Comb.min (F : Free P R l) (h : Comb R E y) (h' : Comb R E y') : Comb R E fun j => min (y j) (y' j) := by
  rcases h.lt F h' with h1 | h1
  · exact h.congr (h1.mono fun j hj => min_eq_left hj.le)
  · exact h'.congr (h1.mono fun j hj => min_eq_right (not_lt.1 hj))

/-- **Reduction modulo a length** subtracts a fixed multiple of it. -/
theorem emod_ev (F : Free P R l) (hz : Comb R ∅ z) (hL : Comb R ∅ L) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun j => (L j : ℝ) / P j) atTop (𝓝 c)) : ∃ q : ℤ, ∀ᶠ j in atTop, z j % L j = z j - q * L j :=
  P1645.emod_fixed F.scale hc h fun q => (hz.sub (hL.zsmul q)).tame F

end CriticalFK.P1986
