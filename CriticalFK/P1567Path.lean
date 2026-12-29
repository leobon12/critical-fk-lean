import CriticalFK.P1153Jump
import CriticalFK.I01DefsChartCuts
import CriticalFK.P1567Clear

/-! P1567: many negative jumps of a path (`Deep`) are kept by J1 convergence in both directions, and for the path of
a word of moves they are moves with a large negative value. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1567
open S08 I01 P1153

/-- At least N jumps of size at most -η up to time M. -/
def Deep (x : S12.SidePath) (N : ℕ) (η : ℝ) (M : ℝ≥0) : Prop :=
  ∃ s : Finset ℝ≥0, N ≤ s.card ∧ ∀ τ ∈ s, τ ≤ M ∧ G x τ ≤ -η

theorem Deep.mono {x : S12.SidePath} {N : ℕ} {η η' : ℝ} {M M' : ℝ≥0} (h : Deep x N η M) (h1 : η' ≤ η) (h2 : M ≤ M') :
    Deep x N η' M' := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun τ hτ => ⟨(h τ hτ).1.trans h2, (h τ hτ).2.trans (neg_le_neg h1)⟩⟩

/-- From the limit to the sequence. -/
theorem Deep.near {ι : Type*} {f : Filter ι} {z : ι → S12.SidePath} {x : S12.SidePath} (hz : Tendsto z f (𝓝 x))
    {N : ℕ} {η : ℝ} (hη : 0 < η) {M : ℝ≥0} (h : Deep x N η M) : ∀ᶠ i in f, Deep (z i) N (η / 2) (M + 1) := by
  obtain ⟨s, hs, h⟩ := h
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hz (min 1 (η / 8)) (by positivity) M] with i ⟨l, h1, h2⟩
  refine ⟨s.image l, by rwa [Finset.card_image_of_injective _ l.injective], fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
  obtain ⟨h3, h4⟩ := h τ hτ
  have h5 := (abs_le.1 (h1 τ)).2.trans (min_le_left _ _)
  have h6 := abs_le.1 (jump_near (by positivity) h2 h3)
  have h7 := min_le_right 1 (η / 8)
  constructor
  · rw [← NNReal.coe_le_coe]
    have := NNReal.coe_le_coe.2 h3
    push_cast; linarith
  · linarith

/-- From the sequence to the limit. -/
theorem Deep.lim {ι : Type*} {f : Filter ι} [f.NeBot] {z : ι → S12.SidePath} {x : S12.SidePath} (hz : Tendsto z f (𝓝 x))
    {N : ℕ} {η : ℝ} (hη : 0 < η) {M : ℝ≥0} (h : ∀ᶠ i in f, Deep (z i) N η M) : Deep x N (η / 2) (M + 1) := by
  obtain ⟨i, ⟨s, hs, h⟩, l, h1, h2⟩ := (h.and
    (GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 hz (min 1 (η / 8)) (by positivity) (M + 1))).exists
  refine ⟨s.image l.symm, by rwa [Finset.card_image_of_injective _ l.symm.injective], fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
  obtain ⟨h3, h4⟩ := h τ hτ
  have h5 := h1 (l.symm τ)
  rw [l.apply_symm_apply] at h5
  have h5 := neg_le_of_abs_le (h5.trans (min_le_left _ _))
  have h8 : l.symm τ ≤ M + 1 := by
    rw [← NNReal.coe_le_coe]
    have := NNReal.coe_le_coe.2 h3
    push_cast; linarith
  have h6 := abs_le.1 (jump_near (by positivity) h2 h8)
  rw [l.apply_symm_apply] at h6
  have h7 := min_le_right 1 (η / 8)
  exact ⟨h8, by linarith⟩

/-! ### The path of a word -/

theorem sum_split : ∀ w : List RawMove, (w.map fun z => if z.1 = .left then z.2 else 0).sum +
    (w.map fun z => if z.1 = .right then z.2 else 0).sum = (w.map Prod.snd).sum
  | [] => by simp
  | (a, k) :: w => by
    have := sum_split w
    simp only [List.map_cons, List.sum_cons]
    cases a <;> simp <;> linarith

/-- Total length after k moves. -/
def height (P : ℝ) (w : List RawMove) (k : ℕ) : ℝ := (((w.take k).map Prod.snd).sum : ℤ) / P

theorem tot_word {P : ℝ} (hP : 1 < P) (w : List RawMove) (t : ℝ≥0) :
    tot (stepWordPath P w) t = height P w ⌊t / P163.clockMesh P⌋₊ := by
  have h : 0 < Real.toNNReal (1 / F05.peelingTime P) := P163.clockMesh_pos hP
  unfold tot height stepWordPath GMCTilings.stepPath
  rw [dite_eq_left h, ← sum_split]
  push_cast
  rw [add_div]
  rfl

theorem height_step (P : ℝ) (w : List RawMove) (k : ℕ) :
    height P w (k + 1) - height P w k = ((w[k]?.map Prod.snd).getD 0 : ℤ) / P := by
  unfold height
  rw [List.take_add_one, List.map_append, List.sum_append]
  cases w[k]? <;> simp [add_div]

/-- Every positive time is in one cell of the clock; the jump there. -/
theorem word_jump {P : ℝ} (hP : 1 < P) (w : List RawMove) {θ : ℝ≥0} (hθ : 0 < θ) :
    (∃ i : ℕ, (θ : ℝ) = (i + 1) / F05.peelingTime P ∧ G (stepWordPath P w) θ = ((w[i]?.map Prod.snd).getD 0 : ℤ) / P) ∨
    ((∀ i : ℕ, (θ : ℝ) ≠ (i + 1) / F05.peelingTime P) ∧ G (stepWordPath P w) θ = 0) := by
  have hm := P163.clockMesh_pos hP
  have hT := P163.clock_pos hP
  have hmT : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  set m := P163.clockMesh P
  have : (𝓝[<] θ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hθ⟩
  obtain ⟨n, hn⟩ : ∃ n, ⌈θ / m⌉₊ = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (div_pos hθ hm)).ne'
  have h1 : (n : ℝ≥0) < θ / m := by
    have := Nat.lt_ceil (n := n) (a := θ / m)
    exact this.mp (by omega)
  have h2 : θ / m ≤ (n : ℝ≥0) + 1 := by
    have := Nat.le_ceil (θ / m)
    rw [hn] at this
    exact_mod_cast this
  have hleft : Function.leftLim (tot (stepWordPath P w)) θ = height P w n := by
    refine tendsto_nhds_unique (tot_left _ θ) ?_
    refine tendsto_const_nhds.congr' ?_
    have h3 : (n : ℝ≥0) * m < θ := (lt_div_iff₀ hm).mp h1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3), self_mem_nhdsWithin] with u hu hlt
    rw [tot_word hP]
    congr 1
    symm
    rw [Nat.floor_eq_iff zero_le]
    exact ⟨(le_div_iff₀ hm).mpr (le_of_lt hu),
      ((div_lt_div_iff_of_pos_right hm).mpr hlt).trans_le h2⟩
  have hdiv : ((θ / m : ℝ≥0) : ℝ) = θ * F05.peelingTime P := by
    rw [NNReal.coe_div, hmT]; field_simp
  rcases h2.eq_or_lt with h | h
  · left
    refine ⟨n, ?_, ?_⟩
    · have : (θ : ℝ) * F05.peelingTime P = n + 1 := by rw [← hdiv, h]; push_cast; ring
      rw [eq_div_iff hT.ne', this]
    · unfold G
      rw [hleft, tot_word hP, ← height_step]
      congr 2
      change ⌊θ / m⌋₊ = n + 1
      rw [h]; exact_mod_cast Nat.floor_natCast (n + 1)
  · right
    constructor
    · intro i hi
      have h4 : (θ : ℝ) * F05.peelingTime P = i + 1 := by rw [hi]; field_simp
      rw [← hdiv] at h4
      have h5 : θ / m = (i : ℝ≥0) + 1 := by exact_mod_cast h4
      rw [h5] at h h1
      have h6 : i < n := by exact_mod_cast (add_lt_add_iff_right 1).mp h
      have h7 : n < i + 1 := by exact_mod_cast h1
      omega
    · unfold G
      rw [hleft, tot_word hP, sub_eq_zero]
      congr 1
      exact (Nat.floor_eq_iff zero_le).mpr ⟨h1.le, h⟩

/-- Jumps of the path are moves of the word. -/
theorem Deep.moves {P : ℝ} (hP : 1 < P) {w : List RawMove} {N : ℕ} {η : ℝ} (hη : 0 < η) {M : ℝ≥0}
    (h : Deep (stepWordPath P w) N η M) :
    ∃ s : Finset ℕ, N ≤ s.card ∧ ∀ i ∈ s, ∃ z, w[i]? = some z ∧ (z.2 : ℝ) ≤ -(η * P) := by
  obtain ⟨s, hs, h⟩ := h
  have hP0 : 0 < P := by linarith
  have key : ∀ τ ∈ s, ∃ i : ℕ, (τ : ℝ) = (i + 1) / F05.peelingTime P ∧ ∃ z, w[i]? = some z ∧ (z.2 : ℝ) ≤ -(η * P) := by
    intro τ hτ
    have h1 := (h τ hτ).2
    have h0 : 0 < τ := by
      refine pos_iff_ne_zero.2 ?_
      rintro rfl
      rw [G_zero] at h1; linarith
    rcases word_jump hP w h0 with ⟨i, h2, h3⟩ | ⟨-, h3⟩
    · refine ⟨i, h2, ?_⟩
      rw [h3] at h1
      cases hz : w[i]? with
      | none => rw [hz] at h1; simp at h1; linarith
      | some z =>
        rw [hz] at h1
        refine ⟨z, rfl, ?_⟩
        have := (div_le_iff₀ hP0).1 h1
        simpa using this
    · rw [h3] at h1; linarith
  choose! I hI hz using key
  refine ⟨s.image I, ?_, fun i hi => ?_⟩
  · rwa [Finset.card_image_of_injOn]
    intro a ha b hb hab
    apply NNReal.coe_injective
    rw [hI a ha, hI b hb, hab]
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hi
    exact hz τ hτ

/-- Moves of the word are jumps of the path. -/
theorem deep_of_moves {P : ℝ} (hP : 1 < P) {w : List RawMove} {N : ℕ} {η : ℝ} {M : ℝ≥0} (s : Finset ℕ) (hs : N ≤ s.card)
    (h : ∀ i ∈ s, ((i : ℝ) + 1) / F05.peelingTime P ≤ M ∧ ∃ z, w[i]? = some z ∧ (z.2 : ℝ) ≤ -(η * P)) :
    Deep (stepWordPath P w) N η M := by
  have hT := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  let θ : ℕ → ℝ≥0 := fun i => ⟨(i + 1) / F05.peelingTime P, by positivity⟩
  have hθ : ∀ i j : ℕ, ((i : ℝ) + 1) / F05.peelingTime P = (j + 1) / F05.peelingTime P → i = j := by
    intro i j h
    rw [div_left_inj' hT.ne', add_left_inj] at h
    exact_mod_cast h
  refine ⟨s.image θ, ?_, fun τ hτ => ?_⟩
  · rwa [Finset.card_image_of_injective]
    exact fun i j hij => hθ i j (congrArg NNReal.toReal hij)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨h1, z, h2, h3⟩ := h i hi
    refine ⟨NNReal.coe_le_coe.1 h1, ?_⟩
    have h0 : 0 < θ i := by
      rw [← NNReal.coe_pos]; exact div_pos (by positivity) hT
    rcases word_jump hP w h0 with ⟨j, h4, h5⟩ | ⟨h4, -⟩
    · obtain rfl := hθ i j h4
      rw [h5, h2, div_le_iff₀ hP0]
      simpa using h3
    · exact absurd rfl (h4 i)

#print axioms Deep.moves
end CriticalFK.P1567
