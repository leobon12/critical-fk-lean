import CriticalFK.P1491Main
import CriticalFK.P114Seam

/-! P1491: rims in the chart. The slots of a rim follow a closed simple curve, so slots at a distance on the rim are at a distance in the chart,
and the slots are dense on the curve. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

section Curve
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)}

/-- The slots of the disks `D n` follow the closed simple curve `γ` on `[0,1]`. -/
structure Follows (D : ∀ n, EmbeddedDisk (M n)) (h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere) (γ : ℝ → ST1.Sphere) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  simple : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, γ s = γ t → |s - t| = 0 ∨ |s - t| = 1
  size : Tendsto (fun n => ((D n).filling.1 : ℝ)) atTop atTop
  near : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i < (D n).filling.1, ∀ p ∈ (D n).slotTrace i, dist (h n p) (γ (i / (D n).filling.1)) < ε

theorem Follows.comp {D : ∀ n, EmbeddedDisk (M n)} {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {γ : ℝ → ST1.Sphere}
    (H : Follows D h γ) {θ : ℕ → ℕ} (hθ : Tendsto θ atTop atTop) : Follows (fun n => D (θ n)) (fun n => h (θ n)) γ :=
  ⟨H.cont, H.simple, H.size.comp hθ, fun ε hε => hθ.eventually (H.near ε hε)⟩

theorem frac_mem {i q : ℕ} (h : i < q) : (i : ℝ) / q ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h.le) (by positivity)⟩

/-- Slots at a distance on the rim are at a distance in the chart. -/
theorem Follows.apart {D : ∀ n, EmbeddedDisk (M n)} {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {γ : ℝ → ST1.Sphere}
    (H : Follows D h γ) {κ : ℝ} (hκ : 0 < κ) : ∃ ε > 0, ∀ᶠ n in atTop, ∀ i < (D n).filling.1, ∀ j < (D n).filling.1,
      κ * (D n).filling.1 ≤ |(i:ℝ) - j| → |(i:ℝ) - j| ≤ (1 - κ) * (D n).filling.1 →
      ∀ p ∈ (D n).slotTrace i, ∀ q ∈ (D n).slotTrace j, ε ≤ dist (h n p) (h n q) := by
  set S : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ {z | κ ≤ |z.1 - z.2| ∧ |z.1 - z.2| ≤ 1 - κ} with hS
  have hcl : IsClosed {z : ℝ × ℝ | κ ≤ |z.1 - z.2| ∧ |z.1 - z.2| ≤ 1 - κ} :=
    (isClosed_le (f := fun _ : ℝ × ℝ => κ) (g := fun z => |z.1 - z.2|) (by fun_prop) (by fun_prop)).inter
      (isClosed_le (f := fun z : ℝ × ℝ => |z.1 - z.2|) (g := fun _ => 1 - κ) (by fun_prop) (by fun_prop))
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right hcl
  have hf : ContinuousOn (fun z : ℝ × ℝ => dist (γ z.1) (γ z.2)) S :=
    continuous_dist.comp_continuousOn ((H.cont.comp (s := S) continuousOn_fst fun z hz => hz.1.1).prodMk
      (H.cont.comp (s := S) continuousOn_snd fun z hz => hz.1.2))
  obtain ⟨a, ha, haS⟩ : ∃ a > 0, ∀ z ∈ S, a ≤ dist (γ z.1) (γ z.2) := by
    rcases S.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun z hz => absurd hz (h0 ▸ notMem_empty z)⟩
    · obtain ⟨z, hz, hmin⟩ := hSc.exists_isMinOn h0 hf
      refine ⟨dist (γ z.1) (γ z.2), dist_pos.2 fun he => ?_, fun w hw => hmin hw⟩
      rcases H.simple _ hz.1.1 _ hz.1.2 he with h1 | h1 <;> linarith [hz.2.1, hz.2.2]
  refine ⟨a/2, half_pos ha, ?_⟩
  filter_upwards [H.near (a/4) (by positivity), H.size.eventually_gt_atTop 0] with n h1 h2 i hi j hj h3 h4 p hp q hq
  have e1 : (i:ℝ) / (D n).filling.1 - (j:ℝ) / (D n).filling.1 = ((i:ℝ) - j) / (D n).filling.1 := by ring
  have hz : ((i:ℝ) / (D n).filling.1, (j:ℝ) / (D n).filling.1) ∈ S := by
    refine ⟨⟨frac_mem hi, frac_mem hj⟩, ?_, ?_⟩
    · change κ ≤ |(i:ℝ) / (D n).filling.1 - (j:ℝ) / (D n).filling.1|
      rw [e1, abs_div, abs_of_pos h2, le_div_iff₀ h2]; exact h3
    · change |(i:ℝ) / (D n).filling.1 - (j:ℝ) / (D n).filling.1| ≤ 1 - κ
      rw [e1, abs_div, abs_of_pos h2, div_le_iff₀ h2]; exact h4
  have h5 := haS _ hz
  have h6 := h1 i hi p hp
  have h7 := h1 j hj q hq
  have := dist_triangle4 (γ ((i:ℝ) / (D n).filling.1)) (h n p) (h n q) (γ ((j:ℝ) / (D n).filling.1))
  rw [dist_comm] at h6
  simp only at h5
  linarith

/-- The slots are dense on the curve. -/
theorem Follows.dense {D : ∀ n, EmbeddedDisk (M n)} {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {γ : ℝ → ST1.Sphere}
    (H : Follows D h γ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ i < (D n).filling.1, ∃ p ∈ (D n).slotTrace i, dist (h n p) (γ s) < ε := by
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousOn_iff.1 H.cont s hs (ε/2) (half_pos hε)
  filter_upwards [H.near (ε/2) (half_pos hε), H.size.eventually_gt_atTop (max 1 (2/δ))] with n h1 h2
  have h3 : (1:ℝ) < (D n).filling.1 := (le_max_left _ _).trans_lt h2
  have h4 : 2/δ < (D n).filling.1 := (le_max_right _ _).trans_lt h2
  have h0 : (0:ℝ) < (D n).filling.1 := by linarith
  set q := (D n).filling.1
  have hq : 1 < q := by exact_mod_cast h3
  set i := min ⌊s * q⌋₊ (q - 1) with hi
  have hiq : i < q := by have : i ≤ q - 1 := min_le_right _ _; omega
  obtain ⟨p, hp⟩ := slotTrace_nonempty (D n) i
  refine ⟨i, hiq, p, hp, ?_⟩
  have h5 : |(i:ℝ) / q - s| < δ := by
    have e1 : (i:ℝ) / q - s = ((i:ℝ) - s * q) / q := by field_simp
    rw [e1, abs_div, abs_of_pos h0, div_lt_iff₀ h0]
    have h6 : (1:ℝ) < δ * q := by rw [div_lt_iff₀ hδ] at h4; linarith
    have hfl := Nat.floor_le (mul_nonneg hs.1 h0.le)
    have hfl' := Nat.lt_floor_add_one (s * q)
    have hsq : s * q ≤ q := by nlinarith [hs.2]
    have : |(i:ℝ) - s * q| ≤ 1 := by
      rw [abs_le]
      rcases min_choice ⌊s * q⌋₊ (q - 1) with h7 | h7
      · rw [hi, h7]; constructor <;> linarith
      · have h8 : (i:ℝ) = q - 1 := by rw [hi, h7]; push_cast [Nat.cast_sub hq.le]; ring
        have h9 : (i:ℝ) ≤ ⌊s * q⌋₊ := by exact_mod_cast min_le_left _ _
        constructor <;> linarith
    linarith
  have h6 := h1 i hiq p hp
  have h7 := hc _ (frac_mem hiq) (by rw [Real.dist_eq]; exact h5)
  have := dist_triangle (h n p) (γ ((i:ℝ) / q)) (γ s)
  linarith
end Curve

section Cyclic
/-- Distance on the rim, as in `I01.EmbeddedDisk.arc`. -/
def cyc (q x i : ℕ) : ℕ := min ((i+(q-x%q))%q) ((x+(q-i))%q)

theorem cyc_eq {q x i : ℕ} (hi : i < q) :
    (cyc q x i : ℝ) = min |(i:ℝ) - (x % q : ℕ)| (q - |(i:ℝ) - (x % q : ℕ)|) := by
  have hq : 0 < q := by omega
  have hx := Nat.mod_lt x hq
  have e2 : (x + (q - i)) % q = (x % q + (q - i)) % q := by simp [Nat.add_mod]
  unfold cyc
  rw [e2]
  generalize x % q = a at *
  rcases lt_trichotomy i a with h | h | h
  · have h1 : (i + (q - a)) % q = i + (q - a) := Nat.mod_eq_of_lt (by omega)
    have h2 : (a + (q - i)) % q = a - i := by
      have : a + (q - i) = (a - i) + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h3 : |(i:ℝ) - a| = a - i := by
      rw [abs_sub_comm, abs_of_nonneg]; have : (i:ℝ) ≤ a := by exact_mod_cast h.le
      linarith
    rw [h1, h2, h3, min_comm]
    push_cast [Nat.cast_min, Nat.cast_sub h.le, Nat.cast_sub hx.le]
    congr 1; ring
  · subst h
    have h1 : (i + (q - i)) % q = 0 := by rw [show i + (q - i) = q by omega, Nat.mod_self]
    rw [h1]; simp
  · have h1 : (i + (q - a)) % q = i - a := by
      have : i + (q - a) = (i - a) + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a + (q - i)) % q = a + (q - i) := Nat.mod_eq_of_lt (by omega)
    have h3 : |(i:ℝ) - a| = i - a := by
      rw [abs_of_nonneg]; have : (a:ℝ) ≤ i := by exact_mod_cast h.le
      linarith
    rw [h1, h2, h3]
    push_cast [Nat.cast_min, Nat.cast_sub h.le, Nat.cast_sub hi.le]
    congr 1; ring

/-- Two slots at different distances from a third one are at a distance from each other. -/
theorem cyc_sep {q x i j : ℕ} (hi : i < q) (hj : j < q) {a b : ℝ} (h1 : (cyc q x i : ℝ) ≤ a) (h2 : b < cyc q x j) :
    b - a ≤ |(i:ℝ) - j| ∧ |(i:ℝ) - j| ≤ q - (b - a) := by
  rw [cyc_eq hi] at h1
  rw [cyc_eq hj] at h2
  have hx : ((x % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt x (by omega : 0 < q)
  have hx0 : (0:ℝ) ≤ ((x % q : ℕ) : ℝ) := by positivity
  have hi' : (i:ℝ) < q := by exact_mod_cast hi
  have hj' : (j:ℝ) < q := by exact_mod_cast hj
  have hi0 : (0:ℝ) ≤ i := by positivity
  have hj0 : (0:ℝ) ≤ j := by positivity
  generalize ((x % q : ℕ) : ℝ) = c at *
  obtain ⟨h3, h4⟩ := lt_min_iff.1 h2
  rcases min_le_iff.1 h1 with h1 | h1 <;>
  rcases abs_cases ((i:ℝ) - c) with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;> rcases abs_cases ((j:ℝ) - c) with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
  rcases abs_cases ((i:ℝ) - j) with ⟨e3, s3⟩ | ⟨e3, s3⟩ <;> rw [e1] at h1 <;> rw [e2] at h3 h4 <;> rw [e3] <;> constructor <;> linarith
end Cyclic

section Arcs
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)}

/-- An arc within `a P` of a slot stays away from the arc beyond `b P`, if the perimeters have order `P`. -/
theorem Follows.arcs {D : ∀ n, EmbeddedDisk (M n)} {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {γ : ℝ → ST1.Sphere}
    (H : Follows D h γ) {P : ℕ → ℝ} {C : ℝ} (hP : ∀ᶠ n in atTop, 0 < P n)
    (hC : ∀ᶠ n in atTop, ((D n).filling.1 : ℝ) ≤ C * P n) (x : ℕ → ℕ) {a b : ℝ} (hab : a < b) :
    Apart2 (fun n => (D n).arc (x n) {i | (i:ℝ) ≤ a * P n}) (fun n => (D n).arc (x n) {i | b * P n < (i:ℝ)}) h := by
  obtain ⟨ε, hε, h1⟩ := H.apart (κ := (b - a) / (|C| + 1)) (div_pos (by linarith) (by positivity))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h1, hC, hP] with n h2 h3 h4 p hp q hq
  unfold EmbeddedDisk.arc at hp hq
  obtain ⟨i, ⟨hi, hi'⟩, hp⟩ := mem_iUnion₂.1 hp
  obtain ⟨j, ⟨hj, hj'⟩, hq⟩ := mem_iUnion₂.1 hq
  obtain ⟨g1, g2⟩ := cyc_sep hi hj (show (cyc _ (x n) i : ℝ) ≤ a * P n from hi') (show b * P n < (cyc _ (x n) j : ℝ) from hj')
  have hPC : ((D n).filling.1 : ℝ) ≤ (|C| + 1) * P n := h3.trans (by nlinarith [le_abs_self C])
  have hk : (b - a) / (|C| + 1) * (D n).filling.1 ≤ b * P n - a * P n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hPC]
  exact h2 i hi j hj (hk.trans g1) (g2.trans (by linarith)) p hp q hq
end Arcs

end CriticalFK.P1491
