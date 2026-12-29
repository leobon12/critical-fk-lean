import CriticalFK.P2179Defs
import CriticalFK.P2217Turn
import CriticalFK.P2178Plan

/-! P2250, part 1: families of slots which run into each other. `Into S S' τ v u w`: between the depths u and w every slot of S is a slot of S', and its number there is v + n, or v - n if τ. `Lands S d L`: in every interval of depths below L
there is a smaller one where S runs into the side d of a ring. `lands_step`: composition; `runs_of`: an interface which shows such slots runs along rings (`P2179.Runs`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2250
open I01 P1548 P2153 P2179
open P2178 (Shown SlotAt RimAt)

variable {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω)

/-- Slots of S between the depths u and w are slots of S'. -/
def Into (S S' : ℕ → ℕ → ℕ → Prop) (τ : Bool) (v : ℕ → ℤ) (u w : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ n x ℓ : ℕ, u * y.primary.scale j ≤ n → (n : ℝ) ≤ w * y.primary.scale j → (x : ℤ) = (if τ then v j - n else v j + n) → S j n ℓ → S' j x ℓ

/-- The constant v over the scale tends to κ. -/
def Tends (v : ℕ → ℤ) (κ : ℝ) : Prop := Tendsto (fun j => (v j : ℝ) / y.primary.scale j) atTop (𝓝 κ)

/-- In every interval of depths below L there is a smaller one where S runs along the side d of a ring. -/
def Lands (ω : Ω) (S : ℕ → ℕ → ℕ → Prop) (d : S12.Address) (L : ℝ) : Prop :=
  ∀ u w, 0 ≤ u → u < w → w ≤ L → ∃ u' w' g τ κ v, u < u' ∧ u' < w' ∧ w' < w ∧ Sides (surfaceInput y ω) g d ∧ 0 < low τ κ u' w' ∧ high τ κ u' w' < size (surfaceInput y ω) g d ∧ Tends y v κ ∧
    Into y S (fun j => Ring y ω j g d) τ v u' w'

variable {y} {ω : Ω}

theorem Tends.near {v : ℕ → ℤ} {κ : ℝ} (h : Tends y v κ) (hP : Tendsto y.primary.scale atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, |(v j : ℝ) - κ * y.primary.scale j| ≤ ε * y.primary.scale j := by
  filter_upwards [Metric.tendsto_nhds.1 h ε hε, hP.eventually_gt_atTop 0] with j h1 h2
  rw [Real.dist_eq] at h1
  have e : (v j : ℝ) - κ * y.primary.scale j = ((v j : ℝ) / y.primary.scale j - κ) * y.primary.scale j := by field_simp
  rw [e, abs_mul, abs_of_pos h2]
  exact mul_le_mul_of_nonneg_right h1.le h2.le

theorem Into.mono {S S' : ℕ → ℕ → ℕ → Prop} {τ : Bool} {v : ℕ → ℤ} {u w u' w' : ℝ} (h : Into y S S' τ v u w) (hP : Tendsto y.primary.scale atTop atTop) (h1 : u ≤ u') (h2 : w' ≤ w) : Into y S S' τ v u' w' := by
  filter_upwards [h, hP.eventually_gt_atTop 0] with j k1 k2 n x ℓ a b
  exact k1 n x ℓ ((mul_le_mul_of_nonneg_right h1 k2.le).trans a) (b.trans (mul_le_mul_of_nonneg_right h2 k2.le))

/-- **Composition.** -/
theorem lands_into {S S' : ℕ → ℕ → ℕ → Prop} {d : S12.Address} {L a b κ : ℝ} {τ : Bool} {v : ℕ → ℤ} (hP : Tendsto y.primary.scale atTop atTop) (H : Lands y ω S' d L) (h : Into y S S' τ v a b) (hv : Tends y v κ)
    (hab : a < b) (lo : 0 ≤ low τ κ a b) (hi : high τ κ a b ≤ L) :
    ∃ u' w' g τ κ v, a < u' ∧ u' < w' ∧ w' < b ∧ Sides (surfaceInput y ω) g d ∧ 0 < low τ κ u' w' ∧ high τ κ u' w' < size (surfaceInput y ω) g d ∧ Tends y v κ ∧ Into y S (fun j => Ring y ω j g d) τ v u' w' := by
  obtain ⟨p, q, g, τ', κ', v', h1, h2, h3, h4, h5, h6, h7, h8⟩ := H (low τ κ a b) (high τ κ a b) lo (by cases τ <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true] <;> linarith) hi
  have hd : 0 < (q - p) / 4 := by linarith
  set δ := (q - p) / 4 with hδ
  refine ⟨(if τ then κ - q else p - κ) + δ, (if τ then κ - p else q - κ) - δ, g, xor τ τ', if τ' then κ' - κ else κ' + κ, fun j => if τ' then v' j - v j else v' j + v j, ?_, ?_, ?_, h4, ?_, ?_, ?_, ?_⟩
  · cases τ <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true] at h1 h3 ⊢ <;> linarith
  · cases τ <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
  · cases τ <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true] at h1 h3 ⊢ <;> linarith
  · cases τ <;> cases τ' <;> simp only [low, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h5 ⊢ <;> linarith
  · cases τ <;> cases τ' <;> simp only [high, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h6 ⊢ <;> linarith
  · unfold Tends at hv h7 ⊢
    cases τ' <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact (h7.add hv).congr fun j => by push_cast; ring
    · exact (h7.sub hv).congr fun j => by push_cast; ring
  · have ha : a ≤ (if τ then κ - q else p - κ) + δ := by cases τ <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true] at h1 h3 ⊢ <;> linarith
    have hb : (if τ then κ - p else q - κ) - δ ≤ b := by cases τ <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true] at h1 h3 ⊢ <;> linarith
    have p0 : 0 ≤ p := lo.trans h1.le
    filter_upwards [h.mono hP ha hb, h8, hv.near hP hd, hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 n x ℓ m1 m2 m3 m4
    have k3' := abs_le.1 k3
    have k5 := mul_nonneg p0 k4.le
    set P := y.primary.scale j
    have wide : p * P ≤ ((if τ then v j - n else v j + n : ℤ) : ℝ) ∧ ((if τ then v j - n else v j + n : ℤ) : ℝ) ≤ q * P := by
      cases τ <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_mul, sub_mul] at m1 m2 ⊢ <;> push_cast <;> constructor <;> linarith [k3'.1, k3'.2]
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = if τ then v j - n else v j + n := ⟨_, Int.toNat_of_nonneg (by exact_mod_cast k5.trans wide.1)⟩
    have hz' : (z : ℝ) = ((if τ then v j - n else v j + n : ℤ) : ℝ) := by rw [← hz]; rfl
    refine k2 z x ℓ (hz' ▸ wide.1) (hz' ▸ wide.2) ?_ (k1 n z ℓ m1 m2 hz m4)
    rw [m3, hz]
    cases τ <;> cases τ' <;> simp <;> ring

/-- An interface which shows slots that land on rings, and has no gaps, runs along rings. -/
theorem runs_of {b : Block Ω} {q : BoundaryPort} {S : ℕ → ℕ → ℕ → Prop} {d : S12.Address} {L : ℝ} (hP : Tendsto y.primary.scale atTop atTop) (hF : Shown y (b.face y q) S L) (H : Lands y b.ω S d L)
    (hS : ∀ ψ < L, ∀ᶠ j in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ ψ * y.primary.scale j → ∃ ℓ, S j n ℓ) : Runs y b q d := by
  intro M hM u w h0 h1 h2
  obtain rfl := tendsto_nhds_unique hM hF.1
  obtain ⟨u', w', g, τ, κ, v, a1, a2, a3, a4, a5, a6, a7, a8⟩ := H u w h0 h1 h2
  have hd : 0 < (w' - u') / 4 := by linarith
  set δ := (w' - u') / 4 with hδ
  have u0 : 0 < u' := h0.trans_lt a1
  refine ⟨u' + δ, w' - δ, g, τ, κ, by linarith, by linarith, by linarith, a4, ?_, ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · cases τ <;> simp only [low, Bool.false_eq_true, ite_false, ite_true] at a5 ⊢ <;> linarith
  · cases τ <;> simp only [high, Bool.false_eq_true, ite_false, ite_true] at a6 ⊢ <;> linarith
  · filter_upwards [a8, hF.2 w' (a3.trans_le h2), a7.near hP hε, a7.near hP a5, hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 k5 a ha m1 m2
    set P := y.primary.scale j
    have hδP := mul_pos hd k5
    rw [add_mul] at m1
    rw [sub_mul] at m2
    have wide : (0 : ℝ) ≤ ((if τ then v j - a.2 else v j + a.2 : ℤ) : ℝ) := by
      have k4 := (abs_le.1 k4).1
      cases τ <;> simp only [low, Bool.false_eq_true, ite_false, ite_true, add_mul, sub_mul] at k4 ⊢ <;> push_cast <;> linarith
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = if τ then v j - a.2 else v j + a.2 := ⟨_, Int.toNat_of_nonneg (by exact_mod_cast wide)⟩
    have hz' : (z : ℝ) = ((if τ then v j - a.2 else v j + a.2 : ℤ) : ℝ) := by rw [← hz]; rfl
    refine ⟨z, k1 a.2 z a.1 (by linarith) (by linarith) hz ((k2 a.2 a.1 (by linarith)).1 ha), ?_⟩
    rw [hz']
    refine le_of_eq_of_le ?_ k3
    cases τ <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> congr 1 <;> ring
  · filter_upwards [a8, hF.2 w' (a3.trans_le h2), hS w' (a3.trans_le h2), a7.near hP hε, a7.near hP hd, hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 k6 k5 x m1 m2
    set P := y.primary.scale j
    have k6 := abs_le.1 k6
    have hu : 0 < u' * P := mul_pos u0 k5
    have wide : u' * P ≤ ((if τ then v j - x else x - v j : ℤ) : ℝ) ∧ ((if τ then v j - x else x - v j : ℤ) : ℝ) ≤ w' * P := by
      cases τ <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true, add_mul, sub_mul] at m1 m2 ⊢ <;> push_cast <;> constructor <;> linarith [k6.1, k6.2]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = if τ then v j - x else x - v j := ⟨_, Int.toNat_of_nonneg (by exact_mod_cast hu.le.trans wide.1)⟩
    have hn' : (n : ℝ) = ((if τ then v j - x else x - v j : ℤ) : ℝ) := by rw [← hn]; rfl
    rw [← hn'] at wide
    have n0 : 0 < n := by exact_mod_cast hu.trans_le wide.1
    obtain ⟨ℓ, hℓ⟩ := k3 n n0 wide.2
    refine ⟨(ℓ,n), (k2 n ℓ wide.2).2 n0 hℓ, k1 n x ℓ wide.1 wide.2 (by rw [hn]; cases τ <;> simp) hℓ, ?_⟩
    change |(x : ℝ) - spot τ (κ * P) n| ≤ _
    rw [hn']
    refine le_of_eq_of_le ?_ k4
    cases τ <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> congr 1 <;> ring

end CriticalFK.P2250
#print axioms CriticalFK.P2250.runs_of
