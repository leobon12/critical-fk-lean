import CriticalFK.P2181Rule
import CriticalFK.P1648Main

/-! P2266, part 1, lists and limits. A slice F of a ring against the whole rim B of a fresh caller (list G = B with the numbers 0, 1, 2, …).
Three forms: no common label (`off_facts`); F runs with the rim from the place u on (`fwd_facts`, blue side of the central ring); F runs against the rim, the place r of the ring being the slot -r modulo N (`back_facts`, inner sides).
In each form the three facts of `P2181.Gap6` hold: `Broad`, `Tip` with the first slot of the rim as only single slot (`Turn`), `Lone`. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2266
open I01 P965 P1645 P1647 P2181
open P1648 hiding sg

variable {P : ℕ → ℝ} {F G : ℕ → List (ℕ × ℕ)}

/-- `P2181.Round` for the lists alone. -/
def Turn (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (φ : ℝ) : Prop := φ = 0 ∧ ∃ M, Tendsto (fun j => ((G j).length : ℝ) / P j) atTop (𝓝 M) ∧ Vis P F G 0 M

/-- The three facts. -/
def Facts (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (X : ℝ → Prop) : Prop := Broad P F G ∧ Tip P F G X ∧ ∀ σ o φ, Com P F G σ o φ → Lone P F G σ

/-- A place of a long run gives common slots. -/
theorem com_hit (hP : Tendsto P atTop atTop) (hF : Full P F) {σ : Bool} {o φ : ℝ} (h : Com P F G σ o φ) :
    0 < φ ∧ ∃ d c : ℕ → ℕ, (∀ᶠ j in atTop, Hit (F j) (G j) (d j) (c j) ∧ 1 ≤ d j) ∧ Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ) ∧ Tendsto (fun j => (c j : ℝ) / P j) atTop (𝓝 (o + sg σ * φ)) := by
  obtain ⟨L, h1, α, β, h2, h3, h4, h5, v, h6, h7⟩ := h
  have hφ : 0 < φ := h2.trans_lt h3
  have hd : Tendsto (fun j => (⌊φ * P j⌋₊ : ℝ) / P j) atTop (𝓝 φ) := (tendsto_nat_floor_mul_div_atTop hφ.le).comp hP
  have key : ∀ᶠ j in atTop, ∃ c : ℕ, Hit (F j) (G j) ⌊φ * P j⌋₊ c ∧ 1 ≤ ⌊φ * P j⌋₊ ∧ (c : ℤ) = v j + sg σ * ⌊φ * P j⌋₊ := by
    filter_upwards [h7, hF.2, hd.eventually_const_lt h3, hd.eventually_lt_const h4, (hd.eventually_lt h1 (h4.trans h5)), hP.eventually_gt_atTop 0, hd.eventually_const_lt hφ] with j a1 a2 a3 a4 a5 a6 a7
    rw [lt_div_iff₀ a6] at a3 a7
    rw [div_lt_iff₀ a6] at a4
    rw [div_lt_div_iff_of_pos_right a6] at a5
    have b1 : 1 ≤ ⌊φ * P j⌋₊ := by rw [zero_mul] at a7; exact_mod_cast a7
    obtain ⟨w, hw⟩ := a2.1 _ b1 (by exact_mod_cast a5)
    obtain ⟨⟨w', c⟩, c1, c2, c3⟩ := a1 _ hw a3.le a4.le
    obtain rfl : w' = w := c2
    exact ⟨c, ⟨w', hw, c1⟩, b1, by unfold sg; dsimp only at c3; linarith⟩
  let c : ℕ → ℕ := fun j => if h : ∃ c : ℕ, Hit (F j) (G j) ⌊φ * P j⌋₊ c ∧ 1 ≤ ⌊φ * P j⌋₊ ∧ (c : ℤ) = v j + sg σ * ⌊φ * P j⌋₊ then h.choose else 0
  have hc : ∀ᶠ j in atTop, Hit (F j) (G j) ⌊φ * P j⌋₊ (c j) ∧ 1 ≤ ⌊φ * P j⌋₊ ∧ (c j : ℤ) = v j + sg σ * ⌊φ * P j⌋₊ := key.mono fun j hj => by
    simp only [c]; rw [dite_eq_left hj]; exact hj.choose_spec
  refine ⟨hφ, _, c, hc.mono fun j h => ⟨h.1, h.2.1⟩, hd, (h6.add (hd.const_mul (sg σ : ℝ))).congr' (hc.mono fun j h => ?_)⟩
  have : (c j : ℝ) = v j + sg σ * (⌊φ * P j⌋₊ : ℝ) := by exact_mod_cast h.2.2
  dsimp only; rw [this]; ring

/-- A long run goes on for a while. -/
theorem com_more {σ : Bool} {o φ : ℝ} (h : Com P F G σ o φ) : ∃ φ', φ' ≠ φ ∧ Com P F G σ o φ' := by
  obtain ⟨L, h1, α, β, h2, h3, h4, h5, h6⟩ := h
  exact ⟨(φ + β) / 2, by intro h; linarith, L, h1, α, β, h2, by linarith, by linarith, h5, h6⟩

/-- **No common label.** -/
theorem off_facts (hP : Tendsto P atTop atTop) (hF : Full P F) (h : ∀ᶠ j in atTop, ∀ d c, ¬ Hit (F j) (G j) d c) {X : ℝ → Prop} (hX : ∀ φ, X φ → Turn P F G φ) : Facts P F G X := by
  have none : ∀ σ o φ, ¬ Com P F G σ o φ := fun σ o φ hc => by
    obtain ⟨-, d, c, h1, -⟩ := com_hit hP hF hc
    obtain ⟨j, a, b⟩ := (h.and h1).exists
    exact a _ _ b.1
  refine ⟨fun d c φ v h1 _ _ => ?_, ⟨fun d φ h1 _ => ?_, fun φ hφ => ?_⟩, fun σ o φ hc => (none _ _ _ hc).elim⟩
  · obtain ⟨j, a, b⟩ := (h1.and_eventually h).exists
    exact (b _ _ a.1).elim
  · obtain ⟨j, a, b⟩ := (h1.and_eventually h).exists
    exact (b _ _ a).elim
  · obtain ⟨-, M, -, hv⟩ := hX φ hφ
    obtain ⟨σ, o, ψ, hc, -⟩ := hv 1 one_pos
    exact (none _ _ _ hc).elim

/-- One value along the slice: number c = u + d (s = false) or c = N - u - d, for the common slots with 1 ≤ d. -/
structure Line (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (s : Bool) (K : ℕ → ℤ) (L κ : ℝ) : Prop where
  pos : 0 < L
  len : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L)
  lim : Tendsto (fun j => (K j : ℝ) / P j) atTop (𝓝 κ)
  all : ∀ᶠ j in atTop, ∀ a ∈ F j, 1 ≤ a.2 → ∃ c ∈ G j, c.1 = a.1 ∧ (c.2 : ℤ) = K j + sg s * a.2
  hit : ∀ᶠ j in atTop, ∀ d c, Hit (F j) (G j) d c → 1 ≤ d → (c : ℤ) = K j + sg s * d
  top : ∀ᶠ j in atTop, ∀ d c, Hit (F j) (G j) d c → d < (F j).length

namespace Line
variable {s : Bool} {K : ℕ → ℤ} {L κ : ℝ}

theorem com (H : Line P F G s K L κ) (hP : Tendsto P atTop atTop) {φ : ℝ} (h1 : 0 < φ) (h2 : φ < L) : Com P F G s κ φ := by
  refine ⟨L, H.len, φ / 2, (φ + L) / 2, by linarith, by linarith, by linarith, by linarith, K, H.lim, ?_⟩
  filter_upwards [H.all, hP.eventually_gt_atTop 0] with j a1 a2 a ha a3 _
  have : (0 : ℝ) < a.2 := (mul_pos (half_pos h1) a2).trans_le a3
  obtain ⟨c, c1, c2, c3⟩ := a1 a ha (by exact_mod_cast this)
  exact ⟨c, c1, c2, by rw [c3]; unfold sg; ring⟩

theorem vis (H : Line P F G s K L κ) (hP : Tendsto P atTop atTop) {φ : ℝ} (h1 : 0 ≤ φ) (h2 : φ ≤ L) : Vis P F G φ (κ + sg s * φ) := by
  intro ε hε
  have hc : φ ∈ closure (Ioo 0 L) := by rw [closure_Ioo H.pos.ne]; exact ⟨h1, h2⟩
  obtain ⟨ψ, hψ, hd⟩ := Metric.mem_closure_iff.1 hc ε hε
  rw [dist_comm, Real.dist_eq] at hd
  refine ⟨s, κ, ψ, H.com hP hψ.1 hψ.2, hd, ?_⟩
  rcases sg_cases s with e | e <;> rw [e] <;> push_cast
  · rwa [show κ + 1 * ψ - (κ + 1 * φ) = ψ - φ by ring]
  · rwa [show κ + -1 * ψ - (κ + -1 * φ) = -(ψ - φ) by ring, abs_neg]

/-- Every long run lies on the line. -/
theorem on (H : Line P F G s K L κ) (hP : Tendsto P atTop atTop) (hF : Full P F) {σ : Bool} {o φ : ℝ} (h : Com P F G σ o φ) : 0 < φ ∧ o + sg σ * φ = κ + sg s * φ := by
  obtain ⟨h0, d, c, h1, h2, h3⟩ := com_hit hP hF h
  refine ⟨h0, tendsto_nhds_unique h3 ((H.lim.add (h2.const_mul (sg s : ℝ))).congr' ?_)⟩
  filter_upwards [h1, H.hit] with j a1 a2
  have : (c j : ℝ) = K j + sg s * (d j : ℝ) := by exact_mod_cast a2 _ _ a1.1 a1.2
  rw [this]; ring

theorem way (H : Line P F G s K L κ) (hP : Tendsto P atTop atTop) (hF : Full P F) {σ : Bool} {o φ : ℝ} (h : Com P F G σ o φ) : σ = s := by
  obtain ⟨φ', hne, h'⟩ := com_more h
  have e1 := (H.on hP hF h).2
  have e2 := (H.on hP hF h').2
  by_contra h0
  have e3 : (sg σ : ℝ) = -sg s := by cases σ <;> cases s <;> simp [sg] at h0 ⊢
  rw [e3] at e1 e2
  have e4 : (sg s : ℝ) * (φ' - φ) = 0 := by linarith
  rcases mul_eq_zero.1 e4 with h | h
  · rcases sg_cases s with e | e <;> rw [e] at h <;> norm_num at h
  · exact hne (by linarith)

/-- What is seen at the place 0. -/
theorem zero (H : Line P F G s K L κ) (hP : Tendsto P atTop atTop) (hF : Full P F) {v : ℝ} (h : Vis P F G 0 v) : v = κ := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨σ, o, ψ, h1, h2, h3⟩ := h (ε / 2) (half_pos hε)
  rw [(H.on hP hF h1).2] at h3
  rw [Real.dist_eq, abs_le]
  rw [abs_lt] at h2 h3
  rcases sg_cases s with e | e <;> rw [e] at h3 <;> push_cast at h3 <;> constructor <;> linarith

/-- Limits of common slots with 1 ≤ d, or on the line. -/
theorem trace (H : Line P F G s K L κ) (hP : Tendsto P atTop atTop) {d c : ℕ → ℕ} {φ v : ℝ} (h : ∃ᶠ j in atTop, Hit (F j) (G j) (d j) (c j) ∧ (c j : ℤ) = K j + sg s * d j)
    (h1 : Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ)) (h2 : Tendsto (fun j => (c j : ℝ) / P j) atTop (𝓝 v)) : Vis P F G φ v := by
  have a1 : 0 ≤ φ := ge_of_tendsto h1 ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  have a2 : φ ≤ L := le_often h1 H.len ((h.and_eventually (H.top.and (hP.eventually_gt_atTop 0))).mono fun j ⟨b1, b2, b3⟩ => div_le_div_of_nonneg_right (by exact_mod_cast (b2 _ _ b1.1).le) b3.le)
  have a3 : v = κ + sg s * φ := by
    refine tendsto_nhds_unique_of_frequently_eq h2 (H.lim.add (h1.const_mul (sg s : ℝ))) (h.mono fun j hj => ?_)
    have : (c j : ℝ) = K j + sg s * (d j : ℝ) := by exact_mod_cast hj.2
    rw [this]; ring
  rw [a3]; exact H.vis hP a1 a2

end Line

theorem hit_rel {B : List ℕ} {S : List (ℕ × ℕ)} {d c : ℕ} : Hit S B.zipIdx d c ↔ Rel B S c d := by
  constructor
  · rintro ⟨v, h1, h2⟩; exact ⟨c, v, d, rfl, rfl, List.mem_zipIdx_iff_getElem?.1 h2, h1⟩
  · rintro ⟨p, v, e, h1, h2, h3, h4⟩
    obtain rfl : p = c := by exact_mod_cast h1
    obtain rfl : e = d := by exact_mod_cast h2
    exact ⟨v, h4, List.mem_zipIdx_iff_getElem?.2 h3⟩

theorem arc_length (B : List ℕ) (f : ℕ → ℕ) (u w : ℕ) : (arc B f u w).zipIdx.length = w - u := by simp [arc]

/-- Every entry of a slice of a rim stands on the rim. -/
theorem arc_hit {B : List ℕ} {f : ℕ → ℕ} {u w : ℕ} (hf : ∀ r < w, f r < B.length) {a : ℕ × ℕ} (ha : a ∈ (arc B f u w).zipIdx) : ∃ c ∈ B.zipIdx, c.1 = a.1 ∧ Hit (arc B f u w).zipIdx B.zipIdx a.2 c.2 := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (arc_mem hf (List.mem_map_of_mem ha))
  exact ⟨(a.1, p), List.mem_zipIdx_iff_getElem?.2 hp, rfl, a.1, ha, List.mem_zipIdx_iff_getElem?.2 hp⟩

section forms
variable {B : ℕ → List ℕ} {N u w : ℕ → ℕ} {M U V : ℝ}

theorem size_lim (hu : Tendsto (fun j => (u j : ℝ) / P j) atTop (𝓝 U)) (hw : Tendsto (fun j => (w j : ℝ) / P j) atTop (𝓝 V)) (h : ∀ᶠ j in atTop, u j ≤ w j ∧ (F j).length = w j - u j) :
    Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 (V - U)) :=
  (hw.sub hu).congr' (h.mono fun j ⟨h1, h2⟩ => by dsimp only; rw [h2, Nat.cast_sub h1, sub_div])

/-- **The slice runs with the rim.** -/
theorem fwd_facts (hP : Tendsto P atTop atTop) (hF : Full P F) (hu : Tendsto (fun j => (u j : ℝ) / P j) atTop (𝓝 U)) (hw : Tendsto (fun j => (w j : ℝ) / P j) atTop (𝓝 V)) (hUV : U < V)
    (e : ∀ᶠ j in atTop, (B j).Nodup ∧ u j ≤ w j ∧ w j ≤ (B j).length ∧ F j = (arc (B j) id (u j) (w j)).zipIdx ∧ G j = (B j).zipIdx) : Facts P F G (Turn P F G) := by
  have hh : ∀ᶠ j in atTop, ∀ d c, Hit (F j) (G j) d c ↔ d < w j - u j ∧ c = u j + d := by
    filter_upwards [e] with j ⟨h1, h2, h3, h4, h5⟩ d c
    rw [h5, hit_rel, fwd_rel h1 h3 h4]; omega
  have H : Line P F G false (fun j => u j) (V - U) U := by
    refine ⟨by linarith, size_lim hu hw (e.mono fun j ⟨_, h2, _, h4, _⟩ => ⟨h2, by rw [h4, arc_length]⟩), by simpa using hu, ?_, ?_, ?_⟩
    · filter_upwards [e, hh] with j ⟨h1, h2, h3, h4, h5⟩ h6 a ha _
      rw [h4] at ha
      obtain ⟨c, c1, c2, c3⟩ := arc_hit (f := id) (fun r hr => hr.trans_le h3) ha
      rw [← h4, ← h5, h6] at c3
      exact ⟨c, h5 ▸ c1, c2, by simp [sg, c3.2]⟩
    · filter_upwards [hh] with j h d c h1 _
      simp [sg, ((h d c).1 h1).2]
    · filter_upwards [hh, e] with j h ⟨_, _, _, h4, _⟩ d c h1
      rw [h4, arc_length]; exact ((h d c).1 h1).1
  have hM : ∀ M, Tendsto (fun j => ((G j).length : ℝ) / P j) atTop (𝓝 M) → V ≤ M := fun M h => le_of_tendsto_of_tendsto hw h (by
    filter_upwards [e, hP.eventually_gt_atTop 0] with j ⟨_, _, h3, _, h5⟩ h6
    exact div_le_div_of_nonneg_right (by rw [h5, List.length_zipIdx]; exact_mod_cast h3) h6.le)
  have line : ∀ {d c : ℕ → ℕ}, (∃ᶠ j in atTop, Hit (F j) (G j) (d j) (c j)) → ∃ᶠ j in atTop, Hit (F j) (G j) (d j) (c j) ∧ (c j : ℤ) = u j + sg false * d j := fun h =>
    (h.and_eventually hh).mono fun j ⟨a, b⟩ => ⟨a, by simp [sg, ((b _ _).1 a).2]⟩
  refine ⟨fun d c φ v h1 h2 h3 => H.trace hP (line (h1.mono fun j a => a.1)) h2 h3, ⟨fun d φ h1 h2 => .inl (H.trace hP (c := fun _ => 0) (line h1) h2 (by simp)), ?_⟩, fun σ o φ hc => ?_⟩
  · rintro φ ⟨-, M, h1, h2⟩
    have := H.zero hP hF h2
    linarith [hM M h1]
  · obtain rfl := H.way hP hF hc
    intro d c d' c' h1 h2 _
    filter_upwards [h1, h2, hh] with j a1 a2 a3
    have b1 := ((a3 _ _).1 a1).2
    have b2 := ((a3 _ _).1 a2).2
    simp only [val, sg]; push_cast [b1, b2]; simp

/-- **The slice runs against the rim**, from the slot 0 on. -/
theorem back_facts (hP : Tendsto P atTop atTop) (hF : Full P F) (hN : Tendsto (fun j => (N j : ℝ) / P j) atTop (𝓝 M)) (hu : Tendsto (fun j => (u j : ℝ) / P j) atTop (𝓝 U)) (hw : Tendsto (fun j => (w j : ℝ) / P j) atTop (𝓝 V)) (hUV : U < V)
    (h0 : U = 0 → ∀ᶠ j in atTop, u j = 0)
    (e : ∀ᶠ j in atTop, (B j).Nodup ∧ (B j).length = N j ∧ u j ≤ w j ∧ w j ≤ N j ∧ F j = (arc (B j) (fun r => (N j - r) % N j) (u j) (w j)).zipIdx ∧ G j = (B j).zipIdx) : Facts P F G (Turn P F G) := by
  have hh : ∀ᶠ j in atTop, ∀ d c, Hit (F j) (G j) d c ↔ d < w j - u j ∧ ((1 ≤ u j + d ∧ (c : ℤ) = N j - u j - d) ∨ (u j = 0 ∧ d = 0 ∧ c = 0)) := by
    filter_upwards [e] with j ⟨h1, h2, h3, h4, h5, h6⟩ d c
    rw [h6, hit_rel, back_rel h1 h2 h4 h5]; omega
  have pU : 0 ≤ U := ge_of_tendsto hu ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  have hVM : V ≤ M := le_of_tendsto_of_tendsto hw hN (by
    filter_upwards [e, hP.eventually_gt_atTop 0] with j ⟨_, _, _, h3, _⟩ h6
    exact div_le_div_of_nonneg_right (by exact_mod_cast h3) h6.le)
  have hlen := size_lim hu hw (F := F) (e.mono fun j ⟨_, _, h2, _, h4, _⟩ => ⟨h2, by rw [h4, arc_length]⟩)
  have hK : Tendsto (fun j => (((N j : ℤ) - u j : ℤ) : ℝ) / P j) atTop (𝓝 (M - U)) := (hN.sub hu).congr fun j => by push_cast; rw [sub_div]
  have H : Line P F G true (fun j => (N j : ℤ) - u j) (V - U) (M - U) := by
    refine ⟨by linarith, hlen, hK, ?_, ?_, ?_⟩
    · filter_upwards [e, hh] with j ⟨h1, h2, h3, h4, h5, h6⟩ h7 a ha h8
      rw [h5] at ha
      obtain ⟨c, c1, c2, c3⟩ := arc_hit (fun r hr => by rw [h2]; exact Nat.mod_lt _ (by omega)) ha
      rw [← h5, ← h6, h7] at c3
      exact ⟨c, h6 ▸ c1, c2, by simp only [sg, ite_true]; omega⟩
    · filter_upwards [hh] with j h d c h1 h2
      have := (h d c).1 h1
      simp only [sg, ite_true]; omega
    · filter_upwards [hh, e] with j h ⟨_, _, _, _, h4, _⟩ d c h1
      rw [h4, arc_length]; exact ((h d c).1 h1).1
  have hG : Tendsto (fun j => ((G j).length : ℝ) / P j) atTop (𝓝 M) := hN.congr' (e.mono fun j ⟨_, h2, _, _, _, h6⟩ => by dsimp only; rw [h6, List.length_zipIdx, h2])
  refine ⟨fun d c φ v h1 h2 h3 => H.trace hP ((h1.and_eventually hh).mono fun j ⟨a, b⟩ => ⟨a.1, ?_⟩) h2 h3, ⟨fun d φ h1 h2 => .inr ?_, ?_⟩, fun σ o φ hc => ?_⟩
  · have := (b _ _).1 a.1
    simp only [sg, ite_true]; omega
  · have h3 : ∃ᶠ j in atTop, u j = 0 ∧ d j = 0 := (h1.and_eventually (hh.and e)).mono fun j ⟨a, b, _, _, _, h4, _⟩ => by
      have := (b _ _).1 a
      omega
    have e1 : φ = 0 := tendsto_nhds_unique_of_frequently_eq h2 tendsto_const_nhds (h3.mono fun j a => by rw [a.2]; simp)
    have e2 : U = 0 := tendsto_nhds_unique_of_frequently_eq hu tendsto_const_nhds (h3.mono fun j a => by rw [a.1]; simp)
    refine ⟨e1, M, hG, ?_⟩
    have := H.vis hP le_rfl H.pos.le
    rwa [e2, mul_zero, sub_zero, add_zero] at this
  · rintro φ ⟨rfl, M', h1, h2⟩
    obtain rfl := tendsto_nhds_unique h1 hG
    have e2 : U = 0 := by have := H.zero hP hF h2; linarith
    refine ⟨fun _ => 0, fun _ => 0, ?_, by simp, by simp⟩
    filter_upwards [hh, h0 e2, hw.eventually_const_lt (show (0 : ℝ) < V by linarith), hP.eventually_gt_atTop 0] with j a1 a2 a3 a4
    have : 0 < w j := by rw [lt_div_iff₀ a4, zero_mul] at a3; exact_mod_cast a3
    exact (a1 0 0).2 ⟨by omega, .inr ⟨a2, rfl, rfl⟩⟩
  · obtain rfl := H.way hP hF hc
    intro d c d' c' h1 h2 h3
    by_contra h4
    rw [not_eventually] at h4
    -- different values: one of them is N - u, the other one is the value 0 of the slot 0
    have two : ∀ᶠ j in atTop, val true (d j) (c j) ≠ val true (d' j) (c' j) → |val true (d j) (c j) - val true (d' j) (c' j)| = (N j : ℤ) - u j ∧
        (Last (F j) (G j) true (d j) (c j) → Last (F j) (G j) true (d' j) (c' j) → |(d j : ℤ) - d' j| = (w j : ℤ) - u j - 1) := by
      have big : ∀ᶠ j in atTop, 2 ≤ w j - u j := by
        have := (hlen.pos_mul_atTop (show (0 : ℝ) < V - U by linarith) hP).eventually_ge_atTop 2
        filter_upwards [this, e, hP.eventually_gt_atTop 0] with j a1 ⟨_, _, _, _, h4, _⟩ a3
        rw [div_mul_cancel₀ _ a3.ne', h4, arc_length] at a1
        exact_mod_cast a1
      filter_upwards [h1, h2, hh, e, big] with j a1 a2 a3 ⟨_, _, a4, a5, _⟩ a6 hne
      have b1 := (a3 _ _).1 a1
      have b2 := (a3 _ _).1 a2
      have end_ : ∀ {x z : ℕ}, 1 ≤ u j + x → x < w j - u j → (z : ℤ) = N j - u j - x → Last (F j) (G j) true x z → x = w j - u j - 1 := fun {x z} k1 k2 k3 k4 => by
        have k5 : Hit (F j) (G j) (w j - u j - 1) (N j - u j - (w j - u j - 1)) := (a3 _ _).2 ⟨by omega, .inl ⟨by omega, by omega⟩⟩
        have := k4.2 _ _ k5 (by simp only [val, sg, ite_true]; omega)
        omega
      simp only [val, sg, ite_true] at hne ⊢
      rcases b1.2 with x | x <;> rcases b2.2 with x' | x'
      · omega
      · refine ⟨by rw [abs_of_nonneg (by omega)]; omega, fun l1 _ => ?_⟩
        have := end_ x.1 b1.1 x.2 l1
        rw [abs_of_nonneg (by omega)]; omega
      · refine ⟨by rw [abs_of_nonpos (by omega)]; omega, fun _ l2 => ?_⟩
        have := end_ x'.1 b2.1 x'.2 l2
        rw [abs_of_nonpos (by omega)]; omega
      · omega
    rcases h3 with h3 | ⟨h5, h3⟩
    · have h6 := h3.abs
      have : (|(0 : ℝ)|) = M - U := tendsto_nhds_unique_of_frequently_eq h6 hK ((h4.and_eventually (two.and (hP.eventually_gt_atTop 0))).mono fun j ⟨a, b, c⟩ => by
        rw [abs_div, abs_of_pos c, ← (b a).1]; push_cast; rfl)
      rw [abs_zero] at this; linarith
    · have h6 := h3.abs
      have h7 : Tendsto (fun j => (((w j : ℤ) - u j - 1 : ℤ) : ℝ) / P j) atTop (𝓝 (V - U)) := by
        have := (hw.sub hu).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP)
        rw [sub_zero] at this
        exact this.congr fun j => by push_cast; rw [sub_div, sub_div]
      have : (|(0 : ℝ)|) = V - U := tendsto_nhds_unique_of_frequently_eq h6 h7 ((h4.and_eventually (two.and (h5.and (hP.eventually_gt_atTop 0)))).mono fun j ⟨a, b, l, c⟩ => by
        rw [abs_div, abs_of_pos c, ← (b a).2 l.1 l.2]; push_cast; rfl)
      rw [abs_zero] at this; linarith

end forms
end CriticalFK.P2266
