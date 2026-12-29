import CriticalFK.P482Frame
import CriticalFK.S48StatementsFinite
import CriticalFK.S48StatementsLevel

/-! **S3 of S48** (page 78, Lemma 5.15 for the closed side): maps of the closed sides with uniform lifts, dense images
and the boundary labels of the limit are uniformly near frames. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P482
open ST1 S03 S48

/-- Choice of approximations with errors tending to zero. -/
theorem diag {X : Type*} {A : X → Prop} {E : ℕ → X → ℝ → Prop} (mono : ∀ n x a b, a ≤ b → E n x a → E n x b)
    (hex : ∃ x, A x) (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ x, A x ∧ E n x ε) :
    ∃ x : ℕ → X, (∀ n, A (x n)) ∧ ∀ ε > 0, ∀ᶠ n in atTop, E n (x n) ε := by
  classical
  obtain ⟨x₀, hx₀⟩ := hex
  let P : ℕ → ℕ → Prop := fun n j => ∃ x, A x ∧ E n x (1 / (j + 1))
  let m : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  refine ⟨fun n => if hP : P n (m n) then hP.choose else x₀, fun n => ?_, fun ε hε => ?_⟩
  · dsimp only; split_ifs with hP
    · exact hP.choose_spec.1
    · exact hx₀
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    filter_upwards [h _ (Nat.one_div_pos_of_nat (n := j) (α := ℝ)), eventually_ge_atTop j] with n h1 h2
    have h3 : P n (m n) := Nat.findGreatest_spec (P := P n) h2 h1
    have h4 : j ≤ m n := Nat.le_findGreatest h2 h1
    rw [dite_eq_left h3]
    exact mono _ _ _ _ ((Nat.one_div_le_one_div h4).trans hj.le) h3.choose_spec.2

/-- A frame on a given exact cap with the labels of the limit on the interface. -/
theorem start_frame (h : CapSphere) {D : S08.Filling} (hk : 0 < D.1) {J : I01.JoinedDisk D.1 D.2} (hJ : J.Exact)
    {y : LoopDisk} (hy : RegularDisk y) : ∃ F : Frame D, F.cap = J ∧ F.place '' capSide F.cap = closedDisc ∧
      corner F.cap hk 0 ∈ capSide F.cap ∧ ∀ θ, Qr F hk θ 1 = y.label θ := by
  obtain ⟨-, h1, -, F, rfl, hd⟩ := (h D hk).2 J hJ
  have h0 : corner F.cap hk 0 ∈ capSide F.cap := by
    obtain ⟨a, ha⟩ := corner_cell D F.cap hJ hk
    exact h1 a (ha ▸ mem_singleton _)
  obtain ⟨W, hW, hW', hl⟩ := labelled hy F hk hd h0
  exact ⟨move F W hW, rfl, move_disc F W hW hW' hd, h0, hl⟩

theorem toC_coe (z : ℂ) : toC (OnePoint.some z) = z := rfl

section
variable {D : S08.Filling} (F : Frame D) (hd : F.place '' capSide F.cap = closedDisc)
include hd

theorem side_iff (x : Cap F.cap) : x ∈ capSide F.cap ↔ F.place x ∈ closedDisc := by
  rw [← hd, F.place.injective.mem_set_image]

theorem side_symm {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : F.place.symm (OnePoint.some z) ∈ capSide F.cap := by
  rw [side_iff F hd, Homeomorph.apply_symm_apply]; exact ⟨z, hz, rfl⟩

theorem side_toC {x : Cap F.cap} (hx : x ∈ capSide F.cap) :
    toC (F.place x) ∈ closedBall (0:ℂ) 1 ∧ F.place x = OnePoint.some (toC (F.place x)) := by
  obtain ⟨z, hz, e⟩ := (side_iff F hd x).1 hx
  rw [← e]; exact ⟨hz, rfl⟩
end

/-- **S3.** -/
theorem NearHomeomorphism_of (h : CriticalFK.S48.CapSphere) : CriticalFK.S48.NearHomeomorphism := by
  intro D J y hy hT hpos hJ G hG hb hl
  choose F hF hd h0 hQ using fun n => start_frame h (hpos n) (hJ n) hy
  obtain rfl : J = fun n => (F n).cap := (funext hF).symm
  clear hF
  dsimp only at G hG hb hl hJ
  let G' : ℕ → ℂ → ℂ := fun n z => G n ((F n).place.symm (OnePoint.some z))
  have hG' : ∀ n x, x ∈ capSide (F n).cap → G' n (toC ((F n).place x)) = G n x := by
    intro n x hx
    change G n ((F n).place.symm (OnePoint.some (toC ((F n).place x)))) = _
    rw [← (side_toC (F n) (hd n) hx).2, Homeomorph.symm_apply_apply]
  have hkey : ∀ ε > 0, ∀ᶠ n in atTop, ∃ W : ℂ ≃ₜ ℂ, (W '' closedBall 0 1 = closedBall 0 1 ∧
      W '' sphere 0 1 = sphere 0 1) ∧ ∀ z ∈ closedBall (0:ℂ) 1, dist (W z) (G' n z) < ε := by
    intro ε hε
    have := disc_near (G := G') (fun n => ?_) (fun n z hz => (hG n).2 (side_symm _ (hd n) hz)) (fun ε hε => ?_)
      ⟨fun ε hε => ?_, fun ε hε => ?_⟩ hε
    · filter_upwards [this] with n hn
      obtain ⟨W, h1, h2, h3⟩ := hn
      exact ⟨W, ⟨h1, h2⟩, h3⟩
    · exact (hG n).1.comp ((F n).place.symm.continuous.comp OnePoint.continuous_coe).continuousOn
        fun z hz => side_symm _ (hd n) hz
    · obtain ⟨δ, hδ, hL⟩ := label_near hy (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      filter_upwards [hb _ (half_pos hε), hT.eventually_ge_atTop (N + 1)] with n h1 h2 u hu
      obtain ⟨t, ht⟩ := label_onto hy (mem_sphere_zero_iff_norm.1 hu)
      have hkR : (0:ℝ) < (D n).1 := by exact_mod_cast hpos n
      set θ := Int.fract t with hθ
      have e1 : y.label θ = u := by
        rw [← ht, hθ, ← label_perZ (Int.fract t) ⌊t⌋, Int.fract_add_floor]
      have h3 : 0 ≤ θ * (D n).1 := mul_nonneg (Int.fract_nonneg _) hkR.le
      have h4 : θ * (D n).1 < (D n).1 := by nlinarith [Int.fract_lt_one t]
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 h3)
      have hiD : i < (D n).1 := by
        have := Int.floor_lt.2 (show θ * (D n).1 < ((D n).1 : ℤ) by exact_mod_cast h4)
        rw [hi] at this; exact_mod_cast this
      obtain ⟨b, τ, hτ, e2, -⟩ := strip_rep (M := lay (F n).cap) (f := fl (F n).cap (hpos n)) ⌊θ * (D n).1⌋
        (y := Int.fract (θ * (D n).1)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have e3 : (F n).place (band (F n).cap (hpos n) θ 1) = OnePoint.some u := by
        have := Qr_spec (F n) (hpos n) (hd n) (h0 n) θ 1
        rwa [cl_eq (by simp), hQ n, e1] at this
      have e4 : (F n).place.symm (OnePoint.some u) = spot (F n).cap (fl (F n).cap (hpos n) i b) (pt τ 1) := by
        rw [← e3, Homeomorph.symm_apply_apply]
        unfold band
        rw [e2, hi]; rfl
      have h5 := h1 i b _ ((ringFlag_iff (F n).cap (hpos n) (hJ n)).2 ⟨hiD, rfl⟩) (pt τ 1)
        (e4 ▸ side_symm _ (hd n) (sphere_subset_closedBall hu))
      rw [← e4] at h5
      have h6 : dist (y.label (i / (D n).1)) u < ε / 2 := by
        rw [← e1]
        refine hL _ _ ?_
        have h7 := Int.floor_add_fract (θ * ((D n).1 : ℝ))
        rw [hi] at h7
        have h7' : (i : ℝ) + Int.fract (θ * ((D n).1 : ℝ)) = θ * (D n).1 := h7
        have h8 := Int.fract_nonneg (θ * ((D n).1 : ℝ)); have h9 := Int.fract_lt_one (θ * ((D n).1 : ℝ))
        have h10 : (i : ℝ) / (D n).1 - θ = -(Int.fract (θ * ((D n).1 : ℝ)) / (D n).1) := by
          have aux : ∀ w : ℝ, (i : ℝ) + w = θ * (D n).1 → (i : ℝ) / (D n).1 - θ = -(w / (D n).1) := by
            intro w hw
            field_simp; linarith
          exact aux _ h7'
        rw [h10, abs_neg, abs_of_nonneg (div_nonneg h8 hkR.le)]
        refine lt_of_le_of_lt ?_ hN
        have h11 : ((N : ℝ) + 1) ≤ (D n).1 := by exact_mod_cast h2
        exact div_le_div₀ zero_le_one h9.le (by positivity) h11
      exact (dist_triangle _ _ _).trans_lt (by change dist (G n _) _ + _ < ε; linarith)
    · obtain ⟨δ, hδ, h1⟩ := hl.1 ε hε
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [h1] with n hn u hu u' hu' huu
      obtain ⟨p, hp⟩ := hn _ (side_symm _ (hd n) hu) _ (side_symm _ (hd n) hu') huu
      have hc : Continuous fun t => toC ((F n).place (p t)) := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
        have : (OnePoint.some ∘ fun t => toC ((F n).place (p t))) = fun t => (F n).place (p t) :=
          funext fun t => (side_toC (F n) (hd n) (hp t).1).2.symm
        rw [this]; exact (F n).place.continuous.comp p.continuous
      refine ⟨⟨⟨_, hc⟩, ?_, ?_⟩, fun t => ⟨(side_toC (F n) (hd n) (hp t).1).1, ?_⟩⟩
      · change toC ((F n).place (p 0)) = u
        rw [p.source, Homeomorph.apply_symm_apply]; rfl
      · change toC ((F n).place (p 1)) = u'
        rw [p.target, Homeomorph.apply_symm_apply]; rfl
      · change dist (G' n (toC ((F n).place (p t)))) _ < ε
        rw [hG' n _ (hp t).1]; exact (hp t).2
    · filter_upwards [hl.2 ε hε] with n hn z hz
      obtain ⟨x, hx, h1⟩ := hn z hz
      exact ⟨_, (side_toC (F n) (hd n) hx).1, by rw [hG' n x hx]; exact h1⟩
  obtain ⟨W, hW, hWn⟩ := diag (X := ℂ ≃ₜ ℂ) (E := fun n W ε => ∀ z ∈ closedBall (0:ℂ) 1, dist (W z) (G' n z) < ε)
    (fun n W a b hab h1 z hz => (h1 z hz).trans_le hab) ⟨Homeomorph.refl ℂ, by simp, by simp⟩ hkey
  refine ⟨fun n => move (F n) (W n) (hW n).2, fun n => rfl, fun ε hε => ?_⟩
  filter_upwards [hWn (ε / 4) (by linarith)] with n hn x hx
  have hx' : x ∈ capSide (F n).cap := hx
  obtain ⟨h1, h2⟩ := side_toC (F n) (hd n) hx'
  have h3 := move_place (F n) (W n) (hW n).2 h2
  have h4 := hn _ h1
  rw [hG' n x hx'] at h4
  change dist ((move (F n) (W n) (hW n).2).place x) (OnePoint.some (G n x)) < ε
  rw [h3]
  exact (dist_coe_le _ _).trans_lt (by linarith)

#print axioms NearHomeomorphism_of
end CriticalFK.P482
