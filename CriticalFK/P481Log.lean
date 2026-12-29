import MoT.S31TA
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-! P481: continuous logarithms. They are kept under homotopies on a compact set; the main lemma compares an
injective map of the closed disc with the identity along the unit circle, from its behaviour at ONE inner point. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P481

/-- `f` has a continuous logarithm on `S`. -/
def LogOn {X : Type*} [TopologicalSpace X] (f : X → ℂ) (S : Set X) : Prop :=
  ∃ L : X → ℂ, ContinuousOn L S ∧ ∀ x ∈ S, Complex.exp (L x) = f x

theorem LogOn.mul {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {S : Set X} (hf : LogOn f S) (hg : LogOn g S) :
    LogOn (fun x => f x * g x) S := by
  obtain ⟨L, h1, h2⟩ := hf
  obtain ⟨L', h3, h4⟩ := hg
  exact ⟨fun x => L x + L' x, h1.add h3, fun x hx => by rw [Complex.exp_add, h2 x hx, h4 x hx]⟩

theorem LogOn.inv {X : Type*} [TopologicalSpace X] {f : X → ℂ} {S : Set X} (hf : LogOn f S) :
    LogOn (fun x => (f x)⁻¹) S := by
  obtain ⟨L, h1, h2⟩ := hf
  exact ⟨fun x => -L x, h1.neg, fun x hx => by rw [Complex.exp_neg, h2 x hx]⟩

theorem LogOn.congr {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {S : Set X} (hf : LogOn f S)
    (h : ∀ x ∈ S, f x = g x) : LogOn g S := by
  obtain ⟨L, h1, h2⟩ := hf
  exact ⟨L, h1, fun x hx => (h2 x hx).trans (h x hx)⟩

theorem LogOn.near {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {S : Set X} (hf : LogOn f S)
    (hfc : ContinuousOn f S) (hgc : ContinuousOn g S) (h : ∀ x ∈ S, ‖g x - f x‖ < ‖f x‖) : LogOn g S := by
  obtain ⟨L, h1, h2⟩ := hf
  have h0 : ∀ x ∈ S, f x ≠ 0 := fun x hx => by rw [← h2 x hx]; exact Complex.exp_ne_zero _
  have hs : ∀ x ∈ S, g x / f x ∈ Complex.slitPlane := fun x hx => by
    have e : g x / f x = 1 + (g x - f x) / f x := by field_simp [h0 x hx]; ring
    rw [e]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 x hx))]
    exact h x hx
  refine ⟨fun x => L x + Complex.log (g x / f x), h1.add ((hgc.div hfc h0).clog hs), fun x hx => ?_⟩
  rw [Complex.exp_add, h2 x hx, Complex.exp_log (Complex.slitPlane_ne_zero (hs x hx)),
    mul_div_cancel₀ _ (h0 x hx)]

/-- **Homotopy.** -/
theorem LogOn.homotopy {X : Type*} [PseudoMetricSpace X] {S : Set X} (hS : IsCompact S) {h : ℝ × X → ℂ}
    (hc : ContinuousOn h (Icc (0:ℝ) 1 ×ˢ S)) (h0 : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ S, h p ≠ 0)
    (hl : LogOn (fun x => h (0, x)) S) : LogOn (fun x => h (1, x)) S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, continuousOn_empty _, fun x hx => hx.elim⟩
  have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ S) := isCompact_Icc.prod hS
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨((0:ℝ), x₀), ⟨by norm_num, by norm_num⟩, hx₀⟩ hc.norm
  have hm : 0 < ‖h p‖ := norm_pos_iff.2 (h0 p hp)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hc) _ hm
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0:ℝ) < N := (by positivity : (0:ℝ) < 1 / δ).trans hN
  have hslice : ∀ s ∈ Icc (0:ℝ) 1, ContinuousOn (fun x => h (s, x)) S := fun s hs =>
    hc.comp (by fun_prop) fun x hx => ⟨hs, hx⟩
  have key : ∀ m : ℕ, m ≤ N → LogOn (fun x => h ((m:ℝ) / N, x)) S := by
    intro m
    induction m with
    | zero => intro _; simpa using hl
    | succ m ih =>
      intro hm1
      have hr : ∀ j : ℕ, j ≤ N → (j:ℝ) / N ∈ Icc (0:ℝ) 1 := fun j hj =>
        ⟨by positivity, by rw [div_le_one hN0]; exact_mod_cast hj⟩
      have h1 := hr m (by omega)
      have h2 := hr (m+1) hm1
      refine (ih (by omega)).near (hslice _ h1) (hslice _ h2) fun x hx => ?_
      have h3 := hu _ (mk_mem_prod h2 hx) _ (mk_mem_prod h1 hx) (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, ← sub_div]
        push_cast
        rw [add_sub_cancel_left, abs_of_pos (by positivity), div_lt_comm₀ hN0 hδ]
        exact hN)
      rw [dist_eq_norm] at h3
      exact h3.trans_le (hmin (mk_mem_prod h1 hx))
  have := key N le_rfl
  rwa [div_self hN0.ne'] at this

theorem LogOn.halfPlane {X : Type*} [TopologicalSpace X] {f : X → ℂ} {S : Set X} {c : ℂ} (hc : c ≠ 0)
    (hf : ContinuousOn f S) (h : ∀ x ∈ S, 0 < (c * f x).re) : LogOn f S := by
  refine ⟨fun x => Complex.log (c * f x) - Complex.log c,
    ((continuousOn_const.mul hf).clog fun x hx => Or.inl (h x hx)).sub continuousOn_const, fun x hx => ?_⟩
  have : c * f x ≠ 0 := fun h0 => by have := h x hx; rw [h0] at this; simp at this
  rw [Complex.exp_sub, Complex.exp_log this, Complex.exp_log hc, mul_div_cancel_left₀ _ hc]

/-- **Main lemma.** `F` on the closed disc with `F 0 = 0`, injective as far as the points `τ z₀` are concerned, and
near `z₀` in a half-plane against the identity: along the unit circle `F z / z` has a logarithm. -/
theorem logOn_disc {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 1)) (h0 : F 0 = 0) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1)
    (h1 : ∀ z, ‖z‖ = 1 → ∀ τ ∈ Icc (0:ℝ) 1, F z ≠ F (τ * z₀)) (h2 : ∀ z ∈ closedBall (0:ℂ) 1, z ≠ z₀ → F z ≠ F z₀)
    {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    (h3 : ∀ z, 0 < ‖z - z₀‖ → ‖z - z₀‖ < r → 0 < (c * ((F z - F z₀) / (z - z₀))).re) :
    LogOn (fun z => F z / z) (sphere (0:ℂ) 1) := by
  let S := sphere (0:ℂ) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hz₀' : z₀ ∈ closedBall (0:ℂ) 1 := by rw [mem_closedBall_zero_iff]; exact hz₀.le
  have hzn : ∀ z ∈ S, z ≠ z₀ := fun z hz h => by
    have : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    rw [h] at this; linarith
  let ε := min (r / 4) 1
  have hε : 0 < ε := lt_min (by linarith) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  let σ : ℝ → ℝ := fun s => ε + s * (1 - ε)
  have hσ : ∀ s ∈ Icc (0:ℝ) 1, σ s ∈ Ioc (0:ℝ) 1 := fun s hs => by
    have := mul_nonneg hs.1 (sub_nonneg.2 hε1)
    have := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 hε1)
    constructor <;> simp only [σ] <;> linarith
  let q : ℝ × ℂ → ℂ := fun p => z₀ + (σ p.1 : ℂ) * (p.2 - z₀)
  have hqc : Continuous q := by simp only [q, σ]; fun_prop
  have hqm : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ S, q p ∈ closedBall (0:ℂ) 1 := fun p hp => by
    have h4 := hσ p.1 hp.1
    have := (convex_closedBall (0:ℂ) 1) hz₀' (sphere_subset_closedBall hp.2) (sub_nonneg.2 h4.2) h4.1.le
      (by ring)
    convert! this using 1
    simp only [q, Complex.real_smul]; push_cast; ring
  have hqs : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ S, q p - z₀ ≠ 0 := fun p hp => by
    have h4 : (σ p.1 : ℂ) ≠ 0 := by exact_mod_cast (hσ p.1 hp.1).1.ne'
    simp only [q, add_sub_cancel_left]
    exact mul_ne_zero h4 (sub_ne_zero.2 (hzn _ hp.2))
  have step1 : LogOn (fun z => (F z - F z₀) / (z - z₀)) S := by
    have h5 := LogOn.homotopy hS (h := fun p => (F (q p) - F z₀) / (q p - z₀))
      (((hF.comp hqc.continuousOn hqm).sub continuousOn_const).div (by fun_prop) hqs)
      (fun p hp => div_ne_zero (sub_ne_zero.2 (h2 _ (hqm p hp) (sub_ne_zero.1 (hqs p hp)))) (hqs p hp)) ?_
    · refine h5.congr fun z _ => ?_
      have : q (1, z) = z := by simp only [q, σ]; push_cast; ring
      simp only [this]
    · have h6 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
      refine LogOn.halfPlane hc ?_ fun z hz => h3 _ (norm_pos_iff.2 (hqs (0, z) ⟨h6, hz⟩)) ?_
      · exact ((hF.comp (f := fun z => q (0, z)) (by fun_prop) fun z hz => hqm (0, z) ⟨h6, hz⟩).sub
          continuousOn_const).div (by fun_prop) fun z hz => hqs (0, z) ⟨h6, hz⟩
      · have h7 : ‖z - z₀‖ ≤ 2 := (norm_sub_le _ _).trans (by
          rw [mem_sphere_zero_iff_norm.1 hz]; linarith)
        have h8 : q (0, z) - z₀ = (ε : ℂ) * (z - z₀) := by simp only [q, σ]; push_cast; ring
        rw [h8, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        have : ε ≤ r / 4 := min_le_left _ _
        nlinarith [norm_nonneg (z - z₀)]
  let a : ℝ × ℂ → ℂ := fun p => ((1 - p.1 : ℝ) : ℂ) * z₀
  have ham : ∀ s ∈ Icc (0:ℝ) 1, ‖((1 - s : ℝ) : ℂ) * z₀‖ < 1 := fun s hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
    nlinarith [norm_nonneg z₀, hs.1, hs.2]
  have has : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ S, p.2 - a p ≠ 0 := fun p hp h => by
    have h4 := ham p.1 hp.1
    rw [show ((1 - p.1 : ℝ) : ℂ) * z₀ = p.2 from (sub_eq_zero.1 h).symm, mem_sphere_zero_iff_norm.1 hp.2] at h4
    exact lt_irrefl _ h4
  have h5 := LogOn.homotopy hS (h := fun p => (F p.2 - F (a p)) / (p.2 - a p))
    (((hF.comp continuousOn_snd fun p hp => sphere_subset_closedBall hp.2).sub
      (hF.comp (by simp only [a]; fun_prop) fun p hp => by
        rw [mem_closedBall_zero_iff]; exact (ham p.1 hp.1).le)).div (by simp only [a]; fun_prop) has)
    (fun p hp => div_ne_zero (sub_ne_zero.2 (h1 _ (mem_sphere_zero_iff_norm.1 hp.2) (1 - p.1)
      ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩)) (has p hp)) (by simpa [a] using step1)
  simpa [a, h0] using h5

/-- A continuous map descends along a map from a compact space onto its range. -/
theorem descend {K Y Z : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [Nonempty Z] {m : K → Y} (hm : Continuous m) {u : K → Z} (hu : Continuous u)
    (h : ∀ x y, m x = m y → u x = u y) : ∃ L : Y → Z, ContinuousOn L (range m) ∧ ∀ x, L (m x) = u x := by
  classical
  let L : Y → Z := fun y => if hy : ∃ x, m x = y then u hy.choose else Classical.arbitrary Z
  have hL : ∀ x, L (m x) = u x := fun x => by
    have hy : ∃ x', m x' = m x := ⟨x, rfl⟩
    simp only [L, dite_eq_left hy]
    exact h _ _ hy.choose_spec
  refine ⟨L, ?_, hL⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hq : IsQuotientMap (rangeFactorization m) :=
    (hm.subtype_mk _).isClosedMap.isQuotientMap (hm.subtype_mk _) rangeFactorization_surjective
  rw [hq.continuous_iff]
  exact hu.congr fun x => (hL x).symm

/-- A function on the unit circle with a periodic logarithm in the angle. -/
theorem logOn_circle {q : ℂ → ℂ} {c : ℂ} (hc : ‖c‖ = 1) {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (h01 : u 0 = u 1)
    (h : ∀ τ ∈ Icc (0:ℝ) 1, Complex.exp (u τ) = q (c * Complex.exp (-(2 * Real.pi * τ : ℝ) * Complex.I))) :
    LogOn q (sphere (0:ℂ) 1) := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  let m : Icc (0:ℝ) 1 → ℂ := fun τ => c * Complex.exp (-(2 * Real.pi * (τ:ℝ) : ℝ) * Complex.I)
  obtain ⟨L, h1, h2⟩ := descend (m := m) (by simp only [m]; fun_prop)
    (continuousOn_iff_continuous_domRestrict.1 hu) (fun x y hxy => by
      have h3 := mul_left_cancel₀ hc0 hxy
      rw [Complex.exp_eq_exp_iff_exists_int] at h3
      obtain ⟨n, hn⟩ := h3
      have h4 : (x : ℝ) = y - n := by
        have h5 := congrArg Complex.im hn
        simp at h5
        have h6 : (2 * Real.pi) * ((x:ℝ) - (y - n)) = 0 := by linarith
        have := (mul_eq_zero.1 h6).resolve_left (by positivity)
        linarith
      have hx := x.2; have hy := y.2
      have h5 : (n:ℝ) < 2 := by linarith [hx.1, hy.2]
      have h6 : (-2:ℝ) < n := by linarith [hx.2, hy.1]
      have h7 : n < 2 := by exact_mod_cast h5
      have h8 : -2 < n := by exact_mod_cast h6
      change u x = u y
      have : n = -1 ∨ n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl | rfl
      · push_cast at h4
        have a1 : (x:ℝ) = 1 := by linarith [hx.2, hy.1]
        have a2 : (y:ℝ) = 0 := by linarith [hx.2, hy.1]
        rw [a1, a2, h01]
      · push_cast at h4; rw [h4, sub_zero]
      · push_cast at h4
        have a1 : (x:ℝ) = 0 := by linarith [hx.1, hy.2]
        have a2 : (y:ℝ) = 1 := by linarith [hx.1, hy.2]
        rw [a1, a2, h01])
  have hr : ∀ z ∈ sphere (0:ℂ) 1, ∃ τ, m τ = z := fun z hz => by
    have hz1 : ‖z / c‖ = 1 := by rw [norm_div, hc, mem_sphere_zero_iff_norm.1 hz, div_one]
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 hz1
    refine ⟨⟨Int.fract (-θ / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have h3 : Complex.exp (-(2 * Real.pi * Int.fract (-θ / (2 * Real.pi)) : ℝ) * Complex.I) =
        Complex.exp (θ * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨⌊-θ / (2 * Real.pi)⌋, ?_⟩
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      rw [Int.fract]
      push_cast
      field_simp
      ring
    simp only [m]
    rw [h3, hθ, mul_div_cancel₀ _ hc0]
  refine ⟨L, h1.mono fun z hz => hr z hz, fun z hz => ?_⟩
  obtain ⟨τ, rfl⟩ := hr z hz
  rw [h2]
  exact h τ τ.2

theorem ball_component : connectedComponentIn (sphere (0:ℂ) 1)ᶜ 0 ⊆ ball 0 1 := by
  intro z hz
  have h0 : (0:ℂ) ∈ (sphere (0:ℂ) 1)ᶜ := by simp
  have h1 := (isPreconnected_connectedComponentIn (F := (sphere (0:ℂ) 1)ᶜ) (x := 0)).image norm
    continuous_norm.continuousOn
  by_contra h
  rw [mem_ball_zero_iff, not_lt] at h
  obtain ⟨w, hw, hw1⟩ := h1.Icc_subset ⟨0, mem_connectedComponentIn h0, norm_zero⟩ ⟨z, hz, rfl⟩
    (⟨zero_le_one, h⟩ : (1:ℝ) ∈ Icc 0 ‖z‖)
  exact connectedComponentIn_subset _ _ hw (mem_sphere_zero_iff_norm.2 hw1)

theorem exponent_zero {m : ℤ} (h : LogOn (fun z : ℂ => z ^ m) (sphere (0:ℂ) 1)) : m = 0 := by
  by_contra hm
  refine MoT.S31T.no_log (K := sphere (0:ℂ) 1) (a := 0) isClosed_sphere (by simp)
    (isBounded_ball.subset ball_component) hm (q := fun _ => 1) continuousOn_const (fun _ _ => one_ne_zero) ?_
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1, fun z hz => by rw [h2 z hz]; simp⟩

/-- A zero-free continuous function on the punctured plane is a power times an exponential. -/
theorem punctured {q : ℂ → ℂ} (hq : ContinuousOn q {0}ᶜ) (h0 : ∀ z ≠ 0, q z ≠ 0) :
    ∃ m : ℤ, LogOn (fun z => q z * z ^ m) {0}ᶜ := by
  obtain ⟨U, hU, hUq⟩ := Complex.exists_continuousOn_eqOn_exp_comp (X := ℂ) (U := univ)
    (g := fun w => q (Complex.exp w))
    (by
      have : ContractibleSpace (univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
      exact (inferInstance : SimplyConnectedSpace (univ : Set ℂ))) isOpen_univ
    (hq.comp Complex.continuous_exp.continuousOn fun w _ => Complex.exp_ne_zero w)
    (by rintro ⟨w, -, hw⟩; exact h0 _ (Complex.exp_ne_zero w) hw)
  rw [continuousOn_univ] at hU
  have hUq' : ∀ w, Complex.exp (U w) = q (Complex.exp w) := fun w => hUq (mem_univ w)
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hper : ∀ w, ∃ n : ℤ, U (w + 2 * Real.pi * Complex.I) = U w + n * (2 * Real.pi * Complex.I) := fun w => by
    rw [← Complex.exp_eq_exp_iff_exists_int, hUq', hUq', Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  choose n hn using hper
  have hnc : ∀ w, n w = n 0 := by
    have h1 : Continuous fun w => ((n w : ℝ)) := by
      have : (fun w => ((n w : ℝ))) = fun w =>
          ((U (w + 2 * Real.pi * Complex.I) - U w) / (2 * Real.pi * Complex.I)).re := by
        funext w
        rw [hn w, add_sub_cancel_left, mul_div_assoc, div_self h2pi, mul_one]
        simp
      rw [this]
      fun_prop
    have h2 : Continuous n := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 h1
    exact fun w => PreconnectedSpace.constant inferInstance h2
  have hstep : ∀ w, U (w + 2 * Real.pi * Complex.I) - n 0 * (w + 2 * Real.pi * Complex.I) = U w - n 0 * w := by
    intro w; rw [hn w, hnc w]; ring
  let V : ℂ → ℂ := fun w => U w - n 0 * w
  have hVc : Continuous V := by simp only [V]; fun_prop
  have hVp : Function.Periodic V (2 * Real.pi * Complex.I) := hstep
  have hV : ∀ w w', Complex.exp w = Complex.exp w' → V w = V w' := fun w w' h => by
    obtain ⟨j, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    exact hVp.int_mul j w'
  refine ⟨-n 0, fun z => V (Complex.log z), fun z hz => ContinuousAt.continuousWithinAt ?_, fun z hz => ?_⟩
  · have hz0 : z ≠ 0 := hz
    by_cases hs : z ∈ Complex.slitPlane
    · exact hVc.continuousAt.comp (continuousAt_clog hs)
    · have hs' : -z ∈ Complex.slitPlane := by
        rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz0 with h | h
        · exact (hs h).elim
        · exact h
      have h1 : ContinuousAt (fun z => V (Complex.log (-z) + Real.pi * Complex.I)) z :=
        hVc.continuousAt.comp ((ContinuousAt.comp (f := fun z : ℂ => -z) (continuousAt_clog hs')
          continuousAt_neg).add continuousAt_const)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
      apply hV
      rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hy), Complex.exp_pi_mul_I, Complex.exp_log hy]
      ring
  · have hz0 : z ≠ 0 := hz
    simp only [V]
    rw [Complex.exp_sub, hUq', Complex.exp_log hz0, Complex.exp_int_mul, Complex.exp_log hz0, zpow_neg]
    rfl

#print axioms logOn_disc
#print axioms punctured
end CriticalFK.P481
