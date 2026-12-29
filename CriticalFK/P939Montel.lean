import CriticalFK.F01NormalFamily

/-! P939, 1: normal families on growing domains (Montel with a diagonal sequence), and Hurwitz for maps which are holomorphic eventually. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology

namespace CriticalFK.P939

theorem sub_lim {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {D : Set ℂ} (h : TendstoLocallyUniformlyOn F f atTop D) {v : ℕ → ℕ}
    (hv : Tendsto v atTop atTop) : TendstoLocallyUniformlyOn (fun k => F (v k)) f atTop D := by
  intro w hw x hx
  obtain ⟨t, ht, H⟩ := h w hw x hx
  exact ⟨t, ht, hv.eventually H⟩

/-- One step: along a subsequence of `φ` the maps converge on `V`. -/
theorem montel_step {V : Set ℂ} (hV : IsOpen V) {F : ℕ → ℂ → ℂ} (hF : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) V)
    (hb : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ z ∈ V, ‖F n z‖ ≤ M) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ψ ∧ TendstoLocallyUniformlyOn (fun k => F (φ (ψ k))) f atTop V := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hF.and hM)
  have hle : ∀ n, N ≤ φ (n + N) := fun n => (Nat.le_add_left N n).trans (hφ.id_le _)
  obtain ⟨ψ, f, hψ, -, hf⟩ := QuantumZipper.CA.montel hV (F := fun n => F (φ (n + N))) (fun n => (hN _ (hle n)).1)
    fun K hK _ => ⟨M, fun n z hz => (hN _ (hle n)).2 z (hK hz)⟩
  exact ⟨fun k => ψ k + N, f, fun a b h => Nat.add_lt_add_right (hψ h) N, hf⟩

theorem montel_exhaust {V : ℕ → Set ℂ} (hV : ∀ m, IsOpen (V m)) {F : ℕ → ℂ → ℂ}
    (hF : ∀ m, ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (V m))
    (hb : ∀ m, ∃ M : ℝ, ∀ᶠ n in atTop, ∀ z ∈ V m, ‖F n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ ∀ m, TendstoLocallyUniformlyOn (fun k => F (φ k)) f atTop (V m) := by
  have step : ∀ (m : ℕ) (φ : {φ : ℕ → ℕ // StrictMono φ}), ∃ ψ : {φ : ℕ → ℕ // StrictMono φ}, ∃ f : ℂ → ℂ,
      TendstoLocallyUniformlyOn (fun k => F (φ.1 (ψ.1 k))) f atTop (V m) := fun m φ => by
    obtain ⟨ψ, f, h1, h2⟩ := montel_step (hV m) (hF m) (hb m) φ.2
    exact ⟨⟨ψ, h1⟩, f, h2⟩
  choose ψ g hg using step
  let Φ : ℕ → {φ : ℕ → ℕ // StrictMono φ} := fun n => Nat.rec ⟨id, strictMono_id⟩
    (fun m φ => ⟨φ.1 ∘ (ψ m φ).1, φ.2.comp (ψ m φ).2⟩) n
  have hS : ∀ n, (Φ (n + 1)).1 = (Φ n).1 ∘ (ψ n (Φ n)).1 := fun n => rfl
  have hfac : ∀ m n, ∃ θ : ℕ → ℕ, StrictMono θ ∧ (Φ (m + n)).1 = (Φ m).1 ∘ θ := by
    intro m n
    induction n with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ n ih =>
      obtain ⟨θ, h1, h2⟩ := ih
      exact ⟨θ ∘ (ψ (m + n) (Φ (m + n))).1, h1.comp (ψ _ _).2, by rw [← add_assoc, hS, h2]; rfl⟩
  let D : ℕ → ℕ := fun n => (Φ n).1 n
  have hD : StrictMono D := strictMono_nat_of_lt_succ fun n => by
    show (Φ n).1 n < (Φ (n + 1)).1 (n + 1)
    rw [hS]
    exact (Φ n).2 ((Nat.lt_succ_self n).trans_le ((ψ n (Φ n)).2.id_le _))
  have hsub : ∀ m, ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧ ∀ n, m ≤ n → D n = (Φ m).1 (v n) := by
    intro m
    choose θ h1 h2 using hfac m
    refine ⟨fun n => θ (n - m) n, tendsto_atTop_mono (fun n => (h1 (n - m)).id_le n) tendsto_id, fun n hn => ?_⟩
    have := congrFun (h2 (n - m)) n
    rw [Nat.add_sub_cancel' hn] at this
    exact this
  have key : ∀ m, TendstoLocallyUniformlyOn (fun k => F (D k)) (g m (Φ m)) atTop (V m) := by
    intro m
    obtain ⟨v, hv, he⟩ := hsub (m + 1)
    have h1 := sub_lim (hg m (Φ m)) hv
    intro w hw x hx
    obtain ⟨t, ht, H⟩ := h1 w hw x hx
    refine ⟨t, ht, ?_⟩
    filter_upwards [H, eventually_ge_atTop (m + 1)] with n hn hm y hy
    rw [he n hm]
    exact hn y hy
  refine ⟨D, fun z => limUnder atTop fun k => F (D k) z, hD, fun m => (key m).congr_right fun z hz => ?_⟩
  exact ((key m).tendsto_at hz).limUnder_eq.symm

theorem shift_lim {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} {p : (ℂ → ℂ) → Prop} (hF : ∀ᶠ n in atTop, p (F n))
    (hlim : TendstoLocallyUniformlyOn F f atTop U) :
    ∃ N, (∀ n, p (F (n + N))) ∧ TendstoLocallyUniformlyOn (fun n => F (n + N)) f atTop U := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hF
  exact ⟨N, fun n => hN _ (Nat.le_add_left _ _), sub_lim hlim (tendsto_add_atTop_nat N)⟩

/-- A limit of maps without zeros has no zeros or is constant. -/
theorem no_zero {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U ∧ ∀ z ∈ U, F n z ≠ 0) (hlim : TendstoLocallyUniformlyOn F f atTop U)
    (hnc : ¬ ∃ c, EqOn f (fun _ => c) U) {z : ℂ} (hz : z ∈ U) : f z ≠ 0 := by
  intro h0
  obtain ⟨N, hN, hl⟩ := shift_lim (p := fun F => DifferentiableOn ℂ F U ∧ ∀ z ∈ U, F z ≠ 0) hF hlim
  obtain ⟨n, w, hw, -, h⟩ := (QuantumZipper.CA.hurwitz_eventually_exists_zero hU hc (fun n => (hN n).1) hl hnc hz h0 one_pos).exists
  exact (hN n).2 w hw h

theorem inj_lim {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U ∧ InjOn (F n) U) (hlim : TendstoLocallyUniformlyOn F f atTop U)
    (hnc : ¬ ∃ c, EqOn f (fun _ => c) U) : InjOn f U := by
  obtain ⟨N, hN, hl⟩ := shift_lim (p := fun F => DifferentiableOn ℂ F U ∧ InjOn F U) hF hlim
  exact QuantumZipper.CA.hurwitz_injOn hU hc (fun n => (hN n).1) (fun n => (hN n).2) hl hnc

end CriticalFK.P939
