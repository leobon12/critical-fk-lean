import CriticalFK.P1291Firm
import CriticalFK.P1311Coords
import CriticalFK.P1376Node

/-! P1291: a sweep between two times of a mosaic either has many macroscopic steps, or all its
steps are macroscopic. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1291
open S08 I01 P1153 P1311

section one
variable {x : PalmSample} {a : S12.Address} {P : ℝ} {g : ℝ≥0 → ℝ} {K : ℝ≥0} {ε : ℝ}
  {R : ℕ → ℝ≥0 → Prop}

/-- The step matched with a large jump cuts off a disk of macroscopic perimeter. -/
theorem big_event (M : Matched x a P g K ε R) (hP : 0 < P) {η : ℝ} (hη : 0 ≤ η)
    (hr : ∀ e ∈ requestTrace x a, ∀ side runs, e.step = .face side runs →
      |(runs.length : ℝ) - runs.sum| < η * P) {i : ℕ} {σ : ℝ≥0} {e} (hR : R i σ)
    (he : (requestTrace x a)[i]? = some e) (h : 2 * η + ε ≤ |g σ|) :
    η * P ≤ e.child.filling.1 := by
  have hm := List.mem_of_getElem? he
  obtain ⟨c, hc⟩ : ∃ c, finiteCaller x a = some c := by
    cases hc : finiteCaller x a with
    | none => simp [requestTrace, hc] at hm
    | some c => exact ⟨c, rfl⟩
  have ht : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
  have h1 := (child_size (ht ▸ hm) (by positivity) (hr e hm)).2
  have h2 := (abs_le.1 (M.size hR he)).1
  have h3 : 2 * η * P ≤ stepSize e.step := (le_div_iff₀ hP).1 (by linarith)
  linarith
end one

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- Every fine matching puts the step `I j` at the time `σ`. -/
def Pinned (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (σ : ℝ≥0)
    (I : ℕ → ℕ) : Prop :=
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ᶠ j in atTop, ∀ ε ≤ ε₁, ∀ R,
    Matched (p.finite j ω) a (p.scale j) (G (path v)) ((life v).toReal + 2).toNNReal ε R → R (I j) σ

theorem good_matched (g : P1311.Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) (G (path v))
      ((life v).toReal + 2).toNNReal ε R :=
  matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring hε

theorem designated_pinned (g : P1311.Good p ω) {n a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {q : MosaicRequests}
    (hq : Positive q) {i : ℕ}
    (h : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome) :
    ∃ σ, G (path v) σ ≠ 0 ∧ Pinned p ω a v σ fun j =>
      (designatedStep (p.finite j ω) (p.scale j) q m n i).getD 0 := by
  obtain ⟨j₀, h0⟩ := h.exists
  obtain ⟨r, hr, κ, f, ha, hD⟩ := designated_asks h0
  have hκ := hq.asks hr ha
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (g := G (path v)) (K := ((life v).toReal + 2).toNNReal)
    (fun η hη => finite_big _ _ hη) hκ' fun τ _ => (g.free a v hv κ hκ τ).1
  have C : Ctx p ω a (G (path v)) ((life v).toReal + 2).toNNReal κ J ε₀ :=
    ⟨g.scale, fun ε hε => good_matched g hv hε, hε₀, hS⟩
  have hev : ∀ᶠ j in atTop, ((jumpIndices (p.finite j ω) a (p.scale j) κ f)[m.2[i]?.getD 0]?).isSome := by
    filter_upwards [h, hf] with j h1 h2
    rw [hD, jumps_same h2] at h1; exact h1
  obtain ⟨σ, hσ, hs, hrk⟩ := P1376.jump_time C hev.frequently
  refine ⟨σ, ?_, ε₀, hε₀, ?_⟩
  · intro h0
    have := (((hS ε₀ le_rfl).mem σ).1 hσ).2
    rw [h0, abs_zero] at this
    linarith
  · filter_upwards [hev, hf, g.scale.eventually_gt_atTop 0] with j h1 h2 hP ε hε R M
    obtain ⟨i₀, hi⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨σ', k1, k2, k3, k4⟩ := of_rank M (hS ε hε) hP hi
    obtain rfl := rk_inj k1 hσ (k3.trans hs.symm) (k4.trans hrk.symm)
    rw [hD, jumps_same h2, hi]
    exact k2

/-- Where a time of a mosaic lies in the limit, and of which kind it is. -/
def Placed (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (q : MosaicRequests) (n a : S12.Address)
    (v : S12.PrimaryNode) (t : MosaicTime) (σ : ℝ≥0) : Prop :=
  Tendsto (fun j => (requestStep (p.finite j ω) (p.scale j) q m n t : ℝ) / T p j) atTop (𝓝 σ) ∧
  ((t = .start ∧ σ = 0) ∨
    (∃ lo hi k, t = .mark lo hi k ∧ lo < hi ∧ (σ : ℝ) = mosaicTime m t ∧ 0 < σ) ∨
    (G (path v) σ ≠ 0 ∧ ∃ I, Pinned p ω a v σ I ∧ ∀ᶠ j in atTop,
      requestStep (p.finite j ω) (p.scale j) q m n t = I j ∨
      requestStep (p.finite j ω) (p.scale j) q m n t = I j + 1))

theorem pinned_limit (g : P1311.Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    {σ : ℝ≥0} {I S : ℕ → ℕ} (hI : Pinned p ω a v σ I) (hS : ∀ᶠ j in atTop, S j = I j ∨ S j = I j + 1) :
    Tendsto (fun j => (S j : ℝ) / T p j) atTop (𝓝 σ) := by
  obtain ⟨ε₁, hε₁, hI⟩ := hI
  refine tendsto_of_close fun ε hε => ?_
  have hT := T_atTop g.scale
  filter_upwards [hI, hS, good_matched g hv (lt_min hε₁ (half_pos hε)), hT.eventually_gt_atTop 0,
    (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hT).eventually_lt_const (half_pos hε))]
    with j h1 h2 ⟨R, M⟩ h3 h4
  have h5 := abs_le.1 ((M.near (h1 _ (min_le_left _ _) R M)).trans (min_le_right _ _))
  rcases h2 with h2 | h2 <;> rw [h2]
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · push_cast
    rw [add_div]
    have : 0 ≤ 1 / T p j := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem placed_of (g : P1311.Good p ω) {n a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {q : MosaicRequests}
    (hq : Positive q) {t : MosaicTime}
    (ht : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) :
    ∃ σ, Placed p ω m q n a v t σ := by
  have jump : ∀ i (S : ℕ → ℕ),
      (∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome) →
      (∀ᶠ j in atTop, S j = (designatedStep (p.finite j ω) (p.scale j) q m n i).getD 0 ∨
        S j = (designatedStep (p.finite j ω) (p.scale j) q m n i).getD 0 + 1) →
      ∃ σ : ℝ≥0, Tendsto (fun j => (S j : ℝ) / T p j) atTop (𝓝 (σ : ℝ)) ∧ G (path v) σ ≠ 0 ∧
        ∃ I, Pinned p ω a v σ I ∧ ∀ᶠ j in atTop, S j = I j ∨ S j = I j + 1 := by
    intro i S h1 h2
    obtain ⟨σ, h3, h4⟩ := designated_pinned g hv hf hq h1
    exact ⟨σ, pinned_limit g hv h4 h2, h3, _, h4, h2⟩
  cases t with
  | start => exact ⟨0, by simp [requestStep], .inl ⟨rfl, rfl⟩⟩
  | stop => exact absurd rfl ht.exists.choose_spec.2.1
  | mark lo hi k =>
    obtain ⟨j, h1, -⟩ := ht.exists
    have hθ : (0 : ℝ) < mosaicTime m (.mark lo hi k) := h1.1.trans_lt h1.2.2.1
    refine ⟨⟨_, hθ.le⟩, ?_, .inr (.inl ⟨lo, hi, k, rfl, h1.2.1, rfl, hθ⟩)⟩
    have h2 := (tendsto_nat_floor_mul_div_atTop hθ.le).comp (T_atTop g.scale)
    refine h2.congr fun j => ?_
    simp only [Function.comp, requestStep]
    rw [mul_comm]
  | beforeJump i =>
    obtain ⟨σ, h1, h2⟩ := jump i _ (ht.mono fun j h => h.2.2 i (.inl rfl))
      (Eventually.of_forall fun j => .inl rfl)
    exact ⟨σ, h1, .inr (.inr h2)⟩
  | afterJump i =>
    have h0 := ht.mono fun j h => h.2.2 i (.inr rfl)
    obtain ⟨σ, h1, h2⟩ := jump i (fun j => requestStep (p.finite j ω) (p.scale j) q m n (.afterJump i))
      h0 (h0.mono fun j h => .inr (by
        obtain ⟨i₀, hi⟩ := Option.isSome_iff_exists.1 h
        simp [requestStep, hi]))
    exact ⟨σ, h1, .inr (.inr h2)⟩

/-- Neutral times are no jump times, and different neutral times are different. -/
structure Neutral (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop where
  quiet : ∀ a v, (p.limit ω).tree a = .inr v → ∀ (lo hi : ℚ) k (σ : ℝ≥0), lo < hi →
    (σ : ℝ) = mosaicTime m (.mark lo hi k) → G (path v) σ = 0
  apart : ∀ (lo hi : ℚ) k (lo' hi' : ℚ) k', lo < hi → lo' < hi' →
    mosaicTime m (.mark lo hi k) = mosaicTime m (.mark lo' hi' k') →
    MosaicTime.mark lo hi k = .mark lo' hi' k'

/-- The jump times are dense in the life of every node. -/
def Dense (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ a v, (p.limit ω).tree a = .inr v → ∀ u w : ℝ≥0, u < w → (w : ℝ) ≤ (life v).toReal →
    ∃ σ ∈ Ioo u w, G (path v) σ ≠ 0

/-- Many steps between `l` and `r` cut off perimeter at least `η P`. -/
def Many (x : PalmSample) (a : S12.Address) (l r N : ℕ) (δ : ℝ) : Prop :=
  ∃ s : Finset ℕ, N ≤ s.card ∧ ∀ i ∈ s, l ≤ i ∧ i < r ∧ ∃ e, (requestTrace x a)[i]? = some e ∧
    δ ≤ e.child.filling.1

theorem many_of (g : P1311.Good p ω) (hd : Dense p ω) {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) {A B : ℕ → ℕ} {σ τ : ℝ≥0} (hστ : σ < τ)
    (hτ : (τ : ℝ) ≤ (life v).toReal) (hA : Tendsto (fun j => (A j : ℝ) / T p j) atTop (𝓝 σ))
    (hB : Tendsto (fun j => (B j : ℝ) / T p j) atTop (𝓝 τ)) (N : ℕ) :
    ∃ η > 0, ∀ᶠ j in atTop, Many (p.finite j ω) a (A j) (B j) N (η * p.scale j) := by
  have hinf : {s | s ∈ Ioo σ τ ∧ G (path v) s ≠ 0}.Infinite := by
    intro hfin
    obtain ⟨s, h1, h2⟩ := hd a v hv σ τ hστ hτ
    obtain ⟨s, hs, hmin⟩ := hfin.exists_minimalFor id _ ⟨s, h1, h2⟩
    obtain ⟨w, hw, h3⟩ := hd a v hv σ s hs.1.1
      ((NNReal.coe_le_coe.2 hs.1.2.le).trans hτ)
    exact (not_le_of_gt hw.2) (hmin ⟨⟨hw.1, hw.2.trans hs.1.2⟩, h3⟩ hw.2.le)
  obtain ⟨J, hJ, hcard⟩ := hinf.exists_subset_card_eq N
  obtain ⟨η, hη, h1⟩ := margin J fun s => |G (path v) s| / 4
  obtain ⟨ρ, hρ, h2⟩ := margin J fun s => min ((s : ℝ) - σ) (τ - s) / 2
  refine ⟨η, hη, ?_⟩
  have hT := T_atTop g.scale
  filter_upwards [good_matched g hv (lt_min hη hρ), hA.eventually_lt_const (show (σ : ℝ) < σ + ρ by linarith),
    hB.eventually_const_lt (show (τ : ℝ) - ρ < τ by linarith), g.scale.eventually_gt_atTop 0,
    hT.eventually_gt_atTop 0, g.ring a η hη] with j ⟨R, M⟩ h3 h4 hP hTj hr
  have big : ∀ s ∈ J, 4 * η < |G (path v) s| := fun s hs => by
    have := h1 s hs (by have := abs_pos.2 (hJ hs).2; positivity)
    linarith
  have hex : ∀ s ∈ J, ∃ i, R i s := fun s hs => M.find s (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      have := NNReal.coe_lt_coe.2 (hJ hs).1.2
      linarith) (by have := big s hs; have := min_le_left η ρ; linarith)
  choose! I hI using hex
  refine ⟨J.image I, ?_, fun i hi => ?_⟩
  · rw [Finset.card_image_of_injOn, hcard]
    intro s hs s' hs' he
    have := hI s' hs'
    rw [← he] at this
    exact M.left (hI s hs) this
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
    have hR := hI s hs
    have h5 := abs_le.1 ((M.near hR).trans (min_le_right _ _))
    have e1 := NNReal.coe_lt_coe.2 (hJ hs).1.1
    have e2 := NNReal.coe_lt_coe.2 (hJ hs).1.2
    have h6 := h2 s hs (by have := lt_min (sub_pos.2 e1) (sub_pos.2 e2); positivity)
    have h7 := min_le_left ((s : ℝ) - σ) (τ - s)
    have h8 := min_le_right ((s : ℝ) - σ) (τ - s)
    have h9 : (A j : ℝ) / T p j < (I s : ℝ) / T p j := by linarith
    have h10 : (I s : ℝ) / T p j < (B j : ℝ) / T p j := by linarith
    refine ⟨?_, ?_, _, List.getElem?_eq_getElem (M.dom hR).1, ?_⟩
    · exact_mod_cast ((div_lt_div_iff_of_pos_right hTj).1 h9).le
    · exact_mod_cast (div_lt_div_iff_of_pos_right hTj).1 h10
    · refine big_event M hP hη.le hr hR (List.getElem?_eq_getElem (M.dom hR).1) ?_
      have := big s hs; have := min_le_left η ρ; linarith

/-- **Two kinds of sweeps.** -/
theorem sweep_steps (g : P1311.Good p ω) (hd : Dense p ω) (hN : Neutral p ω m)
    {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    {q : MosaicRequests} (hq : Positive q) {t u : MosaicTime}
    (ht : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t)
    (hu : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n u)
    (hlt : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n t <
      requestStep (p.finite j ω) (p.scale j) q m n u)
    (hle : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n u ≤
      (requestTrace (p.finite j ω) a).length) :
    (∀ N, ∃ η > 0, ∀ᶠ j in atTop, Many (p.finite j ω) a
      (requestStep (p.finite j ω) (p.scale j) q m n t)
      (requestStep (p.finite j ω) (p.scale j) q m n u) N (η * p.scale j)) ∨
    ∃ η > 0, ∀ᶠ j in atTop, ∀ i e, requestStep (p.finite j ω) (p.scale j) q m n t ≤ i →
      i < requestStep (p.finite j ω) (p.scale j) q m n u →
      (requestTrace (p.finite j ω) a)[i]? = some e → η * p.scale j ≤ e.child.filling.1 := by
  obtain ⟨σ, hσ, kσ⟩ := placed_of g hv hf hq ht
  obtain ⟨τ, hτ, kτ⟩ := placed_of g hv hf hq hu
  have hT := T_atTop g.scale
  have h1 : (σ : ℝ) ≤ τ := le_of_tendsto_of_tendsto hσ hτ (by
    filter_upwards [hlt, hT.eventually_gt_atTop 0] with j h1 h2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1.le) h2.le)
  obtain ⟨-, hlen, -⟩ := node_parts g.scale hv (g.node a) (g.life a v hv)
  have h2 : (τ : ℝ) ≤ (life v).toReal := le_of_tendsto_of_tendsto hτ hlen (by
    filter_upwards [hle, hT.eventually_gt_atTop 0] with j h1 h2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le)
  rcases (NNReal.coe_le_coe.1 h1).lt_or_eq with h3 | rfl
  · exact .inl fun N => many_of g hd hv h3 h2 hσ hτ N
  right
  rcases kσ with ⟨rfl, h0⟩ | ⟨lo, hi, k, rfl, hk, hθ, h0⟩ | ⟨hG, I, hI, hS⟩ <;>
    rcases kτ with ⟨rfl, h0'⟩ | ⟨lo', hi', k', rfl, hk', hθ', h0'⟩ | ⟨hG', I', hI', hS'⟩
  · exact absurd hlt.exists.choose_spec (lt_irrefl _)
  · exact absurd h0 h0'.ne'
  · rw [h0] at hG'; exact absurd (G_zero _) hG'
  · exact absurd h0' h0.ne'
  · rw [hN.apart lo hi k lo' hi' k' hk hk' (hθ.symm.trans hθ')] at hlt
    exact absurd hlt.exists.choose_spec (lt_irrefl _)
  · exact absurd (hN.quiet a v hv lo hi k σ hk hθ) hG'
  · rw [h0'] at hG; exact absurd (G_zero _) hG
  · exact absurd (hN.quiet a v hv lo' hi' k' σ hk' hθ') hG
  · obtain ⟨ε₁, hε₁, hI⟩ := hI
    obtain ⟨ε₂, hε₂, hI'⟩ := hI'
    have hη : 0 < |G (path v) σ| / 4 := by have := abs_pos.2 hG; positivity
    refine ⟨_, hη, ?_⟩
    filter_upwards [hI, hI', hS, hS', hlt, good_matched g hv (lt_min hη (lt_min hε₁ hε₂)),
      g.scale.eventually_gt_atTop 0, g.ring a _ hη] with j k1 k2 k3 k4 k5 ⟨R, M⟩ hP hr i e hi hi' he
    have r1 := k1 _ ((min_le_right _ _).trans (min_le_left _ _)) R M
    have r2 := k2 _ ((min_le_right _ _).trans (min_le_right _ _)) R M
    have r3 := M.right r1 r2
    obtain rfl : i = I j := by omega
    refine big_event M hP hη.le hr r1 he ?_
    have := min_le_left (|G (path v) σ| / 4) (min ε₁ ε₂)
    linarith

end CriticalFK.P1291
