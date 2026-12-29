import CriticalFK.P1153
import CriticalFK.P1792Steps
import CriticalFK.P1629Limits

/-! P1792: one node at one sample. The wanted bridges are jumps of the limit path before the end of its life; at all large
sizes they are steps in a fixed order, with other steps between them, and the route goes on after the last one. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1792
open S08 I01 P1153 P873
open P872 (Cut InteriorSeeds StepChart)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {g : ℝ≥0 → ℝ} {K : ℝ≥0}

/-- In every close matching the step of the bridge child number `i` is matched with `τ`. -/
def Hits (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (g : ℝ≥0 → ℝ) (K : ℝ≥0) (i : ℕ) (τ : ℝ≥0) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, ∀ᶠ j in atTop, ∀ R, Matched (p.finite j ω) a (p.scale j) g K ε R →
    ∃ s e c, R s τ ∧ (requestTrace (p.finite j ω) a)[s]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e) ∧ 0 < e.child.filling.1

/-- **The time of a wanted bridge.** -/
theorem bridge_time (hP : Tendsto p.scale atTop atTop)
    (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) g K ε R)
    (hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |g τ|}.Finite) {i : ℕ} (hr : Requested p ω a i)
    (hal : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (child a i) = some c ∧ 0 < c.disk.filling.1)
    (hk : P1629.Kid p ω false a i) {t ε₁ : ℝ} (hE : Early p ω a i t ε₁) :
    ∃ τ ≤ K, g τ < 0 ∧ (τ : ℝ) ≤ t ∧ Hits p ω a g K i τ := by
  obtain ⟨f, ε, r, η, hε, hη, hev⟩ := hr
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  obtain ⟨J, ε₀, h0, hS⟩ := sep_exists hfin hε' (gap_limit hP hM hε' hη (hev.mono fun j h => h.1))
  have key : ∀ δ ≤ ε₀, ∀ᶠ j in atTop, ∀ R, Matched (p.finite j ω) a (p.scale j) g K δ R →
      ∃ τ ∈ J, decide (0 < g τ) = f ∧ rk g J τ = r ∧ f = false ∧ (τ : ℝ) ≤ t + δ ∧
      ∃ s e c, R s τ ∧ (requestTrace (p.finite j ω) a)[s]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e) ∧ 0 < e.child.filling.1 := by
    intro δ hδ
    filter_upwards [hev, hal, hk, hE.2.2, hP.eventually_gt_atTop 0, (P873.peelingTime_atTop.comp hP).eventually_gt_atTop 0]
      with j ⟨_, s, e, c, q1, q2, q3, q4⟩ ⟨d, hd, hd0⟩ ⟨s', e', c', k1, k2, k3, k4⟩ ⟨s₁, e₁, c₁, l1, _, l2, l3, l4⟩ h1 h2 R M
    obtain ⟨τ, hτ, hR, hf, hrk⟩ := of_rank M (hS δ hδ) h1 q1
    have he0 : 0 < e.child.filling.1 := by
      rw [q4, Option.some.injEq] at hd
      rwa [← hd, P505.detachedCaller_disk] at hd0
    have htr : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, q3]
    cases q3.symm.trans k1
    cases q3.symm.trans l3
    obtain rfl := step_unique (htr ▸ q2) (htr ▸ k2) he0 (Option.some.inj (q4.symm.trans k3))
    obtain rfl := step_unique (htr ▸ q2) (htr ▸ l1) he0 (Option.some.inj (q4.symm.trans l4))
    cases q2.symm.trans k2
    refine ⟨τ, hτ, hf, hrk, ?_, ?_, s, e, c, hR, q2, q3, q4, he0⟩
    · rcases (jumpIndices_kind q1 q2).2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd (k4.1 h) (by simp)
      · exact h
    · have h3 := abs_le.mp (M.near hR)
      have h4 : (s : ℝ) / F05.peelingTime (p.scale j) ≤ t := (div_le_iff₀ h2).mpr l2
      linarith
  obtain ⟨j, hj, R, M⟩ := ((key ε₀ le_rfl).and (hM ε₀ h0)).exists
  obtain ⟨τ, hτ, hf, hrk, hf0, -⟩ := hj R M
  obtain ⟨m1, m2⟩ := ((hS _ le_rfl).mem τ).mp hτ
  have same : ∀ τ' ∈ J, decide (0 < g τ') = f → rk g J τ' = r → τ' = τ := fun τ' h1 h2 h3 =>
    rk_inj h1 hτ (h2.trans hf.symm) (h3.trans hrk.symm)
  refine ⟨τ, m1, ?_, ?_, ε₀, h0, fun δ hδ => ?_⟩
  · rw [hf0, decide_eq_false_iff_not, not_lt] at hf
    exact lt_of_le_of_ne hf fun h => by rw [h, abs_zero] at m2; linarith
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨j, hj, R, M⟩ := ((key _ (min_le_left ε₀ δ)).and (hM _ (lt_min h0 hδ))).exists
    obtain ⟨τ', h1, h2, h3, -, h4, -⟩ := hj R M
    rw [same τ' h1 h2 h3] at h4
    exact h4.trans (by linarith [min_le_right ε₀ δ])
  · filter_upwards [key δ hδ] with j hj R M
    obtain ⟨τ', h1, h2, h3, -, -, h4⟩ := hj R M
    rwa [same τ' h1 h2 h3] at h4

/-- Two children with one time are equal. -/
theorem Hits.unique (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) g K ε R)
    {i i' : ℕ} {τ : ℝ≥0} (h : Hits p ω a g K i τ) (h' : Hits p ω a g K i' τ) : i = i' := by
  obtain ⟨ε, h0, h⟩ := h
  obtain ⟨ε', h0', h'⟩ := h'
  obtain ⟨j, ⟨R, M⟩, h1, h2⟩ := ((hM _ (lt_min h0 h0')).and ((h _ (min_le_left _ _)).and (h' _ (min_le_right _ _)))).exists
  obtain ⟨s, e, c, q1, q2, q3, q4, q5⟩ := h1 R M
  obtain ⟨s', e', c', r1, r2, r3, r4, -⟩ := h2 R M
  obtain rfl := M.right q1 r1
  cases q2.symm.trans r2
  cases q3.symm.trans r3
  exact child_unique q4 r4 (by rwa [P505.detachedCaller_disk])

/-- The cuts at the times in `S`, in their order. -/
def bridgeCuts (g : ℝ≥0 → ℝ) (J S : Finset ℝ≥0) : List Cut := S.sort.map fun τ => .jump false (rk g J τ)

theorem bridgeCuts_get {J S : Finset ℝ≥0} {m : ℕ} {c : Cut} (h : (bridgeCuts g J S)[m]? = some c) :
    ∃ τ ∈ S, S.sort[m]? = some τ ∧ c = .jump false (rk g J τ) := by
  obtain ⟨τ, h1, h2⟩ := List.getElem?_map .. ▸ h |> Option.map_eq_some_iff.mp
  exact ⟨τ, (Finset.mem_sort _).mp (List.mem_of_getElem? h1), h1, h2.symm⟩

/-- **The order of the steps at one large size.** -/
theorem steps_ev (hP : Tendsto p.scale atTop atTop)
    (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) g K ε R)
    {Λ : ℝ} (hΛ : 0 < Λ) (hlen : Tendsto (fun j => ((requestTrace (p.finite j ω) a).length : ℝ) /
      F05.peelingTime (p.scale j)) atTop (𝓝 Λ)) {κ : ℚ} {J S : Finset ℝ≥0} {ε₀ : ℝ} (h0 : 0 < ε₀)
    (hS : ∀ ε ≤ ε₀, Sep g K κ J ε) (hSJ : S ⊆ J) (hneg : ∀ τ ∈ S, g τ < 0) (hpos : ∀ τ ∈ S, 0 < τ)
    (hlt : ∀ τ ∈ S, (τ : ℝ) < Λ) : ∀ᶠ j in atTop, ∃ b e : ℕ → ℕ, e 0 = 0 ∧
      e (bridgeCuts g J S).length < (requestTrace (p.finite j ω) a).length ∧
      ∀ m c, (bridgeCuts g J S)[m]? = some c →
        (∀ u, c.steps (p.finite j ω) a (p.scale j) κ u m = some (b (m + 1), e (m + 1))) ∧ e m < b (m + 1) := by
  obtain ⟨σ₁, s1, s1'⟩ := margin S fun τ => τ
  obtain ⟨σ₂, s2, s2'⟩ := margin S fun τ => Λ - τ
  obtain ⟨σ₃, s3, s3'⟩ := margin (S ×ˢ S) fun z => (z.2 : ℝ) - z.1
  set σ := min (min σ₁ σ₂) (min σ₃ Λ) / 4 with hσ
  have hm : 0 < min (min σ₁ σ₂) (min σ₃ Λ) := lt_min (lt_min s1 s2) (lt_min s3 hΛ)
  have hσ0 : 0 < σ := by positivity
  have e1 : 4 * σ ≤ σ₁ := by rw [hσ]; linarith [min_le_left (min σ₁ σ₂) (min σ₃ Λ), min_le_left σ₁ σ₂]
  have e2 : 4 * σ ≤ σ₂ := by rw [hσ]; linarith [min_le_left (min σ₁ σ₂) (min σ₃ Λ), min_le_right σ₁ σ₂]
  have e3 : 4 * σ ≤ σ₃ := by rw [hσ]; linarith [min_le_right (min σ₁ σ₂) (min σ₃ Λ), min_le_left σ₃ Λ]
  have e4 : 4 * σ ≤ Λ := by rw [hσ]; linarith [min_le_right (min σ₁ σ₂) (min σ₃ Λ), min_le_right σ₃ Λ]
  filter_upwards [hM _ (lt_min h0 hσ0), hP.eventually_gt_atTop 0,
    (P873.peelingTime_atTop.comp hP).eventually_gt_atTop (1 / σ), hlen.eventually_const_lt (show Λ - σ < Λ by linarith)]
    with j ⟨R, M⟩ hPj hT hl
  simp only [Function.comp] at hT
  set T := F05.peelingTime (p.scale j)
  have hT0 : 0 < T := lt_trans (by positivity) hT
  have hT1 : 1 < σ * T := by rwa [div_lt_iff₀ hσ0, mul_comm] at hT
  rw [lt_div_iff₀ hT0] at hl
  have Se := hS _ (min_le_left ε₀ σ)
  have hex : ∀ τ ∈ S, ∃ i, R i τ := fun τ hτ => by
    obtain ⟨h1, h2⟩ := (Se.mem τ).mp (hSJ hτ)
    exact M.find τ h1 (Se.small.trans h2)
  choose! F hF using hex
  have near : ∀ τ ∈ S, (τ - σ) * T ≤ F τ ∧ F τ ≤ (τ + σ) * T := by
    intro τ hτ
    have h1 := abs_le.mp ((M.near (hF τ hτ)).trans (min_le_right ε₀ σ))
    rw [← le_div_iff₀ hT0, ← div_le_iff₀ hT0]
    constructor <;> linarith
  have hget : ∀ {m τ}, S.sort[m]? = some τ → S.sort.getD m 0 = τ := fun h => by
    rw [List.getD_eq_getElem?_getD, h]; rfl
  refine ⟨fun k => F (S.sort.getD (k - 1) 0), fun k => if k = 0 then 0 else F (S.sort.getD (k - 1) 0) + 1, by simp, ?_, ?_⟩
  · have hlen' : (bridgeCuts g J S).length = S.sort.length := by simp [bridgeCuts]
    rw [hlen']
    dsimp only
    split_ifs with h
    · have : (0:ℝ) < (requestTrace (p.finite j ω) a).length := lt_trans (mul_pos (by linarith) hT0) hl
      exact_mod_cast this
    · have h1 := List.getElem?_eq_getElem (show S.sort.length - 1 < S.sort.length by omega)
      set τ := S.sort[S.sort.length - 1]'(by omega)
      have hτ : τ ∈ S := (Finset.mem_sort _).mp (List.getElem_mem _)
      rw [hget h1]
      have h2 := (near τ hτ).2
      have h3 := s2' τ hτ (by linarith [hlt τ hτ])
      have h4 : (τ + σ + σ) * T ≤ (Λ - σ) * T := mul_le_mul_of_nonneg_right (by linarith) hT0.le
      rw [add_mul _ σ] at h4
      have : ((F τ + 1 : ℕ) : ℝ) < (requestTrace (p.finite j ω) a).length := by push_cast; linarith
      exact_mod_cast this
  · intro m c hc
    obtain ⟨τ, hτ, h1, rfl⟩ := bridgeCuts_get hc
    have h2 := near τ hτ
    simp only [Nat.add_sub_cancel, hget h1, Nat.succ_ne_zero, ite_false]
    refine ⟨fun u => ?_, ?_⟩
    · have h3 := jump_rank M Se hPj (hF τ hτ) (hSJ hτ)
      rw [decide_eq_false (not_lt.mpr (hneg τ hτ).le)] at h3
      simp only [Cut.steps, h3, Option.map_some]
    · rcases m with - | m
      · simp only [ite_true]
        have h3 := s1' τ hτ (by exact_mod_cast hpos τ hτ)
        have : (0:ℝ) < F τ := (mul_pos (by linarith) hT0).trans_le h2.1
        exact_mod_cast this
      · obtain ⟨hm1, hm2⟩ := List.getElem?_eq_some_iff.mp h1
        have h3 := List.getElem?_eq_getElem (show m < S.sort.length by omega)
        have hlt' : S.sort[m] < τ := by
          rw [← hm2]
          exact List.pairwise_iff_getElem.mp (Finset.sortedLT_sort S).pairwise m (m + 1) (by omega) hm1 (by omega)
        have hτ' : S.sort[m] ∈ S := (Finset.mem_sort _).mp (List.getElem_mem _)
        rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, hget h3]
        have h4 := (near _ hτ').2
        have h5 := s3' (S.sort[m], τ) (Finset.mem_product.mpr ⟨hτ', hτ⟩) (sub_pos.mpr (by exact_mod_cast hlt'))
        dsimp only at h5
        have h6 : ((S.sort[m] : ℝ) + σ + σ) * T ≤ (τ - σ) * T := mul_le_mul_of_nonneg_right (by linarith) hT0.le
        rw [add_mul _ σ] at h6
        have : ((F S.sort[m] + 1 : ℕ) : ℝ) < F τ := by push_cast; linarith [h2.1]
        exact_mod_cast this

end CriticalFK.P1792
