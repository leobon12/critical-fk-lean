import CriticalFK.P1471Cell
import CriticalFK.P2142Window
import CriticalFK.P1694Fresh

/-! P2047, runs next to a time: the steps between two times on one side of θ, without the step of a jump at θ, are near one point of the sphere which does not depend on the size
(`half_point`). Smallness is `P1374.run_small`; the point is given by a descendant with a small limit cell which is born in the run (`anchor`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open S08 I01 P1153 P1374
open P1471 (Spot)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The steps from M on, before M', are near q. -/
def Nearly (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (M M' : ℕ → ℕ) (ε : ℝ) (q : ST1.Sphere) : Prop :=
  ∀ᶠ j in atTop, ∀ z ∈ p.placement ω j '' exploredCell (p.finite j ω) a (M j) (M' j), dist z q < ε

/-- Every caller has points near a fixed point. -/
def Anchored (p : PrimaryData Ω) (ω : Ω) : Prop := ∀ l, ∀ ε : ℝ, 0 < ε → ∃ q, ∀ᶠ j in atTop, ∃ z ∈ finitePrimaryCell p ω j l, dist z q < ε

theorem anchored (F : Spot p ω) : Anchored p ω := by
  intro l ε hε
  obtain ⟨A, hA⟩ := F.mesh (ε / 2) (half_pos hε)
  obtain ⟨u, hu⟩ : ∃ u, P598.below' l u ∉ A := by
    have hinj : Function.Injective fun n : ℕ => P598.below' l (List.replicate n 0) := by
      intro n n' h
      obtain ⟨s, l, rfl⟩ := P1587.side_address l
      dsimp only at h
      rw [P1587.side_below, P1587.side_below] at h
      have h1 := congrArg (fun a => (P661.sideOf a).2.length) h
      have ho : ∀ side a, P661.sideOf (S48.sideAddress side a) = (side, a) := fun side a => by cases side <;> cases a <;> rfl
      simpa [ho] using h1
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset A
    exact ⟨_, hn⟩
  set e := P598.below' l u with he
  have hsmall := hA e hu (P1160.present_all F.fine.good e)
  have hne : ∀ᶠ j in atTop, (finitePrimaryCell p ω j e).Nonempty := by
    filter_upwards [F.fine.full e] with j ⟨d, hd, _⟩
    have hd : finiteCaller (p.finite j ω) e = some d := hd
    unfold finitePrimaryCell; rw [hd]
    exact (cell_nonempty d.disk).image _
  have hnear := F.near e (ε / 2) (half_pos hε)
  obtain ⟨j, ⟨z, hz⟩, h1⟩ := (hne.and hnear).exists
  obtain ⟨q, hq, -⟩ := h1 z hz
  refine ⟨q, ?_⟩
  filter_upwards [hne, hnear] with j ⟨z, hz⟩ h1
  obtain ⟨w, hw, h2⟩ := h1 z hz
  exact ⟨z, P1587.cell_below p ω j l u hz, (dist_triangle z w q).trans_lt (by linarith [hsmall w hw q hq])⟩

/-- **Steps on one side of a time.** -/
theorem half_point (F : P1587.Fine p ω) (An : Anchored p ω) (hv : (p.limit ω).tree a = .inr v) {ε : ℝ} (hε : 0 < ε) (θ : ℝ≥0) : ∃ δ : ℝ, 0 < δ ∧ ∀ σ₁ σ₂ : ℝ≥0, σ₁ < σ₂ →
    (σ₂ : ℝ) ≤ (life v).toReal → ∀ M M' : ℕ → ℕ, Tendsto (fun j => (M j : ℝ) / T p j) atTop (𝓝 σ₁) → Tendsto (fun j => (M' j : ℝ) / T p j) atTop (𝓝 σ₂) →
      ((θ = σ₂ ∧ |(σ₁ : ℝ) - θ| < δ ∧ (G (path v) θ ≠ 0 → ∃ I, At p ω a v I θ ∧ ∀ᶠ j in atTop, M' j ≤ I j)) ∨
        (θ = σ₁ ∧ |(σ₂ : ℝ) - θ| < δ ∧ (G (path v) θ ≠ 0 → ∃ I, At p ω a v I θ ∧ ∀ᶠ j in atTop, I j < M j))) →
      ∃ q, Nearly p ω a M M' ε q := by
  have g := F.base
  obtain ⟨δ, hδ, hrun⟩ := run_small g hv F.sweep (half_pos hε) θ
  refine ⟨δ, hδ, fun σ₁ σ₂ h12 hl M M' h1 h2 H => ?_⟩
  have hT := T_atTop g.scale
  obtain ⟨τ, ⟨t1, t2⟩, t0⟩ := (P1160.node_good F.good hv).jumps h12 hl
  have hτ : (τ : ℝ) < (life v).toReal := (NNReal.coe_lt_coe.2 t2).trans_le hl
  obtain ⟨K, n, hK, hn⟩ := jump_kid g hv (P1694.top_of hτ) t0
  obtain ⟨q, hq⟩ := An (P873.child a n) _ (half_pos hε)
  have hMM : ∀ᶠ j in atTop, M j < M' j := lt_ev g tendsto_id h1 h2 (NNReal.coe_lt_coe.2 h12)
  -- the last step
  have h2' : Tendsto (fun j => ((M' j - 1 : ℕ) : ℝ) / T p j) atTop (𝓝 σ₂) := by
    have h3 := h2.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hT)
    rw [sub_zero] at h3
    refine h3.congr' (hMM.mono fun j hj => ?_)
    beta_reduce; rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div]
  have hsmall : ∀ᶠ j in atTop, Small (ε / 2) (p.placement ω j '' exploredCell (p.finite j ω) a (M j) (M' j)) := by
    have pick : ∀ {Q : (ℕ → ℕ) → Prop}, (G (path v) θ ≠ 0 → ∃ I, Q I) → ∃ I, G (path v) θ ≠ 0 → Q I := fun {Q} h => by
      by_cases h0 : G (path v) θ = 0
      · exact ⟨fun _ => 0, fun h' => absurd h0 h'⟩
      · obtain ⟨I, h3⟩ := h h0; exact ⟨I, fun _ => h3⟩
    rcases H with ⟨rfl, hσ, hI⟩ | ⟨rfl, hσ, hI⟩
    · obtain ⟨I, hI⟩ := pick hI
      have := hrun σ₁ hσ atTop id (fun j => M' j - 1) M I tendsto_id h2' h1 (fun h => (hI h).1) (by
        by_cases h : G (path v) θ = 0
        · exact .of_forall fun j h' => absurd h h'
        · filter_upwards [(hI h).2, hMM] with j h3 h4 _
          exact .inl (by simp only [id]; omega))
      filter_upwards [this, hMM] with j hj h4
      rwa [min_eq_right (by omega), max_eq_left (by omega), Nat.sub_add_cancel (by omega)] at hj
    · obtain ⟨I, hI⟩ := pick hI
      have := hrun σ₂ hσ atTop id M (fun j => M' j - 1) I tendsto_id h1 h2' (fun h => (hI h).1) (by
        by_cases h : G (path v) θ = 0
        · exact .of_forall fun j h' => absurd h h'
        · filter_upwards [(hI h).2, hMM] with j h3 h4 _
          exact .inr (by simp only [id]; omega))
      filter_upwards [this, hMM] with j hj h4
      rwa [min_eq_left (by omega), max_eq_right (by omega), Nat.sub_add_cancel (by omega)] at hj
  refine ⟨q, ?_⟩
  filter_upwards [hsmall, hq, hn, lt_ev g tendsto_id h1 (at_tendsto g hv hK) (NNReal.coe_lt_coe.2 t1),
    lt_ev g tendsto_id (at_tendsto g hv hK) h2 (NNReal.coe_lt_coe.2 t2)] with j h3 ⟨z₀, h4, h5⟩ ⟨e, c, h6, _, h7⟩ h8 h9 z hz
  rw [kid_cell h7] at h4
  refine (dist_triangle z z₀ q).trans_lt ?_
  have h10 : z₀ ∈ p.placement ω j '' exploredCell (p.finite j ω) a (M j) (M' j) := by
    obtain ⟨y, hy, rfl⟩ := h4
    exact mem_image_of_mem _ ⟨K j, e, le_of_lt h8, h9, h6, .inl hy⟩
  have := h3 z hz z₀ h10
  linarith

theorem explored_mono {x : PalmSample} {l l' r r' : ℕ} (h1 : l' ≤ l) (h2 : r ≤ r') : exploredCell x a l r ⊆ exploredCell x a l' r' :=
  fun _ ⟨i, e, h3, h4, h5⟩ => ⟨i, e, h1.trans h3, h4.trans_le h2, h5⟩

/-- **Steps around a time without a jump.** -/
theorem full_point (F : P1587.Fine p ω) (An : Anchored p ω) (hv : (p.limit ω).tree a = .inr v) {ε : ℝ} (hε : 0 < ε) {θ : ℝ≥0} (h0 : G (path v) θ = 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ σ₁ σ₂ : ℝ≥0, σ₁ < σ₂ →
    σ₁ ≤ θ → θ ≤ σ₂ → (σ₂ : ℝ) ≤ (life v).toReal → abs ((σ₁ : ℝ) - θ) < δ → abs ((σ₂ : ℝ) - θ) < δ → ∀ M M' : ℕ → ℕ, Tendsto (fun j => (M j : ℝ) / T p j) atTop (𝓝 σ₁) →
      Tendsto (fun j => (M' j : ℝ) / T p j) atTop (𝓝 σ₂) → ∃ q, Nearly p ω a M M' ε q := by
  have g := F.base
  obtain ⟨δ, hδ, H⟩ := half_point F An hv (show 0 < ε / 4 by positivity) θ
  refine ⟨δ, hδ, fun σ₁ σ₂ h12 a1 a2 hl d1 d2 M M' h1 h2 => ?_⟩
  have up : ∀ {q}, Nearly p ω a M M' (ε / 4) q → Nearly p ω a M M' ε q := fun h => h.mono fun j hj z hz => (hj z hz).trans (by linarith)
  rcases a1.eq_or_lt with rfl | b1
  · exact (H _ _ h12 hl M M' h1 h2 (.inr ⟨rfl, d2, fun h => absurd h0 h⟩)).imp fun _ => up
  rcases a2.eq_or_lt with rfl | b2
  · exact (H _ _ h12 hl M M' h1 h2 (.inl ⟨rfl, d1, fun h => absurd h0 h⟩)).imp fun _ => up
  -- the steps on both sides share one step
  set K : ℕ → ℕ := fun j => ⌊F05.peelingTime (p.scale j) * θ⌋₊ with hK
  have hT := T_atTop g.scale
  have k1 : Tendsto (fun j => (K j : ℝ) / T p j) atTop (𝓝 θ) := P966.flat_tendsto g θ
  have k2 : Tendsto (fun j => ((K j + 1 : ℕ) : ℝ) / T p j) atTop (𝓝 θ) := by
    have h3 := k1.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hT)
    rw [add_zero] at h3
    exact h3.congr fun j => by rw [Nat.cast_add, Nat.cast_one, add_div]
  have hθ : (θ : ℝ) < (life v).toReal := (NNReal.coe_lt_coe.2 b2).trans_le hl
  obtain ⟨q₁, hq₁⟩ := H _ _ b1 hθ.le M (fun j => K j + 1) h1 k2 (.inl ⟨rfl, d1, fun h => absurd h0 h⟩)
  obtain ⟨q₂, hq₂⟩ := H _ _ b2 hl K M' k1 h2 (.inr ⟨rfl, d2, fun h => absurd h0 h⟩)
  have hlen : Tendsto (fun j => ((requestTrace (p.finite j ω) a).length : ℝ) / T p j) atTop (𝓝 (life v).toReal) :=
    (node_parts g.scale hv (g.node a) (g.life a v hv)).2.1
  refine ⟨q₁, ?_⟩
  filter_upwards [hq₁, hq₂, lt_ev g tendsto_id h1 k1 (NNReal.coe_lt_coe.2 b1), lt_ev g tendsto_id k1 h2 (NNReal.coe_lt_coe.2 b2),
    lt_ev g tendsto_id k1 hlen hθ] with j e1 e2 (e3 : M j < K j) (e4 : K j < M' j) (e5 : K j < _)
  obtain ⟨y, hy⟩ := cell_nonempty (requestTrace (p.finite j ω) a)[K j].child
  have hy' : ∀ l r, l ≤ K j → K j < r → p.placement ω j y ∈ p.placement ω j '' exploredCell (p.finite j ω) a l r := fun l r h h' =>
    mem_image_of_mem _ ⟨K j, _, h, h', List.getElem?_eq_getElem e5, .inl hy⟩
  have e6 := e1 _ (hy' _ _ e3.le (Nat.lt_succ_self _))
  have e7 := e2 _ (hy' _ _ le_rfl e4)
  rintro z ⟨w, ⟨i, ev, i1, i2, i3⟩, rfl⟩
  rcases Nat.lt_or_ge i (K j + 1) with h | h
  · exact (e1 _ (mem_image_of_mem _ ⟨i, ev, i1, h, i3⟩)).trans (by linarith)
  · have e8 := e2 _ (mem_image_of_mem _ ⟨i, ev, by omega, i2, i3⟩)
    have r1 := dist_triangle4 (p.placement ω j w) q₂ (p.placement ω j y) q₁
    rw [dist_comm q₂] at r1
    linarith
end CriticalFK.P2047
#print axioms CriticalFK.P2047.full_point
