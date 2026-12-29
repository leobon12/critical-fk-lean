import CriticalFK.P1878Firm

/-! P1878: the certificate `P1825.Along` for the primary callers, by induction on the address, and for a caller stopped at a time
strictly before the end of its route. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1878
open S03 S08 S48 I01 P656 P1153 P1291 P1825
open P1295 (nodePerim)
open P1665 (under)

/-- The way goes on at the caller c: either c has a new source, or it uses the list of d. -/
def Rest {k : ℕ} (x : FiniteSample k) (P κ θ : ℝ) (K : ℕ) (d c : FanCaller (ST1.representative x.1.1)) (a : List ℕ) : Prop :=
  if c.fresh = true then 0 < c.disk.filling.1 ∧ κ ≤ sourceSeed x.2 c.disk.key ∧ ∀ b, b <+: a → κ ≤ nodePerim (callerTree x c P 1 b)
  else Along x P κ θ K d c a

theorem Rest.mono {k : ℕ} {x : FiniteSample k} {P κ κ' θ : ℝ} {K K' : ℕ} {d c : FanCaller (ST1.representative x.1.1)} {a : List ℕ}
    (hP : 0 < P) (hκ : κ' ≤ κ) (hK : K ≤ K') (h : Rest x P κ θ K d c a) : Rest x P κ' θ K' d c a := by
  unfold Rest at h ⊢
  split_ifs at h ⊢ with hf
  · exact ⟨h.1, hκ.trans h.2.1, fun b hb => hκ.trans (h.2.2 b hb)⟩
  · exact Along.mono hP hκ hK a h

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The limit paths are positive before their ends. -/
def Hold (p : PrimaryData Ω) (ω : Ω) : Prop := ∀ a v, (p.limit ω).tree a = .inr v → ∀ t : ℝ≥0, (t : ℝ≥0∞) < life v →
  ∃ δ > 0, Held (path v) t δ

theorem perim_same {x : PalmSample} {A : S12.Address} {c} (hc : finiteCaller x A = some c) (P u u' : ℝ) (b : List ℕ) :
    nodePerim (callerTree x.2.1 c P u b) = nodePerim (finitePrimary x P u' (under A b)) := by
  have h2 : finiteCaller x (under A b) = descendCaller x.2.1 c b := by rw [P1665.finiteCaller_under, hc, Option.bind_some]
  simp only [callerTree, finitePrimary, h2]
  cases descendCaller x.2.1 c b <;> rfl

theorem fresh_ev (T : P1697.Typ p ω) (A : S12.Address) (a : List ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop, ∀ c,
    finiteCaller (p.finite j ω) A = some c → 0 < c.disk.filling.1 ∧ κ ≤ sourceSeed (p.finite j ω).2.1.2 c.disk.key ∧
      ∀ b, b <+: a → κ ≤ nodePerim (callerTree (p.finite j ω).2.1 c (p.scale j) 1 b) := by
  obtain ⟨κ₁, h1, h2⟩ := seed_ev T A
  choose f f0 hf using fun b => perim_ev T (under A b)
  obtain ⟨κ₂, h3, h4⟩ := margin a.inits.toFinset f
  refine ⟨min κ₁ κ₂, lt_min h1 h3, ?_⟩
  filter_upwards [h2, (eventually_all_finset a.inits.toFinset).2 fun b _ => hf b] with j h5 h6 c hc
  refine ⟨(h5 c hc).1, (min_le_left _ _).trans (h5 c hc).2, fun b hb => ?_⟩
  have hb' : b ∈ a.inits.toFinset := List.mem_toFinset.2 ((List.mem_inits _ _).2 hb)
  rw [perim_same hc _ _ (pairAreaUnit (p.scale j))]
  exact (min_le_right _ _).trans ((h4 b hb' (f0 b)).le.trans (h6 b hb'))

/-- Long sides of a primary caller, with a margin of size `ε`. -/
theorem steps_ev (T : P1697.Typ p ω) (H : Hold p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) A = some c → StepFirm (p.finite j ω).2.1 c (p.scale j) ε δ :=
  node_firm T.base.scale hv (T.base.node A) (T.base.life A v hv) (H A v hv) hε

theorem clock_ev (T : P1697.Typ p ω) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, 1 ≤ ε * F05.peelingTime (p.scale j) := by
  filter_upwards [(T_atTop T.base.scale).eventually_ge_atTop (1 / ε)] with j hj
  have := (div_le_iff₀ hε).1 hj
  rw [mul_comm]; exact this

theorem firm_ev (T : P1697.Typ p ω) (H : Hold p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ ≤ (life v).toReal / 2) : ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℕ, ∀ᶠ j in atTop, ∀ c d, finiteCaller (p.finite j ω) A = some c →
      c.fresh = false → Kin d c → P1825.Firm (p.finite j ω).2.1 (p.scale j) κ θ K d c := by
  set ε : ℝ≥0 := (θ / 2).toNNReal with hε
  have e : (ε : ℝ) = θ / 2 := Real.coe_toNNReal _ (by positivity)
  have hε0 : 0 < ε := by rw [← NNReal.coe_pos, e]; positivity
  obtain ⟨δ, hδ, h1⟩ := steps_ev T H hv hε0
  obtain ⟨n, h2⟩ := aims_ev T A
  refine ⟨δ, hδ, n + 1, ?_⟩
  filter_upwards [h1, h2, clock_ev T (show (0 : ℝ) < ε by exact_mod_cast hε0), T.base.scale.eventually_gt_atTop 0,
    room T hv (I := fun _ => 0) (τ := 0) (θ := ε) (by simp) (by rw [e]; linarith), P1697.data_ev T A]
    with j a1 a2 a3 a4 a5 ⟨c', b1, _, b3, _⟩ c d hc hf hk
  cases b1.symm.trans hc
  have hs : c'.sourceIndex = 0 := by
    rcases b3.shape with ⟨h, -⟩ | ⟨-, h⟩
    · rw [h] at hf; cases hf
    · exact h
  have a5 := a5 c' hc
  have := firm_of (P964.finite_valid hc) hf hs hk (a2 c' hc) a4 hδ (a1 c' hc) a3 (by push_cast at a5; linarith)
  rwa [e, show 2 * (θ / 2) = θ by ring] at this

/-- **The certificate of the primary callers.** -/
theorem tree_ev (T : P1697.Typ p ω) (H : Hold p ω) (a : List ℕ) : ∀ A : S12.Address, ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ →
    ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℕ, ∀ᶠ j in atTop, ∀ c d, finiteCaller (p.finite j ω) A = some c → (c.fresh = false → Kin d c) →
      Rest (p.finite j ω).2.1 (p.scale j) κ θ K d c a := by
  induction a with
  | nil =>
    intro A
    obtain ⟨v, hv, hg⟩ := P964.present T.conv.good A
    have hl : 0 < (life v).toReal := ENNReal.toReal_pos hg.life_pos.ne' hg.life_top
    refine ⟨_, half_pos hl, fun θ h1 h2 => ?_⟩
    obtain ⟨κ₁, k1, K, h3⟩ := firm_ev T H hv h1 h2
    obtain ⟨κ₂, k2, h4⟩ := fresh_ev T A []
    refine ⟨min κ₁ κ₂, lt_min k1 k2, K, ?_⟩
    filter_upwards [h3, h4, T.base.scale.eventually_gt_atTop 0] with j h3 h4 hP c d hc hk
    unfold Rest
    split_ifs with hf
    · obtain ⟨b1, b2, b3⟩ := h4 c hc
      exact ⟨b1, (min_le_right _ _).trans b2, fun b hb => (min_le_right _ _).trans (b3 b hb)⟩
    · have hf := Bool.eq_false_iff.2 hf
      exact Firm.mono hP (h3 c d hc hf (hk hf)) (min_le_left _ _) le_rfl
  | cons i a ih =>
    intro A
    obtain ⟨v, hv, hg⟩ := P964.present T.conv.good A
    have hl : 0 < (life v).toReal := ENNReal.toReal_pos hg.life_pos.ne' hg.life_top
    obtain ⟨I, τ, t1, t2, t3⟩ := kid_ev T hv i
    obtain ⟨θ₁, q1, ih⟩ := ih (P873.child A i)
    refine ⟨min θ₁ (min ((life v).toReal / 2) (((life v).toReal - τ) / 2)), lt_min q1 (lt_min (half_pos hl) (half_pos (sub_pos.2 t1))),
      fun θ h1 h2 => ?_⟩
    have h2a := h2.trans (min_le_left _ _)
    have h2b := h2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2c := h2.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨κ₁, k1, K₁, h3⟩ := firm_ev T H hv h1 h2b
    obtain ⟨κ₂, k2, h4⟩ := fresh_ev T A (i :: a)
    obtain ⟨κ₃, k3, K₃, h5⟩ := ih θ h1 h2a
    refine ⟨min κ₁ (min κ₂ κ₃), lt_min k1 (lt_min k2 k3), max K₁ K₃, ?_⟩
    filter_upwards [h3, h4, h5, t3, room T hv t2 (θ := θ) (by linarith), T.base.scale.eventually_gt_atTop 0]
      with j h3 h4 h5 ⟨e, c', e1, e2, e3⟩ h6 hP c d hc hk
    cases e2.symm.trans hc
    unfold Rest
    split_ifs with hf
    · obtain ⟨b1, b2, b3⟩ := h4 c' hc
      have hm : min κ₁ (min κ₂ κ₃) ≤ κ₂ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨b1, hm.trans b2, fun b hb => hm.trans (b3 b hb)⟩
    · have hf := Bool.eq_false_iff.2 hf
      refine ⟨Firm.mono hP (h3 c' d hc hf (hk hf)) (min_le_left _ _) (le_max_left _ _), I j, e, e1, h6 c' hc, ?_, ?_⟩
      · have := e3
        rw [P873.finiteCaller_child, hc, Option.bind_some] at this
        exact this
      · exact Rest.mono hP ((min_le_right _ _).trans (min_le_right _ _)) (le_max_right _ _) (h5 _ d e3 fun h => (hk hf).kid e h)

end CriticalFK.P1878
