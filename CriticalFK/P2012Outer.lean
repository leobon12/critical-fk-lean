import CriticalFK.P2012Union

/-! P2012: the far set of the limit (`outer`): closed, connected, away from the near positions. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2012
open S07 S09

/-- The gate is the aperture of one jump, or the old boundary, and the heights cross it once. -/
structure Gates (β : CriticalBranch) (P : Option (Side × Bool)) (g₀ g₁ : ℝ) : Prop where
  ends : ∀ a b, P = some (a, b) → (∃ t, Tip β t a g₀ ∧ Tip β t a g₁) ∨ (g₀ = 0 ∧ g₁ = 1)
  up : ∀ a, P = some (a, false) → MonotoneOn (ht β a) (Icc g₀ g₁)
  down : ∀ a, P = some (a, true) → AntitoneOn (ht β a) (Icc g₁ g₀)

/-- The piece of the gate: the disk in use. -/
def InUse (X : S48.StepData) (P : Option (Side × Bool)) (g₀ : ℝ) (j : ℕ) : Prop :=
  ∃ c a b, Pc X j c a ∧ P = some (a, b) ∧ Tip X.branch c.time a g₀

/-- The pieces outside of the window without the disk in use. -/
def JF (X : S48.StepData) (t₁ t₂ : ℝ≥0) (P : Option (Side × Bool)) (g₀ : ℝ) : Set ℕ :=
  {j | ∃ c a, Pc X j c a ∧ (c.time ≤ t₁ ∨ t₂ ≤ c.time) ∧ ¬ InUse X P g₀ j}

/-- The far set; `m` is the distance from the label at which the rim of the disk in use begins. -/
def outer (X : S48.StepData) (t₁ t₂ : ℝ≥0) (lo hi z : Side → ℝ) (P : Option (Side × Bool)) (g₀ g₁ m : ℝ) : Set ℂ :=
  mix X (fun a => {r | Far X.branch lo hi z P g₀ g₁ m a r}) (JF X t₁ t₂ P g₀)

variable {X : S48.StepData} {t₁ t₂ s₁ s₂ : ℝ≥0} {lo hi n₁ n₂ z : Side → ℝ} {k Δ : ℝ} {P : Option (Side × Bool)} {g₀ g₁ m : ℝ}
  (F : Field X.branch t₁ t₂ s₁ s₂ lo hi n₁ n₂ z k Δ P g₀ g₁) (G : Gates X.branch P g₀ g₁)
include F

/-- At the ends of the gate the heights are far from the label. -/
theorem Field.ends {a : Side} (hP : ∃ b, P = some (a, b)) : 10 * Δ ≤ |ht X.branch a g₀ - z a| ∧ 10 * Δ ≤ |ht X.branch a g₁ - z a| := by
  obtain ⟨b, hP⟩ := hP
  cases b
  · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_left a hP
    exact ⟨le_abs.2 (.inr (by linarith)), le_abs.2 (.inl (by linarith [k5 g₁ ⟨le_rfl, k3⟩]))⟩
  · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_right a hP
    exact ⟨le_abs.2 (.inr (by linarith)), le_abs.2 (.inl (by linarith [k5 g₁ ⟨k3, le_rfl⟩]))⟩

theorem Field.gate_mem {a : Side} (hP : ∃ b, P = some (a, b)) : g₀ ∈ Icc 0 (en X.branch a) ∧ g₁ ∈ Icc 0 (en X.branch a) := by
  have w := F.win.bounds F.lab a
  obtain ⟨b, hP⟩ := hP
  cases b
  · obtain ⟨k1, k2, k3, -⟩ := F.gate_left a hP
    exact ⟨⟨k1, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨k1, k2, k3, -⟩ := F.gate_right a hP
    exact ⟨⟨by linarith, k1⟩, by linarith, by linarith⟩

theorem Field.far_closed (a : Side) (hm : m ≤ 10 * Δ) : IsClosed {r | Far X.branch lo hi z P g₀ g₁ m a r} := by
  have hO : IsClosed {r | Out X.branch lo hi a r} :=
    isClosed_Icc.inter ((isClosed_le continuous_id continuous_const).union (isClosed_le continuous_const continuous_id))
  by_cases hP : ∃ b, P = some (a, b)
  swap
  · have e : {r | Far X.branch lo hi z P g₀ g₁ m a r} = {r | Out X.branch lo hi a r} :=
      Set.ext fun r => ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h'.1 hP⟩⟩
    rw [e]; exact hO
  have hc : IsClosed (Icc 0 (en X.branch a) ∩ (fun r => |ht X.branch a r - z a|) ⁻¹' Ici m) :=
    (((ht_cont F.lab a).sub continuousOn_const).abs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have e : {r | Far X.branch lo hi z P g₀ g₁ m a r} = {r | Out X.branch lo hi a r} ∩
      ((Iic (min g₀ g₁) ∪ Ici (max g₀ g₁)) ∪ (Icc 0 (en X.branch a) ∩ (fun r => |ht X.branch a r - z a|) ⁻¹' Ici m)) := by
    obtain ⟨e0, e1⟩ := F.ends hP
    ext r
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases h : r ∈ uIcc g₀ g₁
      · exact .inr ⟨h1.1, h2 ⟨hP, h⟩⟩
      · left
        rw [uIcc, mem_Icc, not_and_or, not_le, not_le] at h
        exact h.imp (fun h => h.le) fun h => h.le
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      have e2 : ∀ x, x = g₀ ∨ x = g₁ → m ≤ |ht X.branch a x - z a| := by
        rintro x (rfl | rfl)
        exacts [hm.trans e0, hm.trans e1]
      rcases h2 with (h2 | h2) | h2
      · exact e2 r ((min_choice g₀ g₁).imp (fun e => (le_antisymm h2 h.2.1).trans e) fun e => (le_antisymm h2 h.2.1).trans e)
      · exact e2 r ((max_choice g₀ g₁).imp (fun e => (le_antisymm h.2.2 h2).trans e) fun e => (le_antisymm h.2.2 h2).trans e)
      · exact h2.2
  rw [e]
  exact hO.inter ((isClosed_Iic.union isClosed_Ici).union hc)

include G

/-- The rims of the pieces outside are far positions. -/
theorem Field.far_rim (hm : m ≤ 10 * Δ) : ∀ j ∈ JF X t₁ t₂ P g₀, ∃ c a, Pc X j c a ∧
    Icc (bef X.branch a c.time) (aft X.branch a c.time) ⊆ {r | Far X.branch lo hi z P g₀ g₁ m a r} := by
  rintro j ⟨c, a, hc, ht', hu⟩
  refine ⟨c, a, hc, fun r hr => ?_⟩
  have hb := F.lab
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 hc.2.jump
  have hl := hc.2.jump.2.1
  refine ⟨⟨⟨by linarith [hr.1], hr.2.trans b3.le⟩, ?_⟩, fun hG => ?_⟩
  · rcases ht' with h | h
    · left
      refine hr.2.trans ?_
      rw [(F.win.lo a).2]
      rcases lt_or_eq_of_le h with h | h
      · exact (P183.after_lt_before _ a h).le.trans (P183.before_le_after _ _ _)
      · rw [h]
    · right
      refine le_trans ?_ hr.1
      rcases F.win.hi with ⟨-, h'⟩ | ⟨h', -⟩
      · rw [(h' a).1]
        rcases lt_or_eq_of_le h with h | h
        · exact (P183.before_le_after _ _ _).trans (P183.after_lt_before _ a h).le
        · rw [h]
      · exact absurd (hl.trans_le (h'.trans (by exact_mod_cast h))) (lt_irrefl _)
  · by_contra hcon
    obtain ⟨e0, e1⟩ := F.ends hG.1
    obtain ⟨⟨b, hP⟩, hg⟩ := hG
    have n0 : r ≠ g₀ := by rintro rfl; linarith [not_le.1 hcon]
    have n1 : r ≠ g₁ := by rintro rfl; linarith [not_le.1 hcon]
    rcases G.ends a b hP with ⟨t, h0, h1⟩ | ⟨rfl, rfl⟩
    · have : c.time = t := by
        rw [← P183.time_eq (branchPath X.branch) a hr.1 hr.2]
        have hba := P183.before_le_after (branchPath X.branch) a t
        have h3 : bef X.branch a t ≤ r ∧ r ≤ aft X.branch a t := by
          have k0 : bef X.branch a t ≤ g₀ ∧ g₀ ≤ aft X.branch a t := by rcases h0.2 with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
          have k1 : bef X.branch a t ≤ g₁ ∧ g₁ ≤ aft X.branch a t := by rcases h1.2 with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
          exact ⟨(le_min k0.1 k1.1).trans hg.1, hg.2.trans (max_le k0.2 k1.2)⟩
        exact P183.time_eq (branchPath X.branch) a h3.1 h3.2
      exact hu ⟨c, a, b, hc, hP, this ▸ h0⟩
    · rw [uIcc_of_le zero_le_one] at hg
      linarith [hg.2, hr.1]

theorem Field.outer_compact (hg : S48.StepGeometry X) (hR : Rims X) (hm : m ≤ 10 * Δ) : IsCompact (outer X t₁ t₂ lo hi z P g₀ g₁ m) := by
  refine mix_compact hg (fun a => F.far_closed a hm) (fun a r hr => hr.1.1) (fun j hj => ?_) hR
  obtain ⟨c, a, h1, h2⟩ := F.far_rim G hm j hj
  exact ⟨c, a, h1, h2 ⟨le_rfl, P183.before_le_after _ _ _⟩⟩

theorem Field.outer_sub (hg : S48.StepGeometry X) (hR : Rims X) (hm : m ≤ 10 * Δ) : outer X t₁ t₂ lo hi z P g₀ g₁ m ⊆ Metric.closedBall 0 1 := by
  intro x hx
  rcases mix_cases hg hR (F.far_rim G hm) hx with ⟨a, r, hr, rfl⟩ | ⟨j, ⟨c, a, hc, -⟩, u, hu, rfl⟩
  · exact inside hg hR a hr.1.1
  · exact P1491.ext_maps (hg.2.2.2.2.2.2.2.2.2.1 j c hc.1).2.1 (Metric.ball_subset_closedBall hu)

/-- The far positions hang together through the target, the gate and the start. -/
theorem Field.far_conn (_hm0 : 0 < m) (hm : m ≤ 10 * Δ) :
    IsConnected (⋃ a, branchPoint X.branch a '' {r | Far X.branch lo hi z P g₀ g₁ m a r}) := by
  have hb := F.lab
  set K : Set ℂ := ⋃ a, branchPoint X.branch a '' {r | Far X.branch lo hi z P g₀ g₁ m a r} with hK
  set x₀ : ℂ := X.branch.parent.chart X.branch.parent.target
  have w := F.win.bounds hb
  -- outside of the gate
  have off : ∀ {a r}, Out X.branch lo hi a r → (∀ b, P = some (a, b) → r ∈ uIcc g₀ g₁ → m ≤ |ht X.branch a r - z a|) →
      Far X.branch lo hi z P g₀ g₁ m a r := fun h1 h2 => ⟨h1, fun ⟨⟨b, hP⟩, h⟩ => h2 b hP h⟩
  have seg : ∀ {a : Side} {p q : ℝ}, (∀ x ∈ Icc p q, Far X.branch lo hi z P g₀ g₁ m a x) →
      IsPreconnected (branchPoint X.branch a '' Icc p q) ∧ branchPoint X.branch a '' Icc p q ⊆ K := fun {a p q} h =>
    ⟨isPreconnected_Icc.image _ ((pt_cont hb a).mono fun x hx => (h x hx).1.1),
      fun x hx => mem_iUnion.2 ⟨a, image_mono (fun x hx => h x hx) hx⟩⟩
  have z0 : ∀ a, branchPoint X.branch a 0 = x₀ := fun a => P183.point_zero hb a
  have low : ∀ {a r}, 0 ≤ r → (∀ x ∈ Icc 0 r, Far X.branch lo hi z P g₀ g₁ m a x) → ∃ T ⊆ K, x₀ ∈ T ∧ branchPoint X.branch a r ∈ T ∧ IsPreconnected T :=
    fun {a r} h0 h => ⟨_, (seg h).2, ⟨0, ⟨le_rfl, h0⟩, z0 a⟩, mem_image_of_mem _ ⟨h0, le_rfl⟩, (seg h).1⟩
  have high : ∀ {a r}, r ≤ en X.branch a → (∀ x ∈ Icc r (en X.branch a), Far X.branch lo hi z P g₀ g₁ m a x) →
      ∃ T ⊆ K, x₀ ∈ T ∧ branchPoint X.branch a r ∈ T ∧ IsPreconnected T :=
    fun {a r} h0 h => ⟨_, (seg h).2, ⟨_, ⟨h0, le_rfl⟩, P183.point_end hb a⟩, mem_image_of_mem _ ⟨le_rfl, h0⟩, (seg h).1⟩
  have step : ∀ {a p q}, (∀ x ∈ Icc p q, Far X.branch lo hi z P g₀ g₁ m a x) → ∀ {r r'}, r ∈ Icc p q → r' ∈ Icc p q →
      (∃ T ⊆ K, x₀ ∈ T ∧ branchPoint X.branch a r ∈ T ∧ IsPreconnected T) → ∃ T ⊆ K, x₀ ∈ T ∧ branchPoint X.branch a r' ∈ T ∧ IsPreconnected T := by
    rintro a p q h r r' hr hr' ⟨T, h1, h2, h3, h4⟩
    exact ⟨T ∪ branchPoint X.branch a '' Icc p q, union_subset h1 (seg h).2, .inl h2, .inr (mem_image_of_mem _ hr'),
      h4.union _ h3 (mem_image_of_mem _ hr) (seg h).1⟩
  -- the high end of the gate
  have top : ∀ {a b}, P = some (a, b) → (∃ T ⊆ K, x₀ ∈ T ∧ branchPoint X.branch a g₀ ∈ T ∧ IsPreconnected T) →
      ∃ T ⊆ K, x₀ ∈ T ∧ branchPoint X.branch a g₁ ∈ T ∧ IsPreconnected T := by
    intro a b hP h
    rcases G.ends a b hP with ⟨t, h0, h1⟩ | ⟨h0, h1⟩
    · rwa [tip_pt hb h1, ← tip_pt hb h0]
    · obtain ⟨a', ha'⟩ : ∃ a' : Side, a' ≠ a := by cases a; exacts [⟨.right, by simp⟩, ⟨.left, by simp⟩]
      have tp : ∀ a, Tip X.branch 0 a 1 := fun a => ⟨lt_of_le_of_lt (by simp) F.win.live, .inl (P183.no_duration_zero _ a).1.symm⟩
      rw [h1, tip_pt hb (tp a), ← tip_pt hb (tp a')]
      refine low zero_le_one fun x hx => off ⟨⟨hx.1, by linarith [hx.2, w a']⟩, .inl (by linarith [hx.2, w a'])⟩ fun b' hP' => ?_
      rw [hP] at hP'
      exact absurd (congrArg Prod.fst (Option.some.inj hP')).symm ha'
  have hne : (0:ℝ) ∈ {r | Far X.branch lo hi z P g₀ g₁ m .left r} := by
    refine off ⟨⟨le_rfl, by linarith [w .left]⟩, .inl (by linarith [w .left])⟩ fun b hP h => ?_
    have hz := F.high .left
    rw [show ht X.branch .left 0 = 0 from P183.height_zero _ _, zero_sub, abs_neg]
    exact hm.trans (hz.trans (le_abs_self _))
  refine ⟨⟨x₀, mem_iUnion.2 ⟨.left, 0, hne, z0 _⟩⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
  obtain ⟨a, r, hr, rfl⟩ := mem_iUnion.1 hy
  suffices h : ∃ T ⊆ K, x₀ ∈ T ∧ branchPoint X.branch a r ∈ T ∧ IsPreconnected T from h
  by_cases hP : ∃ b, P = some (a, b)
  swap
  · have hf : ∀ {x}, Out X.branch lo hi a x → Far X.branch lo hi z P g₀ g₁ m a x := fun h => off h fun b h' => absurd ⟨b, h'⟩ hP
    rcases hr.1.2 with g | g
    · exact low hr.1.1.1 fun x hx => hf ⟨⟨hx.1, hx.2.trans hr.1.1.2⟩, .inl (hx.2.trans g)⟩
    · exact high hr.1.1.2 fun x hx => hf ⟨⟨hr.1.1.1.trans hx.1, hx.2⟩, .inr (g.trans hx.1)⟩
  obtain ⟨b, hP⟩ := hP
  cases b
  · obtain ⟨k1, k2, k3, k4, k5, -⟩ := F.gate_left a hP
    have hmo := G.up a hP
    rcases hr.1.2 with g | g
    swap
    · refine high hr.1.1.2 fun x hx => off ⟨⟨hr.1.1.1.trans hx.1, hx.2⟩, .inr (g.trans hx.1)⟩ fun b _ h => ?_
      rw [uIcc_of_le k2.le] at h
      linarith [h.2, hx.1, w a]
    have lw : ∀ r ≤ g₁, 0 ≤ r → (r ≤ g₀ ∨ ht X.branch a r ≤ z a - m) → ∃ T ⊆ K, x₀ ∈ T ∧ branchPoint X.branch a r ∈ T ∧ IsPreconnected T := by
      intro r hr1 hr0 hrr
      refine low hr0 fun x hx => off ⟨⟨hx.1, by linarith [hx.2, w a]⟩, .inl (by linarith [hx.2])⟩ fun b _ h => ?_
      rw [uIcc_of_le k2.le] at h
      refine le_abs.2 (.inr ?_)
      rcases hrr with hrr | hrr
      · rw [show x = g₀ from le_antisymm (hx.2.trans hrr) h.1]; linarith
      · linarith [hmo h ⟨h.1.trans hx.2, hr1⟩ hx.2]
    have t1 := top hP (lw g₀ k2.le k1 (.inl le_rfl))
    rcases le_total g₁ r with h1 | h1
    · refine step (p := g₁) (q := r) (fun x hx => off ⟨⟨by linarith [hx.1], by linarith [hx.2, w a]⟩, .inl (hx.2.trans g)⟩ fun b _ h => ?_)
        ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ t1
      exact le_abs.2 (.inl (by linarith [k5 x ⟨hx.1, hx.2.trans g⟩]))
    · rcases le_total r g₀ with h2 | h2
      · exact lw r h1 hr.1.1.1 (.inl h2)
      · have h3 := hr.2 ⟨⟨_, hP⟩, by rw [uIcc_of_le k2.le]; exact ⟨h2, h1⟩⟩
        rcases le_abs.1 h3 with h3 | h3
        · refine step (p := r) (q := g₁) (fun x hx => off ⟨⟨by linarith [hx.1], by linarith [hx.2, w a]⟩, .inl (hx.2.trans k3)⟩ fun b _ h => ?_)
            ⟨h1, le_rfl⟩ ⟨le_rfl, h1⟩ t1
          exact le_abs.2 (.inl (by linarith [hmo ⟨h2, h1⟩ ⟨h2.trans hx.1, hx.2⟩ hx.1]))
        · exact lw r h1 hr.1.1.1 (.inr (by linarith))
  · obtain ⟨k1, k2, k3, k4, k5, -⟩ := F.gate_right a hP
    have hmo := G.down a hP
    rcases hr.1.2 with g | g
    · refine low hr.1.1.1 fun x hx => off ⟨⟨hx.1, hx.2.trans hr.1.1.2⟩, .inl (hx.2.trans g)⟩ fun b _ h => ?_
      rw [uIcc_of_ge k2.le] at h
      linarith [h.1, hx.2, w a]
    have lw : ∀ r, g₁ ≤ r → r ≤ en X.branch a → (g₀ ≤ r ∨ ht X.branch a r ≤ z a - m) → ∃ T ⊆ K, x₀ ∈ T ∧ branchPoint X.branch a r ∈ T ∧ IsPreconnected T := by
      intro r hr1 hr0 hrr
      refine high hr0 fun x hx => off ⟨⟨by linarith [hx.1, w a], hx.2⟩, .inr (by linarith [hx.1])⟩ fun b _ h => ?_
      rw [uIcc_of_ge k2.le] at h
      refine le_abs.2 (.inr ?_)
      rcases hrr with hrr | hrr
      · rw [show x = g₀ from le_antisymm h.2 (hrr.trans hx.1)]; linarith
      · linarith [hmo ⟨hr1, hx.1.trans h.2⟩ h hx.1]
    have t1 := top hP (lw g₀ k2.le k1 (.inl le_rfl))
    rcases le_total r g₁ with h1 | h1
    · refine step (p := r) (q := g₁) (fun x hx => off ⟨⟨by linarith [hx.1, w a], by linarith [hx.2]⟩, .inr (g.trans hx.1)⟩ fun b _ h => ?_)
        ⟨h1, le_rfl⟩ ⟨le_rfl, h1⟩ t1
      exact le_abs.2 (.inl (by linarith [k5 x ⟨g.trans hx.1, hx.2⟩]))
    · rcases le_total g₀ r with h2 | h2
      · exact lw r h1 hr.1.1.2 (.inl h2)
      · have h3 := hr.2 ⟨⟨_, hP⟩, by rw [uIcc_of_ge k2.le]; exact ⟨h1, h2⟩⟩
        rcases le_abs.1 h3 with h3 | h3
        · refine step (p := g₁) (q := r) (fun x hx => off ⟨⟨by linarith [hx.1, w a], by linarith [hx.2]⟩, .inr (k3.trans hx.1)⟩ fun b _ h => ?_)
            ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ t1
          exact le_abs.2 (.inl (by linarith [hmo ⟨hx.1, hx.2.trans h2⟩ ⟨h1, h2⟩ hx.2]))
        · exact lw r h1 hr.1.1.2 (.inr (by linarith))

theorem Field.outer_conn (hg : S48.StepGeometry X) (hR : Rims X) (hm0 : 0 < m) (hm : m ≤ 10 * Δ) :
    IsConnected (outer X t₁ t₂ lo hi z P g₀ g₁ m) := by
  refine mix_conn hg (fun j hj => ?_) hR (F.far_conn G hm0 hm)
  obtain ⟨c, a, h1, h2⟩ := F.far_rim G hm j hj
  exact ⟨c, a, h1, h2 ⟨le_rfl, P183.before_le_after _ _ _⟩⟩

end CriticalFK.P2012
