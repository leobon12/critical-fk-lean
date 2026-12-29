import CriticalFK.P2012Plan
import CriticalFK.P2012Read
import CriticalFK.P2013Tends
import CriticalFK.P1315Flags

/-! P2099: the far pieces of the main exploration (`P2012.Gap4`). First the limit: which positions and pieces are far; then the pieces along an ultrafilter. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2099
open I01 P579 P1491 P2012

/-! ### The rim of a cell -/

/-- A point of the cell which is a limit of points outside lies on a boundary slot. -/
theorem rim_slot {n : ℕ+} {M : ST1.Decorated n} {E : EmbeddedDisk M} (hE : P506.DiskGeometry E) (hp : 0 < E.filling.1) {x : ST1.FlagSphere M.1.val}
    (hx : x ∈ closure (E.cell)ᶜ ∩ E.cell) : ∃ k < E.filling.1, x ∈ E.slotTrace k := by
  have hC : IsClosed (⋃ t ∈ {t : ST1.Flag n | ¬ P874.Has E t}, range (ST1.flagInclusion M.1.val t)) :=
    (Set.toFinite _).isClosed_biUnion fun t _ => P1491.range_closed t
  have h1 : (E.cell)ᶜ ⊆ ⋃ t ∈ {t : ST1.Flag n | ¬ P874.Has E t}, range (ST1.flagInclusion M.1.val t) := by
    intro y hy
    obtain ⟨t, p, rfl⟩ := P1315.exists_flag y
    refine mem_iUnion₂.2 ⟨t, fun ht => hy ?_, p, rfl⟩
    exact P1487.flag_cell (((P1487.good hE).flags_iff t).2 ht) ⟨p, rfl⟩
  obtain ⟨t, ht, h2⟩ := mem_iUnion₂.1 (closure_minimal h1 hC hx.1)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (P1487.rim_of_flag hE ht ⟨h2, hx.2⟩)
  refine ⟨i % E.filling.1, Nat.mod_lt _ hp, ?_⟩
  unfold EmbeddedDisk.slotTrace at hi ⊢
  rwa [P160.boundary_mod]

/-! ### Far positions -/

/-- The number of a jump is determined by its time and its side. -/
theorem uniq {X : S48.StepData} (hg : S48.StepGeometry X) {j j' : ℕ} {c c' : S05.PinchDisk S05.D} {a : S07.Side} (h : Pc X j c a) (h' : Pc X j' c' a)
    (ht : c.time = c'.time) : j = j' := by
  obtain ⟨b, h1, h2⟩ := P2013.isJ_of hg h.1
  obtain ⟨b', h1', h2'⟩ := P2013.isJ_of hg h'.1
  obtain rfl : b = a := P2013.toBool_inj (h2.side.trans h.2.side.symm)
  obtain rfl : b' = b := P2013.toBool_inj (h2'.side.trans h'.2.side.symm)
  rw [← ht] at h1'
  exact (P142.isJumpEnumeration.2 _).2 j j' _ h1 h1'

theorem tip_time {β : S07.CriticalBranch} {a : S07.Side} {t t' : ℝ≥0} {p : ℝ} (h : Tip β t a p) (h' : Tip β t' a p) : t = t' := by
  have key : ∀ {t}, Tip β t a p → S07.contourTime (S07.branchPath β) a p = t := fun {t} h => by
    have := P183.before_le_after (S07.branchPath β) a t
    refine P183.time_eq _ a ?_ ?_ <;> rcases h.2 with rfl | rfl <;> first | exact le_rfl | exact this
  exact (key h).symm.trans (key h')

section Field
variable {X : S48.StepData} {t₁ t₂ s₁ s₂ : ℝ≥0} {lo hi n₁ n₂ z : S07.Side → ℝ} {k Δ : ℝ} {P : Option (S07.Side × Bool)} {g₀ g₁ m : ℝ}
  (F : Field X.branch t₁ t₂ s₁ s₂ lo hi n₁ n₂ z k Δ P g₀ g₁)
include F

theorem far_tip (hm : m ≤ 10 * Δ) {t : ℝ≥0} {a : S07.Side} {p : ℝ} (hp : Tip X.branch t a p) (ht : t ≤ t₁ ∨ t₂ ≤ t) :
    Far X.branch lo hi z P g₀ g₁ m a p := by
  have h1 := tip_mem F.lab hp
  refine ⟨⟨⟨by linarith, h1.2.le⟩, ?_⟩, fun hG => ?_⟩
  · by_contra hc
    rw [not_or, not_le, not_le] at hc
    have h2 := (F.win.tip F.lab hp).1 hc
    rcases ht with h | h
    exacts [absurd h2.1 (not_lt.2 h), absurd h2.2 (not_lt.2 h)]
  · by_contra hc
    exact F.no_tip hp hG le_rfl ((not_le.1 hc).trans_le hm)

theorem far_end (hm : m ≤ 10 * Δ) (a : S07.Side) : Far X.branch lo hi z P g₀ g₁ m a (en X.branch a) := by
  have h1 := F.win.bounds F.lab a
  refine ⟨⟨⟨by linarith, le_rfl⟩, .inr h1.2.2⟩, fun _ => ?_⟩
  rw [show ht X.branch a (en X.branch a) = 0 from P183.height_end F.lab.1 a, zero_sub, abs_neg]
  exact hm.trans ((F.high a).trans (le_abs_self _))
end Field

section Stage
variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {g₀ g₁ : ℝ}

theorem half_eq (hh : e.hasHelper = true) : half e = some (sideOf e.half.coordinate, e.half.forward) := by
  have h0 : e.kind ≠ .none := fun h0 => by simp [PassageCase.hasHelper, h0] at hh
  unfold half; rw [ite_eq_right h0]

theorem kind_cases (he : e.Valid d) {a : S07.Side} {b : Bool} (hP : half e = some (a, b)) : e.kind = .initialWall ∨ e.hasHelper = true := by
  have h1 : e.kind ≠ .survivor := he.2.2.1
  cases hk : e.kind <;> simp_all [half, PassageCase.hasHelper]

/-- The disk in use: its two tips are the ends of the gate, its time is outside of the window. -/
theorem used_facts (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) (hh : e.hasHelper = true) :
    ∃ j c, Pc X j c (sideOf e.half.coordinate) ∧ (∀ n, σ j n = ((w n).2.aperture e (ρ n)).step) ∧
      Tip X.branch c.time (sideOf e.half.coordinate) g₀ ∧ (c.time ≤ T₁ e τ s ∨ T₂ e τ s ≤ c.time) := by
  obtain ⟨j, c, hc, hσ, u1, u2⟩ := D.used hh
  have hl := hc.2.jump.2.1
  have hk := half_eq hh
  have hb := S.traced.geometry.2.2.1
  have key : ∀ {g}, Tip X.branch c.time (sideOf e.half.coordinate) g → (g ≤ low e τ s X (sideOf e.half.coordinate) ∨ high e τ s X (sideOf e.half.coordinate) ≤ g) →
      c.time ≤ T₁ e τ s ∨ T₂ e τ s ≤ c.time := fun {g} hg h1 => by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    have h2 := (C.win.tip hb hg).2 hc
    rcases h1 with h | h
    exacts [absurd h2.1 (not_lt.2 h), absurd h2.2 (not_lt.2 h)]
  cases hf : e.half.forward
  · obtain ⟨e0, e1⟩ := u1 hf
    obtain ⟨-, -, k3, -⟩ := D.past _ (hf ▸ hk)
    exact ⟨j, c, hc, hσ, ⟨hl, .inl e0⟩, key ⟨hl, .inr e1⟩ (.inl k3)⟩
  · obtain ⟨e1, e0⟩ := u2 hf
    obtain ⟨-, -, k3, -⟩ := D.future _ (hf ▸ hk)
    exact ⟨j, c, hc, hσ, ⟨hl, .inr e0⟩, key ⟨hl, .inl e1⟩ (.inr k3)⟩

/-- Pieces with another number are not in use. -/
theorem not_used (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) {j n : ℕ}
    (hj : e.hasHelper = true → σ j n ≠ ((w n).2.aperture e (ρ n)).step) : ¬ InUse X (half e) g₀ j := by
  rintro ⟨c, a, b, hc, hP, ht⟩
  rcases kind_cases S.valid hP with hk | hh
  · have := (tip_mem S.traced.geometry.2.2.1 ht).1
    rw [(D.wall hk).1] at this; linarith
  · obtain ⟨j', c', hc', hσ, ht', -⟩ := used_facts S C D hh
    rw [half_eq hh] at hP
    simp only [Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨rfl, -⟩ := hP
    obtain rfl := uniq S.traced.geometry hc hc' (tip_time ht ht')
    exact hj hh (hσ n)

/-- The old rim is far, except for an initial wall. -/
theorem far_rim (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) {m : ℝ} (hm : m ≤ 10 * DD e s)
    (hk : e.kind ≠ .initialWall) {a : S07.Side} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Far X.branch (low e τ s X) (high e τ s X) (mid τ s X) (half e) g₀ g₁ m a r := by
  have F := S.field C D
  have h2 := F.win.bounds F.lab a
  refine ⟨⟨⟨h0, by linarith⟩, .inl (h1.trans h2.1)⟩, fun hG => ?_⟩
  obtain ⟨e0, -⟩ := F.ends hG.1
  obtain ⟨⟨b, hP⟩, hr⟩ := hG
  have hh := (kind_cases S.valid hP).resolve_left hk
  obtain ⟨j, c, -, -, ht, -⟩ := used_facts S C D hh
  have hP' := hP
  rw [half_eq hh] at hP'
  simp only [Option.some.injEq, Prod.mk.injEq] at hP'
  have h3 := (tip_mem F.lab ht).1
  cases b
  · obtain ⟨-, k2, -⟩ := D.past a hP
    rw [uIcc_of_le k2.le] at hr
    obtain rfl : r = g₀ := le_antisymm (h1.trans h3) hr.1
    exact hm.trans e0
  · obtain ⟨-, k2, k3, -⟩ := D.future a hP
    rw [uIcc_of_ge k2.le] at hr
    linarith [hr.1, h2.1, h2.2.1]

/-! ### Along an ultrafilter -/

theorem Stage.rec (S : Stage red d e ρ w J h τ s X view σ) (n : ℕ) : Rec e (ρ n) (unitPerimeter (ρ n)) (w n).2 := rec_of S.valid (S.tested n)

theorem Stage.one (S : Stage red d e ρ w J h τ s X view σ) (n : ℕ) : 1 < (drawnMain red (w n).2 (J n)).trace.perimeter :=
  one_of (y := (w n).2) fun h0 => by
    have := (Stage.rec S n).cut.2
    rw [h0] at this; simp at this

theorem Stage.drew (S : Stage red d e ρ w J h τ s X view σ) (n : ℕ) : P2013.Drew (drawnMain red (w n).2 (J n)) := P2013.drew_main (S.joined n)

theorem Stage.flow (S : Stage red d e ρ w J h τ s X view σ) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ l, P2013.Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l :=
  P2013.exists_flow S.traced hU S.clock (fun n => by exact_mod_cast Stage.one S n)
    (S.traced.target.mono fun n hn => ⟨hn.1, hn.2, steps_lengths _ (w n).2.main (w n).2.target (w n).2.coins hn.1 hn.2⟩)
    fun n u hu => (Stage.drew S n).fill hu

variable {U : Ultrafilter ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

/-- The two outer cuts tend to `T₁` and `T₂`. -/
theorem cuts (S : Stage red d e ρ w J h τ s X view σ) (F : P2013.Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l) :
    Tendsto (fun n => (((w n).2.base - outerCut e (ρ n) false : ℕ) : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 (T₁ e τ s : ℝ)) ∧
    Tendsto (fun n => (((w n).2.base + outerCut e (ρ n) true : ℕ) : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 (T₂ e τ s : ℝ)) := by
  have hs := S.traced.size_pos
  obtain ⟨q0, q1, -⟩ := S.valid.1
  obtain ⟨q2, q3⟩ := lt_min_iff.1 q1
  have hτ : 0 < τ := by
    have h1 := (Stage.rec S 0).cut.1
    rw [S.base] at h1
    have h2 : (0:ℝ) < τ * ρ 0 := Nat.pos_of_floor_pos (Nat.zero_lt_of_lt h1)
    exact_mod_cast pos_of_mul_pos_left h2 (Stage.rec S 0).hr.le
  have c0 := F.cut_ratio S.clock hτ
  have c1 := F.cut_ratio S.clock (q0.trans q2)
  have c2 := F.cut_ratio S.clock (q0.trans q3)
  have val : ∀ {q : ℚ}, 0 < q → (P2013.cutTime s q : ℝ) = (q : ℝ) / s := fun hq =>
    Real.coe_toNNReal _ (div_nonneg (by exact_mod_cast hq.le) hs.le)
  rw [val hτ] at c0
  rw [val (q0.trans q2)] at c1
  rw [val (q0.trans q3)] at c2
  constructor
  · have h1 := c0.sub c1
    have h2 : Tendsto (fun n => (((w n).2.base - outerCut e (ρ n) false : ℕ) : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U
        (𝓝 ((τ : ℝ) / s - (e.regime.outerBefore : ℝ) / s)) := by
      refine h1.congr fun n => ?_
      rw [Nat.cast_sub (Stage.rec S n).cut.1.le, sub_div, S.base]; rfl
    have h3 : 0 ≤ (τ : ℝ) / s - (e.regime.outerBefore : ℝ) / s :=
      ge_of_tendsto h2 (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (P165.time_pos (F.one n)).le)
    have h4 : (T₁ e τ s : ℝ) = (τ : ℝ) / s - (e.regime.outerBefore : ℝ) / s := by
      unfold T₁ at'
      rw [Real.coe_toNNReal'] ; push_cast; rw [sub_div]; exact max_eq_left h3
    rw [h4]; exact h2
  · have h4 : (T₂ e τ s : ℝ) = (τ : ℝ) / s + (e.regime.outerAfter : ℝ) / s := by
      have h5 : (0:ℝ) < τ := by exact_mod_cast hτ
      have h6 : (0:ℝ) < e.regime.outerAfter := by exact_mod_cast q0.trans q3
      unfold T₂ at'
      rw [Real.coe_toNNReal'] ; push_cast; rw [add_div]; exact max_eq_left (by positivity)
    rw [h4]
    refine (c0.add c2).congr fun n => ?_
    push_cast; rw [add_div, S.base]; rfl

/-- Numbers of steps outside of the outer cuts. -/
def Outside (U : Ultrafilter ℕ) (e : PassageCase) (ρ : ℕ → ℝ) (w : ℕ → PalmSample × TargetedSample) (u : ℕ → ℕ) : Prop :=
  (∀ᶠ n in U, u n ≤ (w n).2.base - outerCut e (ρ n) false) ∨ ∀ᶠ n in U, (w n).2.base + outerCut e (ρ n) true ≤ u n

theorem outside_time (S : Stage red d e ρ w J h τ s X view σ) (F : P2013.Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l)
    {u : ℕ → ℕ} (hu : Outside U e ρ w u) {t : ℝ≥0}
    (ht : Tendsto (fun n => (u n : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 (t : ℝ))) : t ≤ T₁ e τ s ∨ T₂ e τ s ≤ t := by
  obtain ⟨c1, c2⟩ := cuts S F
  rcases hu with hu | hu
  · refine .inl (NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto ht c1 ?_))
    filter_upwards [hu] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (P165.time_pos (F.one n)).le
  · refine .inr (NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto c2 ht ?_))
    filter_upwards [hu] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (P165.time_pos (F.one n)).le

end Stage
end CriticalFK.P2099
