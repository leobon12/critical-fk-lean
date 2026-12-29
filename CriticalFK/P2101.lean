import CriticalFK.P2101Slot
import CriticalFK.P2098

/-! P2101: `P2012.Gap6`: the edges of the frontier which carries the seam tend to the gate near the label and to the far set. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2101
open I01 S08 S09 P579 P1491 P2012 P2013 P2098

variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {g₀ g₁ : ℝ}

/-- **Edges of the seam tend to labels**, and the distances of their labels from the label of the base converge. -/
theorem seam_mid (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) {U : Ultrafilter ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}
    (F : Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l) {R : ℕ → Set ℝ} {T : ℝ≥0}
    (hm : Mid U (fun n => drawnMain red (w n).2 (J n)) X.path l (fun n => seamState e (ρ n) (w n).2) T true)
    (hle : ∀ᶠ n in U, seamState e (ρ n) (w n).2 ≤ (drawnMain red (w n).2 (J n)).trace.steps.length)
    {q : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val} (hq : ∀ᶠ n in U, q n ∈ seam red e (ρ n) (w n).2 (J n) (R n)) :
    ∃ (a : S07.Side) (z : ℝ), 0 ≤ z ∧ z ≤ S07.sidePath X.path a T ∧
      Tendsto (fun n => h n (q n)) U (𝓝 (view (Bstate X.branch a T true z))) ∧
      ∀ ε > 0, ∀ᶠ n in U, ∃ D ∈ R n,
        (a = sideOf e.half.coordinate ∧ abs (D / (drawnMain red (w n).2 (J n)).trace.perimeter - abs (z - mid τ s X a)) < ε) ∨
        (a ≠ sideOf e.half.coordinate ∧ mid τ s X (sideOf e.half.coordinate) + z - ε < D / (drawnMain red (w n).2 (J n)).trace.perimeter) := by
  set i := e.half.coordinate
  have h1 : ∀ n, ∃ (k : ℕ) (L : ℤ), q n ∈ seam red e (ρ n) (w n).2 (J n) (R n) →
      1 ≤ k ∧ k < ((drawnMain red (w n).2 (J n)).state (seamState e (ρ n) (w n).2)).filling.1 ∧
        (L = (drawnMain red (w n).2 (J n)).trace.height (seamState e (ρ n) (w n).2) - k ∨
          L = (drawnMain red (w n).2 (J n)).trace.height (seamState e (ρ n) (w n).2) - k + 1) ∧
        |((L - (drawnMain red (w n).2 (J n)).trace.label (w n).2.base i : ℤ) : ℝ)| ∈ R n ∧
        q n ∈ ((drawnMain red (w n).2 (J n)).state (seamState e (ρ n) (w n).2)).slotTrace k := fun n => by
    by_cases h2 : q n ∈ seam red e (ρ n) (w n).2 (J n) (R n)
    · obtain ⟨k, ⟨k1, k2, hk⟩, h3⟩ := mem_iUnion₂.1 h2
      rcases hk with hk | hk
      · exact ⟨k, _, fun _ => ⟨k1, k2, .inl rfl, hk, h3⟩⟩
      · exact ⟨k, _, fun _ => ⟨k1, k2, .inr rfl, hk, h3⟩⟩
    · exact ⟨0, 0, fun h3 => (h2 h3).elim⟩
  choose k L hk using h1
  have hk' := hq.mono fun n hn => hk n hn
  obtain ⟨a, z, z0, z1, h2, h3⟩ := F.slot_mid hm hle (hk'.mono fun n hn => ⟨hn.2.1, hn.2.2.2.2⟩)
  refine ⟨continuumSide a, z, z0, z1, h2, fun ε hε => ?_⟩
  have g0 : Tendsto (fun n => (2:ℝ) / ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)) U (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds F.lim
  have g1 := base_side S F C (bs i)
  rw [cont_bs] at g1
  rw [Metric.tendsto_nhds] at g0 g1
  filter_upwards [h3 (ε/4) (by linarith), hk', F.lens, g0 (ε/4) (by linarith), g1 (ε/4) (by linarith)] with n f1 f2 f3 f4 f5
  obtain ⟨c, -, c2, -, c4, c5⟩ := f1
  obtain ⟨c', -, d2, d3, -, d5⟩ := f3 (w n).2.base ((Nat.le_add_right _ _).trans (last_le S n).le)
  have hP := F.pos n
  rw [d5, Real.dist_eq] at f5
  rw [Real.dist_eq, sub_zero] at f4
  refine ⟨_, f2.2.2.2.1, ?_⟩
  set P : ℝ := ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)
  set H := (occOf c (k n)).height
  set B := (drawnMain red (w n).2 (J n)).trace.label (w n).2.base i
  have hside : a = bs i ↔ continuumSide a = sideOf i := by
    rw [← cont_bs]
    constructor
    · rintro rfl; rfl
    · intro g; revert g; cases a <;> cases bs i <;> simp [continuumSide]
  have f4 := (abs_lt.1 f4).2
  rcases slot_label (drawnMain red (w n).2 (J n)) i c2 d2 d3 f2.1 f2.2.2.1 with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
  · left
    rw [c4] at k1
    refine ⟨hside.1 k1, ?_⟩
    rw [hside.1 k1]
    have k2 : |((L n - B : ℤ) : ℝ)| ≤ |(H : ℝ) - c'.get (bs i)| + 2 := by exact_mod_cast k2
    have k3 : |(H : ℝ) - c'.get (bs i)| ≤ |((L n - B : ℤ) : ℝ)| + 2 := by exact_mod_cast k3
    have e1 : |(H : ℝ) - c'.get (bs i)| / P = |(H : ℝ) / P - c'.get (bs i) / P| := by
      rw [← sub_div, abs_div, abs_of_pos hP]
    have r2 := div_le_div_of_nonneg_right k2 hP.le
    have r3 := div_le_div_of_nonneg_right k3 hP.le
    rw [add_div, e1] at r2 r3
    have r4 : |((H : ℝ) / P - c'.get (bs i) / P) - (z - mid τ s X (sideOf i))| < ε/2 := by
      rw [abs_lt] at c5 f5 ⊢
      constructor <;> linarith [c5.1, c5.2, f5.1, f5.2]
    have r5 := (abs_abs_sub_abs_le _ _).trans_lt r4
    rw [abs_lt] at r5 ⊢
    constructor <;> linarith [r5.1, r5.2]
  · right
    rw [c4] at k1
    refine ⟨fun g => k1 (hside.2 g), ?_⟩
    have k2 : (c'.get (bs i) : ℝ) + H ≤ |((L n - B : ℤ) : ℝ)| := by exact_mod_cast k2
    have r2 := div_le_div_of_nonneg_right k2 hP.le
    rw [add_div] at r2
    linarith [(abs_lt.1 c5).1, (abs_lt.1 f5).1]

/-- The state of the seam: its time, its heights, and the end of the gate. -/
theorem seam_state (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁)
    (hk : e.kind = .initialWall ∨ e.kind = .positive) :
    half e = some (sideOf e.half.coordinate, false) ∧
    ∃ T : ℝ≥0, (T : ℝ≥0∞) < X.path.1 ∧ aft X.branch (sideOf e.half.coordinate) T = g₁ ∧ (∀ a, aft X.branch a T ≤ low e τ s X a) ∧
      (∀ᶠ n in atTop, seamState e (ρ n) (w n).2 ≤ (drawnMain red (w n).2 (J n)).trace.steps.length) ∧
      ∀ (U : Ultrafilter ℕ) (l : ℕ → ℝ≥0 ≃o ℝ≥0),
        Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l →
        Mid U (fun n => drawnMain red (w n).2 (J n)) X.path l (fun n => seamState e (ρ n) (w n).2) T true := by
  have hf : e.half.forward = false := S.valid.2.2.2.2.1 hk.symm
  have hP : half e = some (sideOf e.half.coordinate, false) := by
    unfold half
    rw [ite_eq_right (by rcases hk with hk | hk <;> rw [hk] <;> decide), hf]
  have hb := S.traced.geometry.2.2.1
  refine ⟨hP, ?_⟩
  by_cases hw : e.kind = .initialWall
  · have h0 : ∀ n, seamState e (ρ n) (w n).2 = 0 := fun n => ite_eq_left hw
    have h1 : ∀ a, aft X.branch a 0 = 1 := fun a => (P183.no_duration_zero _ a).2
    simp only [h0]
    refine ⟨0, by rw [ENNReal.coe_zero]; exact hb.1.1, by rw [h1, (D.wall hw).2], fun a => ?_, .of_forall fun n => Nat.zero_le _, fun U l F => F.mid_zero⟩
    rw [h1]; exact (C.win.bounds hb a).1
  · have hp := hk.resolve_left hw
    obtain ⟨j, c, hc, hσ, u1, -⟩ := D.used (by simp [PassageCase.hasHelper, hp])
    obtain ⟨e0, e1⟩ := u1 hf
    have h0 : ∀ n, seamState e (ρ n) (w n).2 = σ j n + 1 := fun n => by
      unfold seamState; rw [ite_eq_right hw, hσ n]
    obtain ⟨-, k2, k3, -⟩ := D.past _ hP
    have ht : c.time < T₁ e τ s := by
      by_contra hcon
      have h1 : low e τ s X (sideOf e.half.coordinate) ≤ bef X.branch (sideOf e.half.coordinate) c.time := by
        rcases (not_lt.1 hcon).lt_or_eq with g | g
        · exact (P183.before_le_after _ _ _).trans (P183.after_lt_before _ _ g).le
        · rw [← g]; exact le_rfl
      rw [← e0] at h1; linarith
    simp only [h0]
    refine ⟨c.time, hc.2.jump.2.1, e1.symm, fun a => (P183.after_lt_before _ a ht).le, ?_, fun U l F => ?_⟩
    · filter_upwards [S.traced.jump j c hc.1 1 one_pos] with n hn using hn.1
    · rw [← cont_bs] at hc
      exact after_jump F hc

/-- A label of a state is a position before it; nothing is lower between. -/
theorem label_pos (hb : LabelInput X.branch) {a : S07.Side} {T : ℝ≥0} (hT : (T : ℝ≥0∞) < X.path.1) {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ S07.sidePath X.path a T) :
    ∃ r, 0 ≤ r ∧ r ≤ aft X.branch a T ∧ ht X.branch a r = z ∧ (∀ x ∈ Icc r (aft X.branch a T), z ≤ ht X.branch a x) ∧
      Bstate X.branch a T true z = branchPoint X.branch a r := by
  have h1 := P183.coordinate_mem hb a true hT
  have h2 := P183.height_state hb a true hT (by simp)
  obtain ⟨r, hr⟩ := P183.choices_nonempty hb a (zero_le_one.trans h1.1) h1.2.le z0 (z1.trans h2.ge)
  exact ⟨r, hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2, (P183.point_eq_B hb a hr).symm⟩

theorem ratio (_ : Stage red d e ρ w J h τ s X view σ) {U : Ultrafilter ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}
    (F : Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l) (κ : ℝ) :
    Tendsto (fun n => κ * unitPerimeter (ρ n) / ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)) U (𝓝 (κ / s)) := by
  have h1 := F.unit_ratio.const_mul κ
  rw [mul_one_div] at h1
  exact h1.congr fun n => by rw [mul_div_assoc]

/-- The seam lies in the whole disk. -/
theorem seam_sub (S : Stage red d e ρ w J h τ s X view σ) {n : ℕ} (hn : seamState e (ρ n) (w n).2 ≤ (drawnMain red (w n).2 (J n)).trace.steps.length)
    (R : Set ℝ) : seam red e (ρ n) (w n).2 (J n) R ⊆ (Coloured.interiorAt red (J n)).cell := by
  rw [← P1491.state_zero (y := (w n).2)]
  exact iUnion₂_subset fun i _ => (P1487.slotTrace_cell _ i).trans ((drew S n).nest (Nat.zero_le _) hn)

section Both
variable (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁)
  (hk : e.kind = .initialWall ∨ e.kind = .positive)
include S C D hk

theorem seam_near : Tends (fun n => seam red e (ρ n) (w n).2 (J n) {x | x ≤ (e.regime.v : ℝ) * unitPerimeter (ρ n)}) h
    (view '' arcSet e τ s X g₀ g₁ (4 * vv e s)) := by
  have hb := S.traced.geometry.2.2.1
  obtain ⟨v0, vD⟩ := S.nums
  obtain ⟨hP, T, hT, t1, t2, t3, t4⟩ := seam_state S C D hk
  have := points S
  refine tends_of fun U hU q hq => ?_
  obtain ⟨l, F⟩ := flow S hU
  obtain ⟨a, z, z0, z1, h1, h2⟩ := seam_mid S C F (t4 U l F) (hU t3) hq
  obtain ⟨r, r0, r1, r2, r3, r4⟩ := label_pos hb hT z0 z1
  have lim := ratio S F (e.regime.v : ℝ)
  have hz : a = sideOf e.half.coordinate ∧ |z - mid τ s X a| ≤ vv e s := by
    have key : ∀ ε > 0, (a = sideOf e.half.coordinate ∧ |z - mid τ s X a| ≤ vv e s + ε) ∨ mid τ s X (sideOf e.half.coordinate) ≤ vv e s + ε := fun ε hε => by
      obtain ⟨n, ⟨x, hx, h3⟩, h4⟩ := ((h2 (ε/2) (by linarith)).and (lim.eventually_lt_const (show (e.regime.v : ℝ) / s < vv e s + ε/2 by unfold vv; linarith))).exists
      have h5 := (div_le_div_of_nonneg_right hx (F.pos n).le).trans_lt h4
      rcases h3 with ⟨h3, h6⟩ | ⟨-, h6⟩
      · exact .inl ⟨h3, by linarith [(abs_lt.1 h6).1]⟩
      · exact .inr (by linarith)
    have hh := mid_high S C (sideOf e.half.coordinate)
    have key' : ∀ ε > 0, ε ≤ vv e s → a = sideOf e.half.coordinate ∧ |z - mid τ s X a| ≤ vv e s + ε := fun ε hε hε' =>
      (key ε hε).resolve_right (by linarith)
    refine ⟨(key' _ v0 le_rfl).1, le_of_forall_pos_le_add fun ε hε => ?_⟩
    exact (key' (min ε (vv e s)) (lt_min hε v0) (min_le_right _ _)).2.trans (by linarith [min_le_left ε (vv e s)])
  obtain ⟨rfl, hz⟩ := hz
  obtain ⟨-, k2, -, k4, -⟩ := D.past _ hP
  rw [t1] at r1 r3
  have hr : g₀ ≤ r := by
    by_contra hc
    have h3 := r3 g₀ ⟨(not_le.1 hc).le, k2.le⟩
    linarith [(abs_le.1 hz).1]
  have h3 := P183.coordinate_mem hb (sideOf e.half.coordinate) true hT
  refine ⟨_, mem_image_of_mem _ (mem_iUnion.2 ⟨sideOf e.half.coordinate, r, ⟨⟨r0, ?_⟩, ⟨⟨_, hP⟩, ?_⟩, ?_⟩, r4.symm⟩), h1⟩
  · exact (r1.trans t1.ge).trans h3.2.le
  · rw [uIcc_of_le k2.le]; exact ⟨hr, r1⟩
  · rw [r2]; linarith

theorem seam_far : Tends (fun n => seam red e (ρ n) (w n).2 (J n) {x | (e.regime.D : ℝ) * unitPerimeter (ρ n) ≤ x}) h
    (view '' farSet e τ s X g₀ g₁ (DD e s - vv e s)) := by
  have hb := S.traced.geometry.2.2.1
  obtain ⟨v0, vD⟩ := S.nums
  obtain ⟨hP, T, hT, t1, t2, t3, t4⟩ := seam_state S C D hk
  have := points S
  refine tends_of fun U hU q hq => ?_
  obtain ⟨l, F⟩ := flow S hU
  obtain ⟨a, z, z0, z1, h1, h2⟩ := seam_mid S C F (t4 U l F) (hU t3) hq
  obtain ⟨r, r0, r1, r2, r3, r4⟩ := label_pos hb hT z0 z1
  have lim := ratio S F (e.regime.D : ℝ)
  have h3 := P183.coordinate_mem hb a true hT
  refine ⟨_, mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨a, r, ⟨⟨⟨r0, r1.trans h3.2.le⟩, .inl (r1.trans (t2 a))⟩, ?_⟩, r4.symm⟩)), h1⟩
  rintro ⟨⟨b, hb'⟩, -⟩
  rw [hP] at hb'
  obtain rfl : sideOf e.half.coordinate = a := (Prod.mk.inj (Option.some.inj hb')).1
  rw [r2]
  obtain ⟨n, ⟨x, hx, h4⟩, h5⟩ := ((h2 (vv e s/2) (by linarith)).and (lim.eventually_const_lt (show DD e s - vv e s/2 < (e.regime.D : ℝ) / s by unfold DD; linarith))).exists
  have h6 := h5.trans_le (div_le_div_of_nonneg_right hx (F.pos n).le)
  rcases h4 with ⟨-, h4⟩ | ⟨h4, -⟩
  · linarith [(abs_lt.1 h4).2]
  · exact absurd rfl h4

end Both

/-- **`P2012.Gap6`: the seam on the frontier.** -/
theorem Gap6_of : CriticalFK.P2012.Gap6 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ S C D hk => by
  have hs := (seam_state S C D hk).2.choose_spec.2.2.2.1
  exact ⟨tends_closure (seam_near S C D hk) (fun n => (S.chart n).cont) (fun n => P1491.cell_closed _) (hs.mono fun n hn => seam_sub S hn _),
    tends_closure (seam_far S C D hk) (fun n => (S.chart n).cont) (fun n => P1491.cell_closed _) (hs.mono fun n hn => seam_sub S hn _)⟩

end CriticalFK.P2101
#print axioms CriticalFK.P2101.Gap6_of
