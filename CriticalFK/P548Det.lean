import CriticalFK.P548Upper
import CriticalFK.P897
import CriticalFK.P369Intrinsic

/-! P548: the lower comparison in a large chart gives the profiles of the tests inside a small one. The edge mesh is
used only for walks in the small chart. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

/-- Only the walks which are drawn inside the window O. -/
def detIn (s : Stages) (T : ℕ → ℝ) (Q : WalkChart) (O : Set ℂ) : S17.PassageData Unit Q.1 (fun _ => WalkCode) :=
  { det s T Q with available := fun _ j w => walkAvailable (s j).2 w Q ∧ range (walkDraw (s j).2 w Q) ⊆ {z | z.1 ∈ O} }

theorem detIn_ordered (s : Stages) (T : ℕ → ℝ) (Q : WalkChart) (O : Set ℂ) :
    S17.OrderedWalkLaws (detIn s T Q O) := by
  refine ⟨fun _ j w ⟨hw, hO⟩ => ?_, fun _ j w ⟨hw, hO⟩ => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := P896.Gap1_of _ (s j).2 Q w hw
    obtain ⟨r1, r2, r3, r4, r5⟩ := P897.Gap2_of _ (s j).2 Q w hw
    refine ⟨h1, h2, fun a b hab hb => ?_, ⟨r1, r5.subset.trans hO⟩, r2, r3, r4, r5⟩
    obtain ⟨p1, p2, p3, p4, p5⟩ := h3 a b hab hb
    exact ⟨⟨p1, p5.trans hO⟩, p2, p3, p4, p5⟩
  · exact (P896.Gap1_of _ (s j).2 Q w hw).2.2.2

theorem detIn_lower {s : Stages} {T : ℕ → ℝ} {Q : WalkChart} {O : Set ℂ} {d : P02.Distance Q.1} {c : ℝ≥0}
    (h : S17.LowerAt (det s T Q) d c ()) : S17.LowerAt (detIn s T Q O) d c () :=
  fun r w K x y hp B hB => h r w K x y
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun n => (hp.2.2.2.2.1 n).1, hp.2.2.2.2.2⟩ B hB

/-- In a bounded window short on the sphere is short in the plane. -/
theorem exists_flat {O : Set ℂ} (hO : IsCompact (closure O)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ O, ∀ y ∈ O, dist (pt x : ST1.Sphere) (pt y) ≤ δ → dist x y ≤ ε := by
  have he : IsOpenEmbedding (fun z : ℂ => (pt z : ST1.Sphere)) := OnePoint.isOpenEmbedding_coe
  have hK := hO.image he.continuous
  let g : ST1.Sphere → ℂ := Function.invFun fun z : ℂ => (pt z : ST1.Sphere)
  have hg : ∀ z, g (pt z) = z := Function.leftInverse_invFun he.injective
  have hc : ContinuousOn g ((fun z : ℂ => (pt z : ST1.Sphere)) '' closure O) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hg]
    change Tendsto g (𝓝 (pt z)) _
    rw [← he.map_nhds_eq, tendsto_map'_iff]
    exact tendsto_id.congr fun z => (hg z).symm
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ / 2, by positivity, fun x hx y hy hd => ?_⟩
  have := h _ ⟨x, subset_closure hx, rfl⟩ _ ⟨y, subset_closure hy, rfl⟩ (by linarith)
  rw [hg, hg] at this
  exact this.le

theorem detIn_mesh {s : Stages} (hs : FineWalks s) (T : ℕ → ℝ) (Q : WalkChart) {O : Set ℂ}
    (hO : IsCompact (closure O)) : S17.VanishingEdgeMesh (detIn s T Q O) () := by
  intro ε hε
  obtain ⟨δ, hδ, hflat⟩ := exists_flat hO hε
  filter_upwards [hs δ hδ] with j hj w ⟨hw, hwO⟩ a ha t t'
  have ha : a < w.steps.length := ha
  have hab : a ≤ a + 1 := Nat.le_succ a
  have key : ∀ t : unitInterval, walkDraw (s j).2 (w.part a (a + 1)) Q t = walkDraw (s j).2 w Q (P896.cutTime w a (a + 1) t) :=
    P896.walkDraw_part hw hab ha
  have hL : (0 : ℝ) < w.steps.length := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  have hI : ∀ t, (P896.cutTime w a (a + 1) t : ℝ) ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length) := fun t => by
    rw [P896.cutTime_coe w hab ha]
    have h1 := t.2.1
    have h2 := t.2.2
    push_cast
    constructor <;> refine div_le_div_of_nonneg_right ?_ hL.le <;> linarith
  change dist (walkDraw (s j).2 (w.part a (a + 1)) Q t) (walkDraw (s j).2 (w.part a (a + 1)) Q t') ≤ ε
  rw [key, key]
  refine hflat _ (hwO ⟨_, rfl⟩) _ (hwO ⟨_, rfl⟩) ?_
  have := hj w hw.1 a ha _ (hI t) _ (hI t')
  rwa [walk_eq hw (P896.cutTime w a (a + 1) t).2, walk_eq hw (P896.cutTime w a (a + 1) t').2] at this

/-- The walk between two visits, cut at vertices close to the visits. -/
theorem cut_two {k : ℕ} {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {σ : ℝ} (hσ : 0 ≤ σ)
    (hm : ∀ a < w.steps.length, ∀ t ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
      ∀ t' ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
      dist (walkPoint x w t) (walkPoint x w t') ≤ σ)
    {v v' : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) (h : v < v') :
    ∃ a b, a ≤ b ∧ b ≤ w.steps.length ∧ dist (walkPoint x w (P896.cutTime w a b 0)) (walkPoint x w v) ≤ σ ∧
      dist (walkPoint x w (P896.cutTime w a b 1)) (walkPoint x w v') ≤ σ := by
  set L := w.steps.length with hL
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · have hc : ∀ t t', walkPoint x w t = walkPoint x w t' := fun t t' => by
      rw [P502.walkPoint_eq, P502.walkPoint_eq, P896.liftWalk_empty _ w hL0, P896.liftWalk_empty _ w hL0]
    exact ⟨0, 0, le_rfl, Nat.zero_le _, by rw [hc _ v, dist_self]; exact hσ, by rw [hc _ v', dist_self]; exact hσ⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have ha1 : (⌊v * L⌋₊ : ℝ) ≤ v * L := Nat.floor_le (mul_nonneg hv.1 hL'.le)
  have ha2 : v * L < ⌊v * L⌋₊ + 1 := Nat.lt_floor_add_one _
  have hb1 : v' * L ≤ ⌈v' * L⌉₊ := Nat.le_ceil _
  have hvL : v * L < v' * L := mul_lt_mul_of_pos_right h hL'
  have hbL : ⌈v' * L⌉₊ ≤ L := Nat.ceil_le.2 (by nlinarith [hv'.2])
  have hab : ⌊v * L⌋₊ < ⌈v' * L⌉₊ := by exact_mod_cast ha1.trans_lt (hvL.trans_le hb1)
  have hb2 : (⌈v' * L⌉₊ : ℝ) < v' * L + 1 := Nat.ceil_lt_add_one (mul_nonneg hv'.1 hL'.le)
  have hb0 : 1 ≤ ⌈v' * L⌉₊ := by omega
  have hbc : ((⌈v' * L⌉₊ - 1 : ℕ) : ℝ) = ⌈v' * L⌉₊ - 1 := by push_cast [Nat.cast_sub hb0]; ring
  refine ⟨⌊v * L⌋₊, ⌈v' * L⌉₊, hab.le, hbL, hm ⌊v * L⌋₊ (hab.trans_le hbL) _ ?_ _ ⟨?_, ?_⟩,
    hm (⌈v' * L⌉₊ - 1) (by omega) _ ?_ _ ⟨?_, ?_⟩⟩
  · rw [P896.cutTime_coe w hab.le hbL]
    simp only [Set.Icc.coe_zero, zero_mul, add_zero]
    exact ⟨le_rfl, by gcongr; linarith⟩
  · rw [div_le_iff₀ hL']; exact ha1
  · rw [le_div_iff₀ hL']; exact ha2.le
  · rw [P896.cutTime_coe w hab.le hbL, hbc]
    simp only [Set.Icc.coe_one, one_mul, add_sub_cancel, sub_add_cancel]
    exact ⟨by gcongr; linarith, le_rfl⟩
  · rw [div_le_iff₀ hL', hbc]; linarith
  · rw [le_div_iff₀ hL', hbc]; linarith

end CriticalFK.P548
