import CriticalFK.P2047Step
import CriticalFK.P2142Rank

/-! P2047, `Sweeps`: at a fraction with a jump there is an entry of the block which is cut off there (`Strand.jump`); an entry with a jump of its size on the path of the
sweep is cut off at this jump (`Strand.back`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 S08 P966 P1153 P1159 P594 P1693 P1772 P1856 P2142
open P2129 (Num pc)
open P2138 (placeIn kindsOf)
open P1294 (jumpSize)

theorem size_cut {X : S12.SidePath} {l : ℝ≥0∞} (hR : Route X l) {s t u : ℝ≥0} :
    jumpSize (cutPath X s t) u = if 0 < u ∧ s + u < t then |G X (s + u)| else 0 := by
  have h : jumpSize (cutPath X s t) u = ‖V (cutPath X s t) u‖ := rfl
  rw [h]
  split_ifs with h1
  · rw [cut_jump h1.1 h1.2, ← size_G hR]; rfl
  · rcases eq_or_ne u 0 with rfl | h0
    · rw [V_zero, norm_zero]
    · rw [cut_flat (not_lt.1 fun h2 => h1 ⟨pos_iff_ne_zero.2 h0, h2⟩), norm_zero]

/-- A jump inside the window, seen on the path of the window: when it comes before a time. -/
theorem soon_cut {X : S12.SidePath} {l : ℝ≥0∞} (hR : Route X l) (ties : ∀ σ τ, G X σ ≠ 0 → |G X σ| = |G X τ| → σ = τ) {s t θ : ℝ≥0} (h1 : s < θ) (h2 : θ < t)
    (h0 : G X θ ≠ 0) (w : ℝ) : Soon (cutPath X s t) |G X θ| w ↔ (θ : ℝ) - s < w := by
  have hb : s + (θ - s) = θ := add_tsub_cancel_of_le h1.le
  have hp : 0 < θ - s := tsub_pos_of_lt h1
  have hz : jumpSize (cutPath X s t) (θ - s) = |G X θ| := by rw [size_cut hR, hb, ite_eq_left ⟨hp, h2⟩]
  have huniq : ∀ r, jumpSize (cutPath X s t) r = |G X θ| → r = θ - s := fun r hr => by
    rw [size_cut hR] at hr
    split_ifs at hr with h3
    · exact (tsub_eq_of_eq_add_rev (ties _ _ h0 hr.symm)).symm
    · exact absurd hr.symm (abs_pos.2 h0).ne'
  have hc : ((θ - s : ℝ≥0) : ℝ) = θ - s := NNReal.coe_sub h1.le
  constructor
  · rintro ⟨T, h3, r, h4, -, h5, -⟩
    rw [huniq r h5] at h4
    rw [← hc]; exact (NNReal.coe_lt_coe.2 h4).trans_le h3
  · intro h3
    have hw : 0 ≤ w := le_trans (by rw [← hc]; positivity) h3.le
    refine ⟨w.toNNReal, (Real.coe_toNNReal _ hw).le, θ - s, ?_, abs_pos.2 h0, hz, fun r _ hr => huniq r hr⟩
    rw [← NNReal.coe_lt_coe, hc, Real.coe_toNNReal _ hw]; exact h3

variable {C : Case} {s : C.Ω × MosaicMarks} {N k i : ℕ} {n : S12.Address} {y z : MosaicTime} {a : S12.Address} {v : S12.PrimaryNode} {s₀ u₀ : ℝ≥0}
  (Z : Strand C s N k i n y z a v s₀ u₀) (hF : ∀ᶠ j in atTop, (C.scene j s).Fit)
include Z hF

/-- **A fraction with a jump.** -/
theorem Strand.jump {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (hG : G (P1153.path v) (timeOf s₀ u₀ r) ≠ 0) :
    ∃ e m q, Stands (C.x.primary.limit s.1).tree (C.L.cut C.c s) C.b e (P873.child a q) ∧
      perimOf ((C.x.primary.limit s.1).tree (P873.child a q)) = |G (P1153.path v) (timeOf s₀ u₀ r)| ∧ Late (seen C s).1 e ∧ Jump C s k e r m := by
  have R := Z.set.run
  have g := Z.set.fine.base
  obtain ⟨j₀, F₀⟩ := hF.exists
  have hv : (C.x.primary.limit s.1).tree a = .inr v := Z.frame.node
  have hlt := Z.frame.lt
  have t1 : s₀ < timeOf s₀ u₀ r := by simpa only [time_zero] using time_lt hlt le_rfl h0
  have t2 : timeOf s₀ u₀ r < u₀ := by simpa only [time_one hlt] using time_lt hlt h0.le h1
  have ht : timeOf s₀ u₀ r ≤ P1374.top v := by
    have h3 := Z.frame.life
    have h4 := NNReal.coe_lt_coe.2 t2
    rw [← NNReal.coe_le_coe, P1374.top, Real.coe_toNNReal _ (by positivity)]
    linarith
  obtain ⟨I, q, hI, hk, hp⟩ := kid_at (H := fun j => C.x.primary.placement s.1 (j + N)) R.fine.good R.seq g hv ht hG
  have hO : P873.child a q ∈ Own (C.x.primary.limit s.1).tree ((C.L.cut C.c s).1.2.2 (sweepRank (mosaicRequests C.c.key.requests) i)) :=
    ⟨⟨a, q, rfl⟩, timeOf s₀ u₀ r - s₀, by rw [Z.path, cut_G' t1 t2, hp]⟩
  obtain ⟨r₀, hr₀, -⟩ := sweep_no F₀ (num_all Z.num j₀)
  have hs := sweep_at F₀ (num_all Z.num j₀) hr₀
  obtain ⟨e, he⟩ := own_stands R (List.mem_of_getElem? hs) hO
  have hcut := Z.step_cut hF he hO hk
  obtain ⟨n1, n2⟩ := Z.near h0 hI
  refine ⟨e, fun j => I (j - N) - first C s N n y (j - N), q, he, hp, (late_iff F₀).2 he.1, ⟨h0, h1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine (P1471.shift_ev (Q := fun j => CutBy (C.scene j s) k e (I (j - N) - first C s N n y (j - N))) N).1 ?_
    simpa only [Nat.add_sub_cancel] using hcut
  · refine (tendsto_add_atTop_iff_nat N).1 ?_
    simpa only [Nat.add_sub_cancel] using n2
  · intro r₁ hr₁ u
    have hs₁ : (compiledLayout C.c C.b).sweeps[r₁]? = some (sweepRank (mosaicRequests C.c.key.requests) i) := sweep_at F₀ (num_all Z.num j₀) hr₁
    unfold Before
    rw [path_seen hs₁, time_seen hs₁, size_seen (he.tree R), Z.path]
    change Soon (cutPath (P1153.path v) s₀ u₀) _ (u * (C.L.cut C.c s).1.2.1 (sweepRank (mosaicRequests C.c.key.requests) i)) ↔ _
    rw [Z.time, hp, soon_cut (Z.set.route a v hv) (R.fine.good.ties a v hv) t1 t2 hG, time_coe hlt h0.le, add_sub_cancel_left]
    exact mul_lt_mul_iff_left₀ (sub_pos.2 (NNReal.coe_lt_coe.2 hlt))
  · intro ε hε
    obtain ⟨ε', hε', K⟩ := carry Z.num Z.follow hε
    obtain ⟨u, h2, x, hx⟩ := left_steps Z.frame Z.set.fine Z.spot h0 h1 hI hε'
    refine ⟨u, h2, chart C s x, K (fun j => ⌊(u : ℝ) * P2047.count (C.scene j s) k⌋₊) _ x ?_⟩
    filter_upwards [hx, Z.count, n1] with j h4 h5 h6
    simp only [h5, Nat.add_sub_cancel, Nat.add_sub_cancel' h6]
    exact h4
  · intro ε hε
    obtain ⟨ε', hε', K⟩ := carry Z.num Z.follow hε
    obtain ⟨u, h2, x, hx⟩ := right_steps Z.frame Z.set.fine Z.spot h0 h1 hI hε'
    refine ⟨u, h2, chart C s x, K _ (fun j => ⌊((min u 1 : ℚ) : ℝ) * P2047.count (C.scene j s) k⌋₊) x ?_⟩
    filter_upwards [hx, Z.count, n1] with j h4 h5 h6
    simp only [h5, Nat.add_sub_cancel, ← Nat.add_assoc, Nat.add_sub_cancel' h6]
    exact h4

/-- **An entry with a jump of its size.** -/
theorem Strand.back {e r₁ : ℕ} (he : Late (seen C s).1 e) (hr₁ : placeIn (kindsOf (seen C s).1) 1 r₁ = some k) {u : ℚ} (hu : Before (seen C s) r₁ e u) :
    ∃ r m, Jump C s k e r m := by
  have R := Z.set.run
  obtain ⟨j₀, F₀⟩ := hF.exists
  have hv : (C.x.primary.limit s.1).tree a = .inr v := Z.frame.node
  have hs₁ := sweep_at F₀ (num_all Z.num j₀) hr₁
  have hle := (late_iff F₀).1 he
  obtain ⟨κ, l, hκ, hl⟩ := ranks_long R (run_ranks R C.b) (List.ne_nil_of_mem (List.mem_of_getElem? hs₁)) (e - (compiledLayout C.c C.b).terminals.length)
  have hst : Stands (C.x.primary.limit s.1).tree (C.L.cut C.c s) C.b e l := ⟨hle, κ, hκ, hl⟩
  obtain ⟨T, -, θ, -, hx, hθ, -⟩ := hu
  rw [path_seen hs₁, size_seen (hst.tree R)] at hθ
  rw [size_seen (hst.tree R)] at hx
  have hθ : jumpSize ((C.L.cut C.c s).1.2.2 (sweepRank (mosaicRequests C.c.key.requests) i)) θ = _ := hθ
  rw [Z.path, size_cut (Z.set.route a v hv)] at hθ
  split_ifs at hθ with h1
  swap
  · exact absurd hθ hx.ne
  have hD : (0:ℝ) < (u₀ : ℝ) - s₀ := sub_pos.2 (NNReal.coe_lt_coe.2 Z.frame.lt)
  have h2 : (s₀ : ℝ) + θ < u₀ := by exact_mod_cast h1.2
  have h3 : (0:ℝ) < θ := by exact_mod_cast h1.1
  have h4 : timeOf s₀ u₀ (θ / ((u₀ : ℝ) - s₀)) = s₀ + θ := by
    rw [← NNReal.coe_inj, time_coe Z.frame.lt (by positivity), div_mul_cancel₀ _ hD.ne', NNReal.coe_add]
  obtain ⟨e', m, q, a1, a2, -, a4⟩ := Z.jump hF (r := θ / ((u₀ : ℝ) - s₀)) (by positivity) ((div_lt_one hD).2 (by linarith)) (by
    rw [h4]; exact abs_pos.1 (hθ ▸ hx))
  rw [h4, hθ] at a2
  obtain ⟨-, -, -, -, ⟨a', q', rfl⟩, -⟩ := (hst.flag R).exists
  rw [child_apart R.fine.extra a2] at a1
  obtain rfl := a1.inj R hst
  exact ⟨_, m, a4⟩
omit Z hF

/-- **Sweeps of the block.** -/
theorem sweeps : Sweeps := by
  intro hB C
  have hp := P599.marked_of_surface C.kind C.x C.blocks.1
  have hS : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, P1471.Spot C.x.primary s.1 :=
    (P1621.charts_ac C.x C.c).ae_le (Measure.quasiMeasurePreserving_fst.ae (P1471.spot_ae hB.1 hB.2.1 hp))
  filter_upwards [setting_ae hB C, P2046.fit_ae C, hS] with s ⟨N, K⟩ hF Sp k hk
  obtain ⟨j₀, F₀⟩ := hF.exists
  obtain ⟨d, hd⟩ := id hk
  obtain ⟨i, r, H⟩ := num_of_kind (S := C.scene j₀ s) hd
  have hκ := kind_of_num H hk
  obtain ⟨n, y, z, rfl⟩ : ∃ n y z, r = .sweep n y z := by cases r <;> simp_all [requestKind]
  obtain ⟨a, v, s₀, u₀, Z⟩ := strand_of K Sp (num_all H 0)
  refine ⟨Z.grows, fun r hr => ?_, fun e r he hr u hu => Z.back hF he hr hu⟩
  by_cases h : 0 < r ∧ r < 1 ∧ G (P1153.path v) (timeOf s₀ u₀ r) ≠ 0
  · obtain ⟨e, m, -, -, -, h1, h2⟩ := Z.jump hF h.1 h.2.1 h.2.2
    exact .inr ⟨e, m, h1, h2⟩
  · exact .inl (Z.both hr.1 hr.2 fun h1 h2 => by by_contra h3; exact h ⟨h1, h2, h3⟩)
end CriticalFK.P2047
#print axioms CriticalFK.P2047.sweeps
