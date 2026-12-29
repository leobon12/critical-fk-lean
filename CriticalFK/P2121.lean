import CriticalFK.P2121Points
import CriticalFK.P2121Scales
import CriticalFK.P2121Good
import CriticalFK.P1192Transfer
import CriticalFK.P1192Plan

/-! P2121: `P1192.Gap3`. Every sweep and terminal is reached from one of the two roots: it begins at the birth of its caller, or where a
sweep or a jump of the same caller ends, the same request in all charts of the code (`prev`); the birth of a caller is at a designated
jump, which is one request for all charts (ring) or for all charts with scales near a typical point (bridge). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2121
open I01 P1192 P1923
open P865 (firstAt firstAt_eq)

variable {c : FiniteChartCode} {x₀ : PalmSample} {P₀ : ℝ} {m₀ : MosaicMarks}

/-- The chart has the numbers M of large bridges. -/
def HasNumbers (c : FiniteChartCode) (M : ℕ → ℚ → ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  c.Realized x P m ∧ ∀ i, ∀ κ ∈ cutoffs c, sweepBig c P m x i κ false = M i κ

/-- **One mother for all charts with the same numbers.** -/
theorem mother (H : Fine c P₀ m₀ x₀) (M : ℕ → ℚ → ℕ) {b : S12.Address} (hb : b ∈ P1302.callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    ∃ j r, (P1752.reqs c)[j]? = some r ∧ r.isJump = true ∧ r.address = b.dropLast ∧
      ∀ x P m, HasNumbers c M x P m → P1302.childStep x b = some (P1752.pieceOf c x P m j r).first := by
  obtain ⟨j₀, r₀, g1, g2, g3, g4⟩ := birth_jump H H.real hb h1 h2
  rw [P1959.childStep_eq] at g4
  rcases hz : childName b with _ | ⟨f, κ, ρ⟩
  · rw [hz] at g4; cases g4
  rw [hz, Option.bind_some] at g4
  dsimp only at g4
  split_ifs at g4 with hκ
  have hκ : κ ∈ cutoffs c := ⟨not_le.1 hκ, b, hb, f, ρ, hz⟩
  cases f with
  | true =>
    obtain ⟨j, r, e1, e2, e3, e4⟩ := mother_up H hb h1 h2 hz
    exact ⟨j, r, e1, e2, e3, fun x P m hx => e4 x P m hx.1⟩
  | false =>
    by_cases hex : ∃ x P m, HasNumbers c M x P m
    · obtain ⟨x, P, m, hx⟩ := hex
      obtain ⟨j, r, e1, e2, e3, e4⟩ := birth_jump H hx.1 hb h1 h2
      exact ⟨j, r, e1, e2, e3, fun x' P' m' hx' => birth_same H hx.1 hx'.1 hz
        (fun i => (hx.2 i κ hκ).trans (hx'.2 i κ hκ).symm) e1 e2 e3 e4⟩
    · exact ⟨j₀, r₀, g1, g2, g3, fun x P m hx => absurd ⟨x, P, m, hx⟩ hex⟩

/-- Later pieces and longer addresses have a greater rank. -/
def rankOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (t : ℕ) : ℕ :=
  (((P1752.reqs c)[t]?).map fun r => r.address.length).getD 0 *
    ((∑ i ∈ Finset.range (P1752.reqs c).length, firstAt x P m (P865.reqs c) i) + 1) + firstAt x P m (P865.reqs c) t

theorem rank_eq {t : ℕ} {r : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r) : rankOf c P₀ m₀ x₀ t = r.address.length *
    ((∑ i ∈ Finset.range (P1752.reqs c).length, firstAt x₀ P₀ m₀ (P865.reqs c) i) + 1) + (P1752.pieceOf c x₀ P₀ m₀ t r).first := by
  unfold rankOf
  rw [ht, firstAt_eq ht]; rfl

theorem first_le {t : ℕ} {r : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r) : (P1752.pieceOf c x₀ P₀ m₀ t r).first ≤
    ∑ i ∈ Finset.range (P1752.reqs c).length, firstAt x₀ P₀ m₀ (P865.reqs c) i := by
  have := Finset.single_le_sum (f := fun i => firstAt x₀ P₀ m₀ (P865.reqs c) i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 ht).1)
  rwa [firstAt_eq ht] at this

/-- **The chain**, if what holds for all charts with the numbers M holds surely. -/
theorem chained_of (H : Fine c P₀ m₀ x₀) (M : ℕ → ℚ → ℕ) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {bound : ℕ} {s : ChartScales}
    (S : ∀ A : ℕ → Ω × MosaicMarks → Prop, (∀ j z, HasNumbers c M (p.finite j z.1) (p.scale j) z.2 → A j z) → Surely p c bound s A) :
    Chained p c bound s := by
  set U : Set ℕ := {t | ∃ r, (P1752.reqs c)[t]? = some r ∧ InU r} with hU
  have key : ∀ t ∈ U, ∃ q, P1192.Linked p c bound s U (rankOf c P₀ m₀ x₀) t q := by
    rintro t ⟨r, ht, hr⟩
    have hmem := List.mem_of_getElem? ht
    have hcc : r.address ∈ chartCallers c := ⟨r, hmem, List.prefix_rfl⟩
    rcases prev H ht hr with h0 | ⟨j, q, hj, hq, ha, hb⟩
    · have hbirth : SameSurely p c bound s (beforePoint c t) (birthPoint r.address) :=
        S _ fun j z hz => before_birth hz.1 ht hr (h0 _ _ _ hz.1)
      by_cases h1 : r.address = []
      · exact ⟨.blue, h1 ▸ hcc, h1 ▸ hbirth⟩
      by_cases h2 : r.address = [0]
      · exact ⟨.red, h2 ▸ hcc, h2 ▸ hbirth⟩
      have hb : r.address ∈ P1302.callers c := P1597.mem_callers.2 ⟨r, hmem, .refl⟩
      obtain ⟨j, q, hj, hq, ha, hs⟩ := mother H M hb h1 h2
      obtain ⟨u, hu⟩ := H.closed.1 _ hb
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
      obtain ⟨n, hn⟩ := P1596.child_of h1 h2
      refine ⟨.child j r.address, ⟨q, hj, .inr (.inl hq)⟩, ?_, ⟨⟨q, hj, hq⟩, hcc, S _ fun k z hz => ?_⟩, hbirth⟩
      · rw [rank_eq hj, rank_eq ht, ha, List.length_dropLast]
        have h3 := first_le (x₀ := x₀) (P₀ := P₀) (m₀ := m₀) hj
        have h4 := List.length_pos_iff.2 h1
        obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' h4
        rw [hl, Nat.add_sub_cancel, Nat.succ_mul]
        omega
      · obtain ⟨d, hd, -⟩ := (P865.adm_of hz.1.1).darts hi
        have h5 := hs _ _ _ hz
        refine ⟨d, ?_, hd⟩
        rw [hn] at h5 hd
        exact child_born hz.1 hj hq ha hd h5
    · refine ⟨.after j, ⟨q, hj, hq.imp id .inl⟩, ?_, ⟨q, hj, hq⟩, S _ fun k z hz => before_after hz.1 ht hr hj hq ha (hb _ _ _ hz.1)⟩
      rw [rank_eq hj, rank_eq ht, ha, ← hb _ _ _ H.real]
      exact Nat.add_lt_add_left (P1959.cnt_last H.real hj hq 0 true).1 _
  refine ⟨U, rankOf c P₀ m₀ x₀, fun t => if h : t ∈ U then (key t h).choose else .blue, ?_, fun t ht => ?_⟩
  · rintro t (⟨a, u, v, h⟩ | ⟨a, u, h⟩)
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr (.inr ⟨a, u, rfl⟩)⟩
  · dsimp only
    rw [dite_eq_left ht]
    exact (key t ht).choose_spec

/-- **`P1192.Gap3`**: every sweep and terminal is reached from a root. -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h16 : CriticalFK.I01.L7_16_actual)
    (hcomplete : CriticalFK.I01.CompletionLimitExists) : CriticalFK.P1192.Gap3 := by
  intro Ω _ p F L h c hc bound
  refine ⟨{s | limitChartMeasure p c bound ≠ 0 ∧ Typical c s}, ?_, fun s ⟨h0, hs⟩ => ?_⟩
  · by_cases h0 : limitChartMeasure p c bound = 0
    · rw [h0]; simp
    · filter_upwards [typical_ae h16 hcomplete P551.BlockReadoutBorel_of h hc bound] with s hs
      exact ⟨h0, hs⟩
  obtain ⟨x₀, P₀, m₀, H⟩ := fine_exists h1 h3 h.1 c bound h0
  have hP : Tendsto p.scale atTop atTop := h.1.1.1
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hP.eventually_gt_atTop 1)
  obtain ⟨M, V, hV, hsV, hM⟩ := numbers hc (P := fun j => p.scale (max n j)) (fun j => hn _ (le_max_left _ _))
    (hP.comp (tendsto_atTop_mono (fun j => le_max_right n j) tendsto_id)) hs
  refine chained_of H M fun A hA => surely_of_key h hc
    ⟨P551.BlockReadoutBorel_of, P551.ChartCutBorel_of, P551.ChartMarkingFinite_of⟩ (T := fun _ _ => True) (fun j => .of_forall fun _ => trivial)
    fun σ hσ => ?_
  filter_upwards [hM, hσ.eventually (hV.mem_nhds hsV), eventually_ge_atTop n] with j g1 g2 g3 z _ hz hk
  refine hA j z ⟨hz, ?_⟩
  rw [max_eq_right g3] at g1
  refine g1 _ _ hz ?_
  rw [P562.KeyScalesExact_of c _ _ _ hc hz, hk]
  exact g2

end CriticalFK.P2121
#print axioms CriticalFK.P2121.Gap3_of
