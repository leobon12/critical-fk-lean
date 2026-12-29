import CriticalFK.P1788Slots
import CriticalFK.P1696Flags

/-! P1788: limits. Steps before the stop which no sweep contains lie near finitely many times; near a time all slots but o(P) leave at one step;
disks with few triangles are small. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1788
open I01 S08 P1153 P1159 P1163 P560 P1695 P1694

section
variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {a : S12.Address} {v : S12.PrimaryNode}

/-- Coordinates of a limiting state. -/
def lim2 (w : E2) : F14.Side → ℝ | .left => w 0 | .right => w 1

theorem side_near {P r : ℝ} (hP : 0 < P) {l : SideLengths} {w : E2} (h : dist (vec P l) w ≤ r) (s : F14.Side) :
    |((l.get s : ℕ) : ℝ) - P * lim2 w s| ≤ r * P := by
  have key : ∀ q : ℕ, ∀ y : ℝ, |(q : ℝ) / P - y| ≤ r → |(q : ℝ) - P * y| ≤ r * P := fun q y h1 => by
    rw [show (q : ℝ) - P * y = ((q : ℝ) / P - y) * P by field_simp, abs_mul, abs_of_pos hP]
    exact mul_le_mul_of_nonneg_right h1 hP.le
  cases s
  · exact key _ _ ((coord_dist _ _ 0).trans h)
  · exact key _ _ ((coord_dist _ _ 1).trans h)

/-- **Near one time all slots but o(P) leave at one step.** -/
theorem near_count (g : P1374.Base (seqData P x t H) ()) (hv : t a = .inr v) (θ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ n d, mosaicCaller (x j) n = some d → finiteCaller (x j) a = some d → ∃ k₀ : ℕ,
      ((d.disk.boundary.toFinset.filter fun u => ∃ k, k < (mosaicTrace (x j) n).length ∧ |(k : ℝ) / F05.peelingTime (P j) - θ| < ρ ∧ k ≠ k₀ ∧
        Leaves (x j) n k u).card : ℝ) ≤ ε * P j := by
  obtain ⟨ρ, hρ, h⟩ := state_near g hv θ (show 0 < ε / 16 by positivity)
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := seqData P x t H) g.scale
  have hS : Tendsto P atTop atTop := g.scale
  refine ⟨ρ / 2, by positivity, ?_⟩
  filter_upwards [h 1 one_pos, hT.eventually_gt_atTop (2 / ρ), hS.eventually_gt_atTop (4 / ε)] with j h1 h2 h3 n d hn hd
  have hT0 : 0 < F05.peelingTime (P j) := (by positivity : 0 < 2 / ρ).trans h2
  have hP0 : 0 < P j := (by positivity : 0 < 4 / ε).trans h3
  have hT1 : 1 / F05.peelingTime (P j) < ρ / 2 := by
    rw [div_lt_iff₀ hT0]; rw [div_lt_iff₀ hρ] at h2; linarith
  have hP1 : 4 < ε * P j := by rwa [div_lt_iff₀ hε, mul_comm] at h3
  obtain ⟨σ, hm, -, -, h4⟩ := h1 d hd
  have next : ∀ k : ℕ, |(k : ℝ) / F05.peelingTime (P j) - θ| < ρ / 2 → |((k + 1 : ℕ) : ℝ) / F05.peelingTime (P j) - θ| < ρ := fun k hk => by
    have e1 : ((k + 1 : ℕ) : ℝ) / F05.peelingTime (P j) = k / F05.peelingTime (P j) + 1 / F05.peelingTime (P j) := by push_cast; ring
    have : 0 < 1 / F05.peelingTime (P j) := by positivity
    rw [abs_lt] at hk ⊢; rw [e1]
    constructor <;> linarith [hk.1, hk.2]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ k, σ k < θ → θ ≤ σ (k + 1) → k = k₀ := by
    by_cases hex : ∃ k, σ k < θ ∧ θ ≤ σ (k + 1)
    · obtain ⟨k₀, q1, q2⟩ := hex
      refine ⟨k₀, fun k q3 q4 => ?_⟩
      rcases lt_trichotomy k k₀ with h | h | h
      · exact absurd ((q4.trans (hm h)).trans_lt q1) (lt_irrefl _)
      · exact h
      · exact absurd ((q2.trans (hm h)).trans_lt q3) (lt_irrefl _)
    · exact ⟨0, fun k q1 q2 => absurd ⟨k, q1, q2⟩ hex⟩
  refine ⟨k₀, ?_⟩
  have c1 := window_count hn {k | k < (mosaicTrace (x j) n).length ∧ |(k : ℝ) / F05.peelingTime (P j) - θ| < ρ / 2 ∧ σ (k + 1) < θ}
    (fun s => P j * lim2 (Function.leftLim (fun s => path v s) θ) s) (r := ε / 16 * P j) (by positivity) (fun k hk => ⟨hk.1, fun s =>
      ⟨side_near hP0 ((h4 k (hk.2.1.trans (by linarith))).1 ((hm (Nat.le_succ k)).trans_lt hk.2.2)) s, side_near hP0 ((h4 (k + 1) (next k hk.2.1)).1 hk.2.2) s⟩⟩)
  have c2 := window_count hn {k | k < (mosaicTrace (x j) n).length ∧ |(k : ℝ) / F05.peelingTime (P j) - θ| < ρ / 2 ∧ θ ≤ σ k}
    (fun s => P j * lim2 (path v θ) s) (r := ε / 16 * P j) (by positivity) (fun k hk => ⟨hk.1, fun s =>
      ⟨side_near hP0 ((h4 k (hk.2.1.trans (by linarith))).2 hk.2.2) s, side_near hP0 ((h4 (k + 1) (next k hk.2.1)).2 (hk.2.2.trans (hm (Nat.le_succ k)))) s⟩⟩)
  refine le_trans ?_ ((add_le_add c1 c2).trans (by linarith))
  rw [← Nat.cast_add]
  refine Nat.cast_le.2 (le_trans (Finset.card_le_card fun u hu => ?_) (Finset.card_union_le _ _))
  obtain ⟨q1, k, q2, q3, q4, q5⟩ := Finset.mem_filter.1 hu
  rcases lt_or_ge (σ k) θ with q6 | q6
  · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨q1, k, ⟨q2, q3, ?_⟩, q5⟩)
    by_contra q7
    exact q4 (hk₀ k q6 (not_lt.1 q7))
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨q1, k, ⟨q2, q3, q6⟩, q5⟩)

/-- **Detached disks with few triangles are small.** -/
theorem tiny_child (g : P1374.Base (seqData P x t H) ()) (ht : Fine t) (hv : t a = .inr v) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ d, finiteCaller (x j) a = some d → ∀ ev ∈ callerTrace (x j).2.1 d, S03.diskVolume ev.child.filling.2 ≤ K →
      (ev.child.filling.1 : ℝ) ≤ ε * P j := by
  obtain ⟨B, h⟩ := P1696.kids_bounded g hv hε
  have h2 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (B + 1), ∀ d, finiteCaller (x j) (P873.child a i) = some d → K < S03.diskVolume d.disk.filling.2 :=
    (Finset.eventually_all _).2 fun i _ => P1696.volume_big g ht (P873.child a i) K
  filter_upwards [h, h2] with j h3 h4 d hd ev he hK
  by_contra hlt
  have h5 : detachedCaller (x j).2.1 d ev ∈ callerChildren (x j).2.1 d :=
    List.mem_mergeSort.2 (List.mem_append_left _ (List.mem_map.2 ⟨ev, he, rfl⟩))
  obtain ⟨i, hi, h6⟩ := h3 d _ hd h5 (by rw [P505.detachedCaller_disk]; exact (not_le.1 hlt).le)
  have h7 := h4 i (Finset.mem_range.2 (by omega)) _ h6
  rw [P505.detachedCaller_disk] at h7
  omega

end

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {val : MosaicTime → ℝ≥0}

/-- All times in the text of a chart. -/
def allTimes (c : FiniteChartCode) : Finset MosaicTime := ((reqs c).flatMap MosaicRequest.times).toFinset

/-- The step k lies in a sweep of e. -/
def Swept (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (e : S12.Address) (k : ℕ) : Prop :=
  ∃ (i : ℕ) (y z : MosaicTime), (reqs c)[i]? = some (.sweep e y z) ∧ requestStep x P (reqs c) m e y ≤ k ∧ k < requestStep x P (reqs c) m e z

theorem trace_pos (h : Run c P x m t C) (hv : t a = .inr v) : ∀ᶠ n in atTop, ∀ d, finiteCaller (x n) a = some d → 0 < (callerTrace (x n).2.1 d).length := by
  obtain ⟨H, g, hF⟩ := h.base
  have hl : 0 < v.2.2.2.2.1 := by
    have h1 := (h.fine.nice a).good.life_pos
    simp only [niceVal, hv] at h1
    exact h1
  filter_upwards [(P872.present_ae (p := seqData P x t H) (ω := ()) (g.node a)).2 v hv hl] with n ⟨d', h3, h4⟩ d hd
  cases (show finiteCaller (x n) a = some d' from h3).symm.trans hd
  exact h4

/-- **Steps outside of the sweeps lie near finitely many times.** -/
theorem loose_near (h : Run c P x m t C) (T : Times c P x m e val) {W R X s} (K : Chain (reqs c) e W R X s val) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ j in atTop, ∀ k < requestStep (x j) (P j) (reqs c) (m j) e s, Swept c (x j) (P j) (m j) e k ∨
      ∃ θ ∈ (allTimes c).image val, |(k : ℝ) / F05.peelingTime (P j) - θ| < ρ := by
  have h1 : ∀ᶠ j in atTop, ∀ y ∈ allTimes c, Uses (reqs c) e y → |(requestStep (x j) (P j) (reqs c) (m j) e y : ℝ) / F05.peelingTime (P j) - val y| < ρ := by
    refine (Finset.eventually_all _).2 fun y _ => ?_
    by_cases hy : Uses (reqs c) e y
    · exact ((Metric.tendsto_nhds.1 (T y hy)) ρ hρ).mono fun j hj _ => by rwa [Real.dist_eq] at hj
    · exact .of_forall fun j h => absurd h hy
  have mem : ∀ y, Uses (reqs c) e y → y ∈ allTimes c := fun y hy => by
    rw [allTimes, List.mem_toFinset, List.mem_flatMap]
    rcases hy with ⟨z, hr⟩ | ⟨z, hr⟩ | hr <;> exact ⟨_, hr, by simp [MosaicRequest.times]⟩
  filter_upwards [h1] with j h2 k hk
  have hT : 0 < F05.peelingTime (P j) := P163.clock_pos (h.big j)
  have hs := K.time_mem
  have k0 : (0 : ℝ) ≤ (k : ℝ) / F05.peelingTime (P j) := by positivity
  by_cases h3 : val s ≤ (⟨(k : ℝ) / F05.peelingTime (P j), k0⟩ : ℝ≥0)
  · refine .inr ⟨_, Finset.mem_image_of_mem _ (mem s hs), ?_⟩
    have h3 : (val s : ℝ) ≤ (k : ℝ) / F05.peelingTime (P j) := h3
    have h4 := (abs_lt.1 (h2 s (mem s hs) hs)).2
    have h5 : (k : ℝ) / F05.peelingTime (P j) < requestStep (x j) (P j) (reqs c) (m j) e s / F05.peelingTime (P j) :=
      div_lt_div_of_pos_right (by exact_mod_cast hk) hT
    rw [abs_lt]; constructor <;> linarith
  · obtain ⟨i, y, z, h4, h5, h6⟩ := K.cover _ (not_le.1 h3)
    have h5 : (val y : ℝ) ≤ (k : ℝ) / F05.peelingTime (P j) := h5
    have h6 : (k : ℝ) / F05.peelingTime (P j) < val z := h6
    have uy := uses_left h4
    have uz := uses_right h4
    by_cases h7 : |(k : ℝ) / F05.peelingTime (P j) - val y| < ρ
    · exact .inr ⟨_, Finset.mem_image_of_mem _ (mem y uy), h7⟩
    by_cases h8 : |(k : ℝ) / F05.peelingTime (P j) - val z| < ρ
    · exact .inr ⟨_, Finset.mem_image_of_mem _ (mem z uz), h8⟩
    rw [abs_of_nonneg (by linarith), not_lt] at h7
    rw [abs_of_neg (by linarith), not_lt] at h8
    have h9 := (abs_lt.1 (h2 y (mem y uy) uy)).2
    have h10 := (abs_lt.1 (h2 z (mem z uz) uz)).1
    refine .inl ⟨i, y, z, h4, ?_, ?_⟩
    · have : (requestStep (x j) (P j) (reqs c) (m j) e y : ℝ) / F05.peelingTime (P j) < k / F05.peelingTime (P j) := by linarith
      exact_mod_cast ((div_lt_div_iff_of_pos_right hT).1 this).le
    · have : (k : ℝ) / F05.peelingTime (P j) < requestStep (x j) (P j) (reqs c) (m j) e z / F05.peelingTime (P j) := by linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hT).1 this

/-- What `Tiling` says about a step before the stop which lies in no sweep. -/
theorem loose_child (hT : Tiling) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hP : 1 < P) (hw : palmWeight P x ≠ 0) (hR : c.Realized x P m)
    (he : e ∈ names c) (hh : e = [] ∨ e = [0] ∨ Holds c x P m e) {i : ℕ} {s} (hi : (reqs c)[i]? = some (.terminal e s)) {d} (hd : mosaicCaller x e = some d)
    {k : ℕ} {ev} (hev : (mosaicTrace x e)[k]? = some ev) (hk : k < requestStep x P (reqs c) m e s) (hl : ¬ Swept c x P m e k) :
    S03.diskVolume ev.child.filling.2 ≤ 8 * (reqs c).length ∨ ∃ f ∈ names c, P594.Above e f ∧ mosaicCaller x f = some (detachedCaller x.2.1 d ev) := by
  obtain ⟨d', hd', h⟩ := hT c x P m hP hw hR e he hh
  cases hd.symm.trans hd'
  rcases h k ev hev with ⟨p, hp, y, z, hq, h1, h2⟩ | ⟨p, hp, y, hq, h1⟩ | ⟨-, h1 | ⟨f, h1, h2, -, h3⟩⟩
  · obtain ⟨i', hi'⟩ := List.getElem?_of_mem hp
    obtain ⟨r, hr, rfl⟩ := piece_request hi'
    rw [P562.readMosaicPiece_request] at hq; subst hq
    exact absurd ⟨i', y, z, hr, h1, h2⟩ hl
  · exfalso
    obtain ⟨i', hi'⟩ := List.getElem?_of_mem hp
    obtain ⟨r, hr, rfl⟩ := piece_request hi'
    rw [P562.readMosaicPiece_request] at hq; subst hq
    have h1 : requestStep x P (reqs c) m e y ≤ k := h1
    have sep : ∀ (i j : ℕ) p q, i < j → (finiteMosaicPieces x P c.key.requests m)[i]? = some p → (finiteMosaicPieces x P c.key.requests m)[j]? = some q →
        p.Separate q := fun i j p q hij h1 h2 => by
      obtain ⟨a1, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      obtain ⟨a2, rfl⟩ := List.getElem?_eq_some_iff.1 h2
      exact List.pairwise_iff_getElem.1 hR.1.2.2.1 i j a1 a2 hij
    rcases lt_trichotomy i i' with h4 | rfl | h4
    · exact sep _ _ _ _ h4 (piece_at hi) (piece_at hr) rfl
    · rw [hi] at hr; cases hr; omega
    · exact sep _ _ _ _ h4 (piece_at hr) (piece_at hi) rfl
  · exact .inl h1
  · exact .inr ⟨f, h1, h2, h3⟩

end
end CriticalFK.P1788
#print axioms CriticalFK.P1788.near_count
#print axioms CriticalFK.P1788.tiny_child
#print axioms CriticalFK.P1788.loose_near
#print axioms CriticalFK.P1788.loose_child
