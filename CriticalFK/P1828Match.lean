import CriticalFK.P705Bit
import CriticalFK.P1828Parity

/-! P1828: every loop of the finite maps which is not small is the chosen approximation of one large loop of the limit (`picks`),
and a small loop does not separate two large connected sets which it does not meet (`small_separate`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1828
open I01 ST3 S09

/-- The matching of `FullLoopComparison`, without the lengths. -/
def Matched {I : ℕ → Type} {J : Type} (g : ∀ n, I n → Loop) (f : J → Loop) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ (A : Set (I n)) (B : Set J) (e : A ≃ B),
    (∀ i : A, dist (g n i.val) (f (e i).val) < ε) ∧ (∀ i, i ∉ A → (g n i).diameter ≤ ε) ∧ ∀ j, j ∉ B → (f j).diameter ≤ ε

theorem diam_near (a b : Loop) {ε : ℝ} (h : dist a b < ε) : |a.diameter - b.diameter| < 2 * ε :=
  (diameter_lipschitz a b).trans_lt (by change 2 * dist a b < _; linarith)

theorem picks {I : ℕ → Type} [∀ n, Finite (I n)] [∀ n, Nonempty (I n)] {J : Type} {g : ∀ n, I n → Loop} {f : J → Loop}
    (h : Matched g f) (hJ : ∀ k, 0 < (f k).diameter) (hf : Function.Injective f)
    (hfin : ∀ ε > 0, {k | ε < (f k).diameter}.Finite) :
    ∃ c : ∀ n, J → I n, (∀ k, Tendsto (fun n => g n (c n k)) atTop (𝓝 (f k))) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ K, ε < (g n K).diameter → ∃ k, ε / 2 < (f k).diameter ∧ K = c n k := by
  choose c hc using fun n (k : J) => Finite.exists_min fun i : I n => dist (g n i) (f k)
  have near (k : J) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, dist (g n (c n k)) (f k) < ε := by
    filter_upwards [h (min ε ((f k).diameter / 2)) (lt_min hε (half_pos (hJ k)))] with n ⟨A, B, e, h1, h2, h3⟩
    have hk : k ∈ B := by
      by_contra hk
      linarith [(h3 k hk).trans (min_le_right _ _), hJ k]
    have h4 := h1 (e.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at h4
    exact (hc n k _).trans_lt (h4.trans_le (min_le_left _ _))
  refine ⟨c, fun k => Metric.tendsto_nhds.2 fun ε hε => near k hε, fun ε hε => ?_⟩
  have hF := hfin (ε / 2) (half_pos hε)
  obtain ⟨d, hd, hgap⟩ : ∃ d > 0, ∀ k ∈ hF.toFinset, ∀ l ∈ hF.toFinset, k ≠ l → 2 * d ≤ dist (f k) (f l) := by
    have : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k ∈ hF.toFinset, ∀ l ∈ hF.toFinset, k ≠ l → 2 * d ≤ dist (f k) (f l) := by
      refine (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => ?_
      by_cases hkl : k = l
      · exact Eventually.of_forall fun _ h => (h hkl).elim
      · have h0 : 0 < dist (f k) (f l) := dist_pos.2 fun h => hkl (hf h)
        filter_upwards [Ioo_mem_nhdsGT (half_pos h0)] with d hd _
        linarith [hd.2]
    obtain ⟨d, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨d, h2, h1⟩
  have hε' : 0 < min d (ε / 12) := lt_min hd (by positivity)
  filter_upwards [h _ hε', (Finset.eventually_all hF.toFinset).2 fun k _ => near k hε'] with n ⟨A, B, e, h1, h2, h3⟩ h4 K hK
  have m1 := min_le_left d (ε / 12)
  have m2 := min_le_right d (ε / 12)
  have hKA : K ∈ A := by
    by_contra hc; linarith [h2 K hc]
  have h5 := h1 ⟨K, hKA⟩
  set k := (e ⟨K, hKA⟩).val with hk
  have h6 := (abs_lt.1 (diam_near _ _ h5)).2
  have hkF : k ∈ hF.toFinset := hF.mem_toFinset.2 (show ε / 2 < _ by linarith)
  have h7 := h4 k hkF
  have h8 := (abs_lt.1 (diam_near _ _ h7)).1
  have hcA : c n k ∈ A := by
    by_contra hc; linarith [h2 _ hc]
  have h9 := h1 ⟨c n k, hcA⟩
  have h10 := (abs_lt.1 (diam_near _ _ h9)).2
  have hlF : (e ⟨c n k, hcA⟩).val ∈ hF.toFinset := hF.mem_toFinset.2 (show ε / 2 < _ by dsimp only at h10; linarith)
  have hkl : k = (e ⟨c n k, hcA⟩).val := by
    by_contra hne
    have := hgap _ hkF _ hlF hne
    have t := dist_triangle_left (f k) (f (e ⟨c n k, hcA⟩).val) (g n (c n k))
    dsimp only at h9
    linarith
  refine ⟨k, hF.mem_toFinset.1 hkF, ?_⟩
  exact congrArg Subtype.val (e.injective (Subtype.ext hkl))

/-- A small loop does not separate two large connected sets. -/
theorem small_separate {r : ℝ} (hr : 0 < r) : ∃ ε > 0, ∀ η : Loop, η.diameter ≤ ε → ∀ X Y : Set ST3.Sphere,
    IsPreconnected X → IsPreconnected Y → Disjoint X η.trace → Disjoint Y η.trace → 2 * r < Metric.diam X → 2 * r < Metric.diam Y →
    ∀ p, ∀ x ∈ X, ∀ y ∈ Y, x ∈ connectedComponentIn η.traceᶜ p ↔ y ∈ connectedComponentIn η.traceᶜ p := by
  obtain ⟨ε, hε, h⟩ := P705.small_component hr
  refine ⟨ε, hε, fun η hη X Y cX cY dX dY hX hY p x hx y hy => ?_⟩
  set C := connectedComponentIn η.traceᶜ p
  have big {T : Set ST3.Sphere} (hT : 2 * r < Metric.diam T) (z) (hs : T ⊆ Metric.closedBall z r) : False :=
    absurd ((Metric.diam_mono hs Metric.isBounded_closedBall).trans (Metric.diam_closedBall hr.le)) (not_le.2 hT)
  have all {T : Set ST3.Sphere} (cT : IsPreconnected T) (dT : Disjoint T η.trace) {t} (ht : t ∈ T) (hC : t ∈ C) : T ⊆ C := by
    have : C = connectedComponentIn η.traceᶜ t := connectedComponentIn_eq hC
    rw [this]
    exact cT.subset_connectedComponentIn ht (disjoint_left.1 dT)
  obtain ⟨z, h1⟩ := h η hη p
  have key {T U : Set ST3.Sphere} (cT : IsPreconnected T) (dT : Disjoint T η.trace) (cU : IsPreconnected U) (dU : Disjoint U η.trace)
      (hT : 2 * r < Metric.diam T) (hU : 2 * r < Metric.diam U) {t u} (ht : t ∈ T) (hu : u ∈ U) (hC : t ∈ C) : u ∈ C := by
    by_contra hn
    rcases h1 with h1 | h1
    · exact big hT z ((all cT dT ht hC).trans h1)
    · exact big hU z (subset_trans (fun v hv hvC => hn (all cU dU hv hvC hu)) h1)
  exact ⟨key cX dX cY dY hX hY hx hy, key cY dY cX dX hY hX hy hx⟩

/-- Points of a limit loop are limits of points of the loops. -/
theorem trace_point {ζ : ℕ → Loop} {L : Loop} (h : Tendsto ζ atTop (𝓝 L)) {q : ST3.Sphere} (hq : q ∈ L.trace) :
    ∃ p : ℕ → ST3.Sphere, (∀ n, p n ∈ (ζ n).trace) ∧ Tendsto p atTop (𝓝 q) := by
  choose p hp he using fun n => (P170.trace_isCompact (ζ n)).exists_infDist_eq_dist (P170.trace_nonempty _) q
  refine ⟨p, hp, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h1 : Tendsto (fun n => dist (P39.traceCompact (ζ n)) (P39.traceCompact L)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((P39.trace_lipschitz.continuous.tendsto L).comp h)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1
  rw [dist_comm, ← he, dist_comm (P39.traceCompact _)]
  exact Metric.infDist_le_hausdorffDist_of_mem hq (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (P170.trace_nonempty _) (P170.trace_nonempty _) (P170.trace_isCompact _).isBounded (P170.trace_isCompact _).isBounded)

end CriticalFK.P1828
#print axioms CriticalFK.P1828.picks
#print axioms CriticalFK.P1828.small_separate
#print axioms CriticalFK.P1828.trace_point
