import CriticalFK.P2179Plan
import CriticalFK.P2219
import CriticalFK.P2220
import CriticalFK.P2217

/-! P2248: **`P2179.Gap1`**, passages create slots of rings. In a window of depths take one depth c which is passed by jumps only (`P2219.rises`): it has a birth σ. Behind σ the side stays above the level E - c, so all slots a little deeper than c keep their height from the step after the birth to the end of the passage
(`above`, `move`); hence they are slots of the ring, with the number κ + depth, κ = side(σ) - E (`follows`). The window is taken just behind c, so no uniformity over many depths is needed. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2248
open I01 S08 P1548 P2153 P2178 P2179 P2220
open P1153 (path G life)
open P1374 (Base At at_tendsto lt_ev request_fair)
open P1644 (Fine side sw len mn mn_arg mn_le lim_before lim_after at_next)
open P1798 (sg state_len state_next state_ex)
open P2036 (nd)
open P598 (nodeAt sideOf perimOf lifeOf kid BornAt)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address}

/-- The side stays above the level E - c from the step after the birth on. -/
theorem above {v : S12.PrimaryNode} (g : Base y.primary ω) (hv : (y.primary.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {k : Fin 2} {σ t : ℝ≥0} (hσt : σ < t) (ht : (t : ℝ≥0∞) < life v)
    {I h : ℕ → ℕ} (h0 : G (path v) σ ≠ 0) (hI : At y.primary ω a v I σ) (hh : P1823.Stop y.primary ω a v 0 h t) {E c : ℝ} (hE : Tendsto (sw v k) (𝓝[<] t) (𝓝 E)) (hc : 0 < c)
    (hup : ∀ u, σ ≤ u → u < t → E - c < sw v k u) {H : ℕ → ℕ} (hH : Tendsto (fun j => (H j : ℝ) / y.primary.scale j) atTop (𝓝 (E - c))) :
    ∀ᶠ j in atTop, I j + 1 ≤ h j ∧ H j < mn y.primary ω a (fun j => I j + 1) h k j := by
  have hIh := lt_ev g tendsto_id ((at_next h0 hI).tendsto g hv) hh.1 (NNReal.coe_lt_coe.2 hσt)
  refine (hIh.mono fun j hj => le_of_lt hj).and ?_
  obtain ⟨l, hl⟩ := mn_arg (p := y.primary) (ω := ω) (a := a) (fun j => I j + 1) h k
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  change ∀ᶠ j in (U : Filter ℕ), _
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (U : Filter ℕ)) fun j => lt_or_ge (H j) (mn y.primary ω a (fun j => I j + 1) h k j)) with h3 | h3
  · exact h3
  · have hl' : ∀ᶠ j in (U : Filter ℕ), I j + 1 ≤ l j ∧ l j ≤ h j ∧ mn y.primary ω a (fun j => I j + 1) h k j = len y.primary ω a j (l j) k :=
      hU (hIh.mono fun j hj => hl j (le_of_lt hj))
    obtain ⟨h4, -, -⟩ := spot g hv hF hσt ht h0 hI hh hE hc.le hup hU (hl'.mono fun j q => q.1) (hl'.mono fun j q => q.2.1) hH
      (by filter_upwards [h3, hl'] with j q1 q2; rw [← q2.2.2]; exact q1)
    exact absurd h4 hc.ne'

/-- **A slot which is below all lengths keeps its height**, so its numbers from the tip differ by the change of the length. -/
theorem move {j l l' : ℕ} {k : Fin 2} {n m r ℓ : ℕ} {w z} (hw : requestState (y.primary.finite j ω) a l = some w) (hz : requestState (y.primary.finite j ω) a l' = some z) (hl : l ≤ l')
    (hr : ∀ q, l ≤ q → q ≤ l' → r < ln (y.primary.finite j ω) a q k) (h1 : m + r = ln (y.primary.finite j ω) a l k) (h2 : n + r = ln (y.primary.finite j ω) a l' k) :
    SlotAt y ω j a l' k n ℓ ↔ SlotAt y ω j a l k m ℓ := by
  have a1 := hr l le_rfl hl
  have a2 := hr l' hl le_rfl
  have b1 := side_len (i := k) hw
  have b2 := side_len (i := k) hz
  have e := stay hw hl hz hr
  constructor
  · rintro ⟨z', hz', h⟩
    cases Option.some.inj (hz.symm.trans hz')
    have h3 := P2217.label_back _ k (by omega) (by omega) h
    rw [show (z.frame.sideList (sg k)).length - n = r by omega, e] at h3
    exact ⟨w, hw, P2217.label_at _ k (by omega) (by omega) (by rw [show (w.frame.sideList (sg k)).length - m = r by omega]; exact h3)⟩
  · rintro ⟨w', hw', h⟩
    cases Option.some.inj (hw.symm.trans hw')
    have h3 := P2217.label_back _ k (by omega) (by omega) h
    rw [show (w.frame.sideList (sg k)).length - m = r by omega, ← e] at h3
    exact ⟨z, hz, P2217.label_at _ k (by omega) (by omega) (by rw [show (z.frame.sideList (sg k)).length - n = r by omega]; exact h3)⟩

theorem kid_ne (a : S12.Address) (i : ℕ) : kid a i ≠ [] ∧ kid a i ≠ [0] := by
  unfold kid P598.below'
  by_cases ha : a = []
  · subst ha; simp
  · rw [ite_eq_right ha]; cases a <;> simp_all

theorem roof_ne (v : SurfaceInput) (a : S12.Address) (i : ℕ) : roof v a ≠ kid a i := fun h => by
  have h1 : (roof v a).length ≤ a.length := by unfold roof; rw [List.length_take]; exact min_le_right _ _
  have h2 : a.length < (kid a i).length := by
    by_cases ha : a = []
    · subst ha; exact List.length_pos_of_ne_nil (kid_ne [] i).1
    · unfold kid P598.below'; rw [ite_eq_right ha]; simp
  rw [h] at h1; omega

/-- **Just behind the depth c the interface runs along the ring.** -/
theorem follows {b : Block Ω} {q : BoundaryPort} (S : P1860.Fit y b.ω) (hF : Fine (side (path (nd (surfaceInput y b.ω) a)), life (nd (surfaceInput y b.ω) a))) {k : Fin 2} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < lifeOf (nd (surfaceInput y b.ω) a)) {h : ℕ → ℕ} (hh : P1823.Stop y.primary b.ω a (nd (surfaceInput y b.ω) a) 0 h t) {E L c u w : ℝ} (hE : Tendsto (sideOf (nd (surfaceInput y b.ω) a) k) (𝓝[<] t) (𝓝 E))
    (hS : Shown y (b.face y q) (fun j => SlotAt y b.ω j a (h j) k) L) (hc : 0 < c) (hu : c < u) (huw : u < w) (hw : w < L)
    {i : ℕ} {σ : ℝ≥0} (hb : BornAt (surfaceInput y b.ω) a i k σ) (hσ : σ < t) (hs : (nd (surfaceInput y b.ω) (kid a i)).2.1 = true)
    (hlow : sideOf (nd (surfaceInput y b.ω) a) k σ - perimOf (nd (surfaceInput y b.ω) (kid a i)) < E - w) (hup : ∀ u, σ ≤ u → u < t → E - c < sideOf (nd (surfaceInput y b.ω) a) k u) :
    Follows y b q (kid a i) (roof (surfaceInput y b.ω) a) false (sideOf (nd (surfaceInput y b.ω) a) k σ - E) u w := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hP := g.scale
  obtain ⟨I, hI, hk⟩ := P2078.kid_of S hb
  have hg := (F.jump_of hb).1
  have hv : (y.primary.limit b.ω).tree a = .inr (nd (surfaceInput y b.ω) a) := F.tree.node a
  obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := id hb
  cases Option.some.inj ((F.node_at _).symm.trans b1)
  cases Option.some.inj ((F.node_at _).symm.trans b2)
  rw [ite_eq_left hs] at b6
  set p := nd (surfaceInput y b.ω) a with hpd
  set W := sideOf p k σ with hW
  set ρ := perimOf (nd (surfaceInput y b.ω) (kid a i)) with hρ
  have hσ' : (σ : ℝ≥0∞) < life p := b5
  have hL : Function.leftLim (sw p k) σ = W - ρ := by
    have := P143.leftNeBot b4
    exact leftLim_eq_of_tendsto b6
  have t0 : 0 < t := zero_le.trans_lt hσ
  have lB : Tendsto (fun j => (len y.primary b.ω a j (I j) k : ℝ) / y.primary.scale j) atTop (𝓝 (W - ρ)) := by
    have := lim_before g hv hσ' hg hI le_rfl (at_tendsto g hv hI) (.of_forall fun _ => le_rfl) k
    rwa [hL] at this
  have lA : Tendsto (fun j => (len y.primary b.ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 W) :=
    lim_after g hv hσ' hg hI le_rfl ((at_next hg hI).tendsto g hv) (.of_forall fun _ => Nat.lt_succ_self _) k
  have lE := end_len g hv hF t0 ht hh hE
  have hWc : E - c < W := hup σ le_rfl hσ
  have low0 : 0 ≤ W - ρ := ge_of_tendsto lB ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  have hH := P2178.goes_floor hP (show 0 ≤ E - c by linarith)
  have hab := above g hv hF hσ ht hg hI hh hE hc hup hH
  have st := state_ev g hv ht hh.1
  -- the sizes
  obtain ⟨η₀, z0, z1⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < min ((u - c) / 4) (min ((E - w - (W - ρ)) / 4) ((L - w) / 4)) :=
    exists_between (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  obtain ⟨z1, z2⟩ := lt_min_iff.1 z1
  obtain ⟨z2, z3⟩ := lt_min_iff.1 z2
  -- one finite map
  have key : ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ᶠ j in atTop, 0 < y.primary.scale j ∧ ∃ lI lA lh : ℕ, |(lA : ℝ) - W * y.primary.scale j| ≤ η * y.primary.scale j ∧ |(lh : ℝ) - E * y.primary.scale j| ≤ η * y.primary.scale j ∧ |(lI : ℝ) - (W - ρ) * y.primary.scale j| ≤ η * y.primary.scale j ∧
      ∀ r : ℕ, lI ≤ r → (r : ℝ) ≤ (E - u + η) * y.primary.scale j → r < lA ∧ r < lh ∧ (∀ ℓ, SlotAt y b.ω j a (h j) k (lh - r) ℓ → Ring y b.ω j (kid a i) (roof (surfaceInput y b.ω) a) (lA - r) ℓ) ∧
        ∃ ℓ, SlotAt y b.ω j a (h j) k (lh - r) ℓ := by
    intro η e0 e1
    filter_upwards [hk, hab, st, close_ev hP lB e0, close_ev hP lA e0, close_ev hP lE e0, close_ev hP hH e0, hP.eventually_gt_atTop 0] with j ⟨e₀, c₀, q1, q2, q3⟩ ⟨n1, n2⟩ ⟨z, _, hz, _⟩ m1 m2 m3 m4 m5
    refine ⟨m5, _, _, _, m2, m3, m1, fun r r1 r2 => ?_⟩
    have hrH : r < mn y.primary b.ω a (fun j => I j + 1) h k j := by
      refine lt_of_le_of_lt ?_ n2
      have h1 := (abs_le.1 m4).1
      have h2 : (E - u + η) * y.primary.scale j ≤ (E - c - η) * y.primary.scale j := mul_le_mul_of_nonneg_right (by linarith) m5.le
      rw [sub_mul (E - c)] at h2
      have : (r : ℝ) ≤ (⌊(E - c) * y.primary.scale j⌋₊ : ℕ) := by linarith
      exact_mod_cast this
    have low : ∀ q, I j + 1 ≤ q → q ≤ h j → r < ln (y.primary.finite j b.ω) a q k := fun q r1 r2 => hrH.trans_le (mn_le (f := fun j => I j + 1) r1 r2)
    have c1 : r < ln (y.primary.finite j b.ω) a (I j + 1) k := low _ le_rfl n1
    have c2 : r < ln (y.primary.finite j b.ω) a (h j) k := low _ n1 le_rfl
    have r1 : ln (y.primary.finite j b.ω) a (I j) k ≤ r := r1
    obtain ⟨w₀, hw₀⟩ := state_ex q1
    obtain ⟨hpe, -, -⟩ := request_fair hw₀ q1
    have hw := state_next q1
    have hst := hpe.2.2.2.1
    rw [state_len hw₀, state_len hw] at hst
    obtain ⟨runs, hr⟩ := face_of (i := k) hst (r1.trans_lt c1)
    have hl := face_len hpe hr
    rw [side_len hw, side_len hw₀] at hl
    have mv : ∀ ℓ, SlotAt y b.ω j a (h j) k (ln (y.primary.finite j b.ω) a (h j) k - r) ℓ ↔ SlotAt y b.ω j a (I j + 1) k (ln (y.primary.finite j b.ω) a (I j + 1) k - r) ℓ := fun ℓ =>
      move hw hz n1 low (Nat.sub_add_cancel c1.le) (Nat.sub_add_cancel c2.le)
    have hl : len y.primary b.ω a j (I j + 1) k + 2 = len y.primary b.ω a j (I j) k + runs.length := hl
    have r1 : len y.primary b.ω a j (I j) k ≤ r := r1
    have c1 : r < len y.primary b.ω a j (I j + 1) k := c1
    refine ⟨c1, c2, fun ℓ hℓ => ?_, ?_⟩
    · unfold P2179.Ring
      rw [ite_eq_right (not_or.2 ⟨(kid_ne a i).1, roof_ne _ a i⟩)]
      exact ⟨a, i, rfl, c₀, e₀, I j, k, runs, q2, q1, by rw [P2066.kid_child]; exact q3, hr, by omega, by omega, (mv ℓ).1 hℓ⟩
    · have hlen : (z.frame.sideList (sg k)).length = len y.primary b.ω a j (h j) k := side_len (i := k) hz
      have c2 : r < len y.primary b.ω a j (h j) k := c2
      have h5 := List.getElem?_eq_getElem (l := z.frame.sideList (sg k)) (i := r) (by rw [hlen]; exact c2)
      exact ⟨_, z, hz, P2217.label_at _ k (by omega) (by omega) (by rw [show (z.frame.sideList (sg k)).length - (len y.primary b.ω a j (h j) k - r) = r by omega]; exact h5)⟩
  refine ⟨.inr ⟨(kid_ne a i).1, (kid_ne a i).2, ?_, .inr ⟨a, i, rfl, rfl⟩⟩, ?_, ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · unfold P1823.SignAt; rw [F.tree.node (kid a i)]; exact hs
  · simp only [P2179.low, Bool.false_eq_true, ite_false]; linarith
  · simp only [P2179.high, size, Bool.false_eq_true, ite_false, (kid_ne a i).1]; linarith
  · have x1 : min η₀ (ε / 2) ≤ η₀ := min_le_left _ _
    have x2 : min η₀ (ε / 2) ≤ ε / 2 := min_le_right _ _
    filter_upwards [key _ (lt_min z0 (half_pos hε)) x1, hS.2 w hw] with j ⟨m5, lI, lA, lh, m2, m3, m1, H⟩ sh d d1 d2 d3
    set η := min η₀ (ε / 2)
    set P := y.primary.scale j
    have o1 := mul_le_mul_of_nonneg_right x1 m5.le
    have o2 := mul_le_mul_of_nonneg_right x2 m5.le
    have o3 := mul_le_mul_of_nonneg_right z2.le m5.le
    rw [abs_le] at m1 m2 m3
    have s1 := ((sh d.2 d.1 d3).1 d1)
    have i1 : lI + d.2 ≤ lh := by
      have : (lI : ℝ) + d.2 ≤ lh := by linarith [m1.2, m3.1]
      exact_mod_cast this
    obtain ⟨r1, r2, r3, -⟩ := H (lh - d.2) (by omega) (by
      rw [Nat.cast_sub (by omega), add_mul, sub_mul]; linarith [m3.2])
    refine ⟨_, r3 d.1 (by rw [show lh - (lh - d.2) = d.2 by omega]; exact s1), ?_⟩
    rw [Nat.cast_sub r1.le, Nat.cast_sub (by omega)]
    simp only [P2179.spot, Bool.false_eq_true, ite_false]
    rw [abs_le]; constructor <;> linarith [m2.1, m2.2, m3.1, m3.2]
  · have x1 : min η₀ (ε / 2) ≤ η₀ := min_le_left _ _
    have x2 : min η₀ (ε / 2) ≤ ε / 2 := min_le_right _ _
    filter_upwards [key _ (lt_min z0 (half_pos hε)) x1, hS.2 (w + 2 * η₀) (by linarith)] with j ⟨m5, lI, lA, lh, m2, m3, m1, H⟩ sh x d2 d3
    simp only [P2179.low, P2179.high, Bool.false_eq_true, ite_false] at d2 d3
    set η := min η₀ (ε / 2)
    set P := y.primary.scale j
    have o1 := mul_le_mul_of_nonneg_right x1 m5.le
    have o2 := mul_le_mul_of_nonneg_right x2 m5.le
    have o3 := mul_le_mul_of_nonneg_right z2.le m5.le
    rw [abs_le] at m1 m2 m3
    have i1 : lI + x ≤ lA := by
      have : (lI : ℝ) + x ≤ lA := by linarith [m1.2, m2.1]
      exact_mod_cast this
    obtain ⟨r1, r2, r3, ℓ, r4⟩ := H (lA - x) (by omega) (by
      rw [Nat.cast_sub (by omega), add_mul, sub_mul]; linarith [m2.2])
    have hd : ((lh - (lA - x) : ℕ) : ℝ) = lh - (lA - x) := by rw [Nat.cast_sub r2.le, Nat.cast_sub (by omega)]
    have r5 := r3 ℓ r4
    rw [show lA - (lA - x) = x by omega] at r5
    refine ⟨(ℓ, lh - (lA - x)), (sh _ ℓ ?_).2 (by omega) r4, r5, ?_⟩
    · rw [hd]; linarith [m2.1, m3.2]
    · simp only [P2179.spot, Bool.false_eq_true, ite_false]
      rw [hd, abs_le]; constructor <;> linarith [m2.1, m2.2, m3.1, m3.2]

/-- One block. -/
theorem runs_of {b : Block Ω} (S : P1860.Fit y b.ω) (hF : ∀ a, Fine (side (path (nd (surfaceInput y b.ω) a)), life (nd (surfaceInput y b.ω) a))) (R : P2219.Ready (surfaceInput y b.ω)) (e : surfaceInput y b.ω = b.r.1.1) (H : Sweeps y b)
    {p i : ℕ} {a : S12.Address} {c d : P1548.Stop} (hp : b.Spot p i (.sweep a c d)) (hP : Proper b.r.1.1 (.sweep a c d)) {k : ℕ} (hk : k < 2) : Runs y b (i,true,k) (roof b.r.1.1 a) := by
  obtain ⟨s, t, v, h1, h2, h3, hst, ht⟩ := hP
  obtain ⟨_, h, _, hh, f3⟩ := H p i a c d hp s t v h2 h3 h1 hst ht
  obtain ⟨E, -, L', ⟨hE, -, hG⟩, -, -, hS⟩ := f3 ⟨k, hk⟩
  rw [← e] at h1 ⊢
  cases P2219.node R h1
  intro L hL u w h0 huw hw
  obtain rfl := tendsto_nhds_unique hS.1 hL
  have ne : ∀ᵐ c : ℝ, sideOf (nd (surfaceInput y b.ω) a) ⟨k, hk⟩ 0 ≠ c := by simp [ae_iff]
  obtain ⟨x, x1, x2, m1, m2⟩ := P2219.ae_pick ((P2219.ae_sub (R.miss a) E).and (P2219.ae_sub ne E)) huw
  obtain ⟨_, ⟨r, r1, rfl⟩, r2⟩ := (isGLB_lt_iff hG).1 (show E - L' < E - x by linarith)
  obtain ⟨n, T, -, p₁, q₁, σ, a1, a2, hb, -, hσ, hs, hlow, hup, -⟩ := P2219.rises R hst ht hE (h0.trans_lt x1) ⟨r, r1, r2⟩ (m1 ⟨k, hk⟩) m2
  cases P2219.node R a1
  cases P2219.node R a2
  obtain ⟨w', w1, w2⟩ := exists_between (lt_min x2 (show x < E - (sideOf (nd (surfaceInput y b.ω) a) ⟨k, hk⟩ σ - perimOf (nd (surfaceInput y b.ω) (kid a n))) by linarith))
  obtain ⟨w2, w3⟩ := lt_min_iff.1 w2
  obtain ⟨u', u1, u2⟩ := exists_between w1
  exact ⟨u', w', _, _, _, x1.trans u1, u2, w2, follows S (hF a) ht hh hE hS (h0.trans_lt x1) u1 u2 (w2.trans_le hw) hb hσ hs (by linarith) hup⟩

/-- **`P2179.Gap1`.** Both hypotheses are named statements. -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2179.Gap1 := by
  intro Ω _ _ y hy q hq K W hK hKW
  obtain ⟨A, B, x1, y1, z1⟩ := P2221.Gap5_of h1 h3 Ω y hy q hq K W hK hKW
  refine ⟨A ∩ {ω | (P1860.Fit y ω ∧ P2219.Ready (surfaceInput y ω)) ∧ ∀ A, P1644.NodeTyp (P1160.val (y.primary.limit ω) A)}, B,
    x1.and (((P2078.fit h1 h3 hy).and (P2219.ready_ae h1 h3 hy)).and (P2217.fine_ae h1 h3 hy)), y1, fun ω hω r hr e => ?_⟩
  obtain ⟨hA, ⟨S, R⟩, hF⟩ := hω
  have hF' : ∀ a, Fine (side (path (nd (surfaceInput y ω) a)), life (nd (surfaceInput y ω) a)) := fun a => by
    have h := (hF a).1
    have hv : (y.primary.limit ω).tree a = _ := R.facts.tree.node a
    unfold P1160.val at h; rw [hv] at h; exact h
  filter_upwards [z1 ω hA r hr e] with u s c J π ok p i a e' f sp k hk
  exact runs_of (b := ⟨ω,r,u,c,J,π⟩) S hF' R e (s c J π ok) sp (ok.2.2.2.1.proper _ (List.mem_of_getElem? sp.2)) hk

end CriticalFK.P2248
#check (CriticalFK.P2248.Gap1_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2179.Gap1)
#print axioms CriticalFK.P2248.Gap1_of
