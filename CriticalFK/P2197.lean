import CriticalFK.P2197Route
import CriticalFK.P2200Pass
import CriticalFK.P2024Place
import CriticalFK.P2024Plan
import CriticalFK.P2079
import CriticalFK.K19

/-! P2197: **`P2024.Gap6`** (`Gap6_of`): sweep number k of a block is a caller between two times, its entries are the children born between, and the parts of the piece tell their order. A child which is born exactly at a rational fraction u lies in no part up to u and is not cut off
before: both sides of the last clause are false, so no null event is needed. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2197
open I01 S08 P1153 P966 P1772 P1624 P2024 P2178 P2199 P2200
open P598 (nodeAt sideOf perimOf lifeOf signOf kid core BornAt below')
open P1996 (Spot limitOf cutTime span kidsIn)
open P1997 (Placed)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks} {C : ChartCut c} {N : ℕ} {l : ℕ → Spot}

theorem below_nil (d : S12.Address) : below' d [] = d := by
  unfold P598.below'; split_ifs with h <;> simp [h]

/-- The entries of the sweep number k do not depend on the first sizes. -/
theorem own_eq (N k : ℕ) : sweepOwn x c b z k = {i | Owned (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) b k i} := by
  ext i
  exact (P1471.shift_ev (Q := fun j => (blockDiskAt (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) i).2.1 = true ∧
    (blockDiskAt (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) i).2.2.1 = k) N).symm

/-- What an entry which stands at d shows. -/
theorem stands_shown (S : P1860.Fit x z.1) (R : P1997.Ready x c z C N) {i : ℕ} {d : S12.Address} (st : Stands (surfaceInput x z.1).1 C b i d) :
    limitOf MosaicPiece.part x c b z (.inl (i,[])) = core .marks (surfaceInput x z.1) d ∧ Shown (surfaceInput x z.1) (entryTrees C b i []) d ∧
      (rootPositive (entryTrees C b) i ↔ (nd (surfaceInput x z.1) d).2.1 = true) ∧ rootPerimeter (entryTrees C b) i = perimOf (nd (surfaceInput x z.1) d) := by
  have F := P2066.facts_of S
  obtain ⟨h1, h2⟩ := stands_entry S R st (C.2.1 (some b) i) []
  rw [below_nil] at h1 h2
  rw [F.node_at d] at h1
  change nodeBare (entryTrees C b i []) = _ at h1
  refine ⟨h2, ?_⟩
  have hp : rootPerimeter (entryTrees C b) i = perimOf (nd (surfaceInput x z.1) d) := by
    change P1624.nodePerimeter (normalTree _ (C.2.2 (some b) i) []) = _
    rw [normal_perimeter _ _ (by rw [st.tree R.run, P1696.perimOf_root]; exact size_pos R.run d), st.tree R.run, P1696.perimOf_root, F.perim]
  cases hT : entryTrees C b i [] with
  | inl u => rw [hT] at h1; cases h1
  | inr w =>
    rw [hT] at h1
    have h3 := bare_sign (Option.some.inj h1)
    refine ⟨⟨w, _, rfl, F.node_at d, h3⟩, ?_, hp⟩
    unfold rootPositive
    rw [hT]
    exact iff_of_eq (congrArg (fun q : Bool × Bool => q.1 = true) h3)

/-- **One sweep at one sample.** -/
theorem place_of (O : P2111.Ok x z.1) (R : P1997.Ready x c z C N) (H : Placed x c b z l) (hc : c.Separable) {k r : ℕ} (hk : (compiledLayout c b).sweeps[k]? = some r) {C₀ : ℝ} {ζ : ℝ≥0} {τ : ℕ → ℝ≥0} {σ : ℕ → Fin 2}
    (I : IsRoute C₀ (sweepOwn x c b z k) (rootPositive (entryTrees C b)) (rootPerimeter (entryTrees C b)) ζ (C.1.2.2 r) τ σ) :
    (∃ (l : S12.Address) (s₀ : ℝ≥0) (q : S12.PrimaryNode) (m : ℕ → ℕ), nodeAt (surfaceInput x z.1) l = some q ∧ 0 < ζ ∧ ((s₀ + ζ : ℝ≥0) : ℝ≥0∞) ≤ lifeOf q ∧ InjOn m (sweepOwn x c b z k) ∧
      (∀ i ∈ sweepOwn x c b z k, BornAt (surfaceInput x z.1) l (m i) (σ i) (s₀ + τ i)) ∧ (∀ j k' u, BornAt (surfaceInput x z.1) l j k' u → s₀ < u → u < s₀ + ζ → ∃ i ∈ sweepOwn x c b z k, m i = j) ∧
      ∀ i ∈ sweepOwn x c b z k, limitOf MosaicPiece.part x c b z (.inl (i,[])) = core .marks (surfaceInput x z.1) (kid l (m i)) ∧ Shown (surfaceInput x z.1) (entryTrees C b i []) (kid l (m i))) ∧
    ∀ p, SweepAt c b k p → ∀ u : ℚ, 0 < u → u < 1 → ∀ i ∈ sweepOwn x c b z k,
      (limitOf MosaicPiece.part x c b z (.inl (i,[])) ⊆ limitOf MosaicPiece.part x c b z (.inr (p,0,u)) ↔ (τ i : ℝ) < u * ζ) := by
  have S := O.fit
  have F := P2066.facts_of S
  obtain ⟨n, i₀, A, t, t', e1, e2, rfl⟩ := P2079.row_sweep (b := b) ⟨_, _, _, R.run.real 0⟩ (List.mem_of_getElem? hk)
  have own := P1997.own_kids R H e1 e2
  obtain ⟨⟨q, n1, hst, al⟩, h1, h2, hF⟩ := H.sweep n i₀ A t t' e1 e2
  obtain ⟨a₁, v₁, s₁, t₁, hv₁, -, -, -, d2, hf₁, t1, t2⟩ := P1997.window_at R.track R.run e2
  obtain ⟨u1, u2⟩ := h1.shift N
  obtain ⟨-, u3⟩ := h2.shift N
  generalize l n = w at *
  obtain ⟨a, s, e⟩ := w
  dsimp only at n1 hst al u1 u2 u3 hF
  obtain rfl : q = nd (surfaceInput x z.1) a := Option.some.inj (n1.symm.trans (F.node_at a))
  obtain rfl : a₁ = a := P1772.same R.run (((hf₁.and u1).mono fun j hj => hj.1.symm.trans hj.2).frequently)
  obtain rfl : v₁ = nd (surfaceInput x z.1) a₁ := Sum.inr.inj (hv₁.symm.trans (F.tree.node _))
  obtain rfl : s₁ = s := NNReal.eq (tendsto_nhds_unique t1 u2)
  obtain rfl : t₁ = e := NNReal.eq (tendsto_nhds_unique t2 u3)
  rw [d2] at I
  rw [own_eq N] at I ⊢
  set W := {i | Owned (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) b k i}
  -- the duration
  have hend : s₁ + ζ = t₁ := route_life I hst fun u _ h4 => by
    obtain ⟨i, g, θ, h5, h6, h7⟩ := P2080.birth O a₁ h4 al
    exact ⟨θ, h6, h7, (F.jump_of h5).1⟩
  have hζ : 0 < ζ := pos_iff_ne_zero.2 fun h => hst.ne (by rw [← hend, h, add_zero])
  -- the child behind an entry, with its time and side
  have main : ∀ i, ∃ m, i ∈ W → Stands (surfaceInput x z.1).1 C b i (kid a₁ m) ∧ BornAt (surfaceInput x z.1) a₁ m (σ i) (s₁ + τ i) := fun i => by
    by_cases hi : i ∈ W
    swap
    · exact ⟨0, fun h => absurd h hi⟩
    obtain ⟨d, st⟩ := owned_stands R.run hk hi
    have hd := (owned_iff R.run hk st).1 hi
    rw [own] at hd
    obtain ⟨m, g, θ, rfl, hb, h3, h4⟩ := hd
    refine ⟨m, fun _ => ⟨st, ?_⟩⟩
    obtain ⟨-, -, hpos, hper⟩ := stands_shown S R st
    have h0 := (I.inside i hi).1
    have hin := route_in I hi
    have hp : 0 < perimOf (nd (surfaceInput x z.1) (kid a₁ m)) := hper ▸ I.size i hi
    refine ⟨_, _, n1, F.node_at _, hp, lt_of_lt_of_le h0 le_add_self, (ENNReal.coe_lt_coe.2 hin).trans al, ?_⟩
    -- the jump of the side
    have hV := route_jump I hi
    rw [cut_jump h0 hin] at hV
    have h5 := ((by fun_prop : Continuous fun y : E2 => y (σ i)).tendsto _).comp (lft_tendsto (path (nd (surfaceInput x z.1) a₁)) (s₁ + τ i))
    have h6 : lft (path (nd (surfaceInput x z.1) a₁)) (s₁ + τ i) (σ i) = sideOf (nd (surfaceInput x z.1) a₁) (σ i) (s₁ + τ i) +
        if (nd (surfaceInput x z.1) (kid a₁ m)).2.1 = true then -perimOf (nd (surfaceInput x z.1) (kid a₁ m)) else perimOf (nd (surfaceInput x z.1) (kid a₁ m)) := by
      have h7 := congrArg (fun y : E2 => y (σ i)) hV
      simp only [V, PiLp.sub_apply, PiLp.single_apply, ite_true, signed, hper] at h7
      change path (nd (surfaceInput x z.1) a₁) (s₁ + τ i) (σ i) - _ = _ at h7
      change _ = path (nd (surfaceInput x z.1) a₁) (s₁ + τ i) (σ i) + _
      by_cases h8 : (nd (surfaceInput x z.1) (kid a₁ m)).2.1 = true
      · rw [ite_eq_left (hpos.2 h8)] at h7; rw [ite_eq_left h8]; linarith
      · rw [ite_eq_right (mt hpos.1 h8)] at h7; rw [ite_eq_right h8]; linarith
    rw [← h6]
    exact h5
  choose m hm using main
  have place : ∀ i ∈ W, limitOf MosaicPiece.part x c b z (.inl (i,[])) = core .marks (surfaceInput x z.1) (kid a₁ (m i)) := fun i hi => (stands_shown S R (hm i hi).1).1
  refine ⟨⟨a₁, s₁, _, m, n1, hζ, by rw [hend]; exact al.le, fun i hi i' hi' h => ?_, fun i hi => (hm i hi).2, fun j k' u h3 h4 h5 => ?_, fun i hi => ⟨place i hi, (stands_shown S R (hm i hi).1).2.1⟩⟩, ?_⟩
  · have h3 := (hm i hi).1
    rw [h] at h3
    exact h3.inj R.run (hm i' hi').1
  · have h6 : kid a₁ j ∈ P1693.Own (surfaceInput x z.1).1 (C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i₀)) := by
      rw [own]; exact ⟨j, k', u, rfl, h3, h4, hend ▸ h5⟩
    obtain ⟨i, st⟩ := own_stands R.run (List.mem_of_getElem? hk) h6
    have hi : i ∈ W := (owned_iff R.run hk st).2 h6
    have h7 := (hm i hi).1.unique R.run st
    rw [P2066.kid_child, P2066.kid_child] at h7
    exact ⟨i, hi, P1696.child_inj h7⟩
  · rintro p ⟨i₁, A₁, r₁, r₂, g1, g2, g3⟩ u hu0 hu1 i hi
    obtain rfl : i₀ = i₁ := P878.rank_injective MosaicRequest.isSweep e2 g2 rfl rfl (Option.some.inj (hk.symm.trans g3))
    obtain rfl : n = p := K19.place_unique hc e1 g1
    have e0 : cutTime s₁ t₁ 0 = s₁ := by simp [cutTime]
    have h3 := (P2078.limits_of S _ _ _ _).1 (hF 0 u (by rw [max_self, min_eq_left hu1.le]; exact hu0))
    rw [e0, min_eq_left hu1.le] at h3
    have h3 : limitOf MosaicPiece.part x c b z (.inr (n,0,u)) = span (surfaceInput x z.1) a₁ s₁ (cutTime s₁ t₁ u) := h3
    have hb := (hm i hi).2
    have h4 : s₁ + τ i < cutTime s₁ t₁ u ↔ (τ i : ℝ) < u * ζ := by
      rw [← NNReal.coe_lt_coe, P1996.cut_real hst, max_eq_left hu0.le, ← hend]
      push_cast
      rw [add_sub_cancel_left, add_lt_add_iff_left]
    rw [place i hi, h3, ← h4]
    refine (core_iff O).trans ⟨?_, fun h => ⟨_, _, hb, lt_add_of_pos_right _ (I.inside i hi).1, h⟩⟩
    rintro ⟨g, θ, h5, -, h6⟩
    rwa [P2080.once O hb h5]

/-- **The task.** -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P2024.Gap6 := by
  intro κ Ω _ x T F L hb c hc _
  have := P599.Cut.markLaw_sfinite
  have hO : ∀ᵐ z ∂allChartMeasure x.primary c, P2111.Ok x z.1 := ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P2111.ok_ae h1 h3 hC h9 hb.1))
  filter_upwards [hO, P1997.ready_ae h1 h3 hb hc, P1997.placed_ae h1 h3 hb.1 c] with z O ⟨N, R⟩ H b k r hk C₀ ζ τ σ I
  obtain ⟨l, H⟩ := H b
  exact place_of O R H hc hk I

end CriticalFK.P2197
#check (CriticalFK.P2197.Gap6_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S02.T1_1 → CriticalFK.S08.P5_9 → CriticalFK.P2024.Gap6)
#print axioms CriticalFK.P2197.Gap6_of
