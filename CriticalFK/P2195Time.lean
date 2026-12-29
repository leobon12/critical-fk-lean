import CriticalFK.P2024Defs
import CriticalFK.P2079
import CriticalFK.P1771

/-! P2195, part 1: a route which is the path of a caller l after the time s₀, with the perimeters and signs of later children of l, has the births of these children as its times and sides, and ends with l (`route_spot`).
The clauses `jump`, `dense` and `inside` of `IsRoute` are enough. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2195
open I01 P1153 P1624
open P2036 (nd)
open P598 (BornAt)
open P873 (child)
open P2079 (Steps per)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {K : S12.Address → ℕ → ℕ → ℕ} {θ : S12.Address → ℕ → ℝ≥0}
  {l : S12.Address} {s₀ : ℝ≥0} {m : ℕ → ℕ} {C : ℝ} {pos : ℕ → Prop} {p : ℕ → ℝ} {ζ : ℝ≥0} {Y : S12.SidePath} {τ : ℕ → ℝ≥0} {σ : ℕ → Fin 2}

theorem shift_left (s : ℝ≥0) {t : ℝ≥0} : Tendsto (fun u => s + u) (𝓝[<] t) (𝓝[<] (s + t)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu using add_lt_add_right hu s

/-- The left limit of the caller at a time of the route. -/
theorem left_at (h : IsRoute C univ pos p ζ Y τ σ) {X : S12.SidePath} (hY : ∀ u, Y u = X (s₀ + u)) (k : ℕ) :
    Function.leftLim (fun u => X u) (s₀ + τ k) = X (s₀ + τ k) - EuclideanSpace.single (σ k) (signed (pos k) (p k)) := by
  have : (𝓝[<] τ k).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, (h.inside k (mem_univ _)).1⟩
  have h1 := h.jump k (mem_univ _)
  rw [show (fun u => Y u) = fun u => X (s₀ + u) from funext hY, hY] at h1
  exact tendsto_nhds_unique ((P1694.left_tendsto X (s₀ + τ k)).comp (shift_left s₀)) h1

theorem jump_at (h : IsRoute C univ pos p ζ Y τ σ) {X : S12.SidePath} (hY : ∀ u, Y u = X (s₀ + u)) (k : ℕ) : G X (s₀ + τ k) = signed (pos k) (p k) := by
  have h0 : 0 < s₀ + τ k := add_pos_of_nonneg_of_pos zero_le (h.inside k (mem_univ _)).1
  unfold G
  rw [P1694.left_tot X h0, left_at h hY k]
  unfold tot
  have e : (EuclideanSpace.single (σ k) (signed (pos k) (p k)) : EuclideanSpace ℝ (Fin 2)) 0 + (EuclideanSpace.single (σ k) (signed (pos k) (p k)) : EuclideanSpace ℝ (Fin 2)) 1 =
      signed (pos k) (p k) := by
    generalize σ k = i
    fin_cases i <;> simp
  rw [PiLp.sub_apply, PiLp.sub_apply]
  linarith

/-- **Births from the route.** -/
theorem route_births (S : P1860.Fit x ω) (h : IsRoute C univ pos p ζ Y τ σ) (hY : ∀ u, Y u = path (nd (surfaceInput x ω) l) (s₀ + u)) (hp : ∀ k, p k = per x ω (child l (m k)))
    (hs : ∀ k, pos k ↔ (nd (surfaceInput x ω) (child l (m k))).2.1 = true) (k : ℕ) : BornAt (surfaceInput x ω) l (m k) (σ k) (s₀ + τ k) := by
  have F := P2066.facts_of S
  have hpk := h.size k (mem_univ _)
  have h0 : 0 < s₀ + τ k := add_pos_of_nonneg_of_pos zero_le (h.inside k (mem_univ _)).1
  have hj := jump_at h hY k
  have hne : G (path (nd (surfaceInput x ω) l)) (s₀ + τ k) ≠ 0 := by
    rw [hj]; unfold signed; split_ifs
    · exact hpk.ne'
    · exact neg_ne_zero.2 hpk.ne'
  have hper : P598.perimOf (nd (surfaceInput x ω) (child l (m k))) = p k := (F.perim _).trans (hp k).symm
  refine ⟨_, _, F.node_at l, by rw [P2066.kid_child]; exact F.node_at _, by rw [hper]; exact hpk, h0, F.tree.last l _ hne, ?_⟩
  have h1 := ((by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u (σ k)).tendsto _).comp (P1694.left_tendsto (path (nd (surfaceInput x ω) l)) (s₀ + τ k))
  rw [left_at h hY k] at h1
  refine h1.trans (le_of_eq (congrArg 𝓝 (Eq.symm ?_)))
  rw [hper, PiLp.sub_apply, PiLp.single_apply, ite_eq_left rfl]
  unfold signed
  by_cases hk : pos k
  · rw [ite_eq_left ((hs k).1 hk), ite_eq_left hk]; exact (sub_eq_add_neg _ _).symm
  · rw [ite_eq_right fun h' => hk ((hs k).2 h'), ite_eq_right hk, sub_neg_eq_add]; rfl

/-- **The end of the route is the end of the caller.** -/
theorem route_end (S : P1860.Fit x ω) (T : Steps x ω K θ) (h : IsRoute C univ pos p ζ Y τ σ) (hb : ∀ k, BornAt (surfaceInput x ω) l (m k) (σ k) (s₀ + τ k))
    (hm : ∀ j k u, BornAt (surfaceInput x ω) l j k u → s₀ < u → ∃ k, m k = j) : 0 < ζ ∧ life (nd (surfaceInput x ω) l) = ((s₀ + ζ : ℝ≥0) : ℝ≥0∞) := by
  have F := P2066.facts_of S
  have hζ : 0 < ζ := (h.inside 0 (mem_univ _)).1.trans (h.inside 0 (mem_univ _)).2
  have hfin : life (nd (surfaceInput x ω) l) ≠ ⊤ := F.tree.top l
  have hlast : ∀ k, ((s₀ + τ k : ℝ≥0) : ℝ≥0∞) < life (nd (surfaceInput x ω) l) := fun k => F.tree.last l _ (F.jump_of (hb k)).1
  refine ⟨hζ, ?_⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0, (Λ : ℝ≥0∞) = life (nd (surfaceInput x ω) l) := ⟨_, ENNReal.coe_toNNReal hfin⟩
  rw [← hΛ] at hlast ⊢
  refine congrArg _ (le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_))
  · obtain ⟨j, h1, -⟩ := (P2079.births_infinite S T l hlt (by rw [← hΛ]; simp)).nonempty
    obtain ⟨k', hk'⟩ := (T.born S (a := l) (m := j)).2 rfl
    obtain ⟨k, rfl⟩ := hm j k' _ hk' (le_self_add.trans_lt h1)
    have h2 := (T.born S).1 ⟨_, hb k⟩
    rw [← h2] at h1
    exact lt_asymm h1 (add_lt_add_right (h.inside k (mem_univ _)).2 s₀)
  · have h1 : Λ - s₀ < ζ := by
      rcases le_total s₀ Λ with h2 | h2
      · exact (tsub_lt_iff_left h2).2 hlt
      · rwa [tsub_eq_zero_of_le h2]
    obtain ⟨k, -, h2, -⟩ := h.dense _ h1 _ h1
    have h3 : s₀ + τ k < Λ := ENNReal.coe_lt_coe.1 (hlast k)
    exact lt_asymm h3 (lt_add_of_tsub_lt_left h2)

end CriticalFK.P2195
