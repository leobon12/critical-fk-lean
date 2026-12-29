import CriticalFK.P1771Term
import CriticalFK.P1694Typical
import CriticalFK.P2046Late
import CriticalFK.P593Jump

/-! P2144: the child number i of a node of an entry is the jump of rank i of its path, and up to a time after this jump both sides of the path
have a positive lower bound. For nodes of the limit tree and for the first node of the entry of a stopped caller. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2144
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694 P1624 P1771
open P1294 (RankedJump jumpSize)

/-- Every rank is reached before some time up to which both sides stay long. -/
def Room (w : S12.SidePath) (D : ℝ≥0∞) : Prop := ∀ i, ∃ q : ℝ≥0, P2046.Born w D i q ∧ ∃ c : ℝ, 0 < c ∧ ∀ t < q, ∀ o, c ≤ w t o

theorem size_eq {X : S12.SidePath} (h1 : ∀ t, J X 0 t = 0 ∨ J X 1 t = 0) {t : ℝ≥0} (ht : 0 < t) : jumpSize X t = |G X t| := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  unfold jumpSize
  rw [leftLim_eq_of_tendsto (left_lim h1 ht), sub_sub_cancel, PiLp.norm_single, Real.norm_eq_abs]

theorem size_shift {X Y : S12.SidePath} {θ : ℝ≥0} (hY : ∀ u, Y u = X (θ + u)) {s : ℝ≥0} (hs : 0 < s) : jumpSize Y s = jumpSize X (θ + s) := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have h1 : Tendsto (fun u => θ + u) (𝓝[<] s) (𝓝[<] (θ + s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu using add_lt_add_right hu θ
  have h2 : Tendsto (fun u => Y u) (𝓝[<] s) (𝓝 (Function.leftLim (fun u => X u) (θ + s))) := by
    rw [show (fun u => Y u) = fun u => X (θ + u) from funext hY]
    exact (left_tendsto X (θ + s)).comp h1
  unfold jumpSize
  rw [leftLim_eq_of_tendsto h2, hY]

/-- **Ranks of the children** which are born after the time θ. -/
theorem ranked_of {X Y : S12.SidePath} {l l' : ℝ≥0∞} {θ : ℝ≥0} (h1 : ∀ t, J X 0 t = 0 ∨ J X 1 t = 0) (hY : ∀ u, Y u = X (θ + u))
    (hl : ∀ s : ℝ≥0, (s : ℝ≥0∞) < l' ↔ ((θ + s : ℝ≥0) : ℝ≥0∞) < l) (hlast : ∀ τ : ℝ≥0, G X τ ≠ 0 → (τ : ℝ≥0∞) < l)
    {pos : ℕ → Prop} {p : ℕ → ℝ} {τ : ℕ → ℝ≥0} (K : Kids X θ pos p τ) (hp : StrictAnti p) (k : ℕ) : RankedJump Y l' k (τ k - θ) := by
  have hle : ∀ k, θ + (τ k - θ) = τ k := fun k => add_tsub_cancel_of_le (K.late k).le
  have hpos : ∀ k, 0 < τ k - θ := fun k => tsub_pos_of_lt (K.late k)
  have hs : ∀ s, 0 < s → jumpSize Y s = |G X (θ + s)| := fun s h => by rw [size_shift hY h, size_eq h1 (h.trans_le le_add_self)]
  have hk : ∀ k, jumpSize Y (τ k - θ) = p k := fun k => by rw [hs _ (hpos k), hle, K.size]
  have h0 : ∀ k, 0 < p k := fun k => by rw [K.size]; exact abs_pos.2 (K.jump k)
  have kid : ∀ s, 0 < jumpSize Y s → ∃ j, s = τ j - θ := fun s h => by
    have h2 : 0 < s := pos_iff_ne_zero.2 fun h3 => by rw [h3, P593.size_zero] at h; exact lt_irrefl _ h
    rw [hs s h2] at h
    obtain ⟨j, hj⟩ := K.all (θ + s) (lt_add_of_pos_right θ h2) (abs_pos.1 h)
    exact ⟨j, by rw [hj, add_tsub_cancel_left]⟩
  have hlt : ∀ j, ((τ j - θ : ℝ≥0) : ℝ≥0∞) < l' := fun j => (hl _).2 (by rw [hle]; exact hlast _ (K.jump j))
  have hinj : Function.Injective fun j => τ j - θ := fun i j h => K.inj (by rw [← hle i, ← hle j]; exact congrArg _ h)
  have e : {r : ℝ≥0 | (r : ℝ≥0∞) < l' ∧ jumpSize Y (τ k - θ) < jumpSize Y r} = (fun j => τ j - θ) '' Iio k := by
    ext r
    constructor
    · rintro ⟨-, h2⟩
      obtain ⟨j, rfl⟩ := kid r ((h0 k).trans (hk k ▸ h2))
      rw [hk, hk] at h2
      exact ⟨j, hp.lt_iff_gt.1 h2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hlt j, by dsimp only; rw [hk, hk]; exact hp hj⟩
  refine ⟨hpos k, hlt k, by rw [hk]; exact h0 k, ?_, ?_, fun r _ h2 => ?_⟩
  · rw [e]; exact (finite_Iio k).image _
  · rw [e, ncard_image_of_injective _ hinj]; simp
  · obtain ⟨j, rfl⟩ := kid r (by rw [h2, hk]; exact h0 k)
    rw [hk, hk] at h2
    rw [hp.injective h2]

theorem room_of {w : S12.SidePath} {D : ℝ≥0∞} (h1 : ∀ i, ∃ s, RankedJump w D i s)
    (h2 : ∀ q : ℝ≥0, (q : ℝ≥0∞) < D → ∃ c : ℝ, 0 < c ∧ ∀ t ≤ q, ∀ o, c ≤ w t o) : Room w D := fun i => by
  obtain ⟨s, hs⟩ := h1 i
  obtain ⟨q, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs.2.1
  obtain ⟨c, h5, h6⟩ := h2 q h4
  exact ⟨q, ⟨s, hs, by exact_mod_cast h3⟩, c, h5, fun t ht => h6 t ht.le⟩

theorem low {t : S12.PrimaryInput} (hp : Proper t) {a : S12.Address} {v} (hv : t a = .inr v) (q : ℝ≥0) (hq : (q : ℝ≥0∞) < life v) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ≤ q, ∀ o, c ≤ path v s o := by
  have one : ∀ o : Fin 2, ∃ c > 0, ∀ s ≤ q, c ≤ path v s o := fun o => by
    have hc : Continuous fun u : E2 => u o := by fun_prop
    refine away (w := fun s => path v s o) (fun s => ?_) (fun s hs => ?_) q (fun s hs => (hp.alive a v hv s (lt_of_le_of_lt (by exact_mod_cast hs) hq) o).1)
      fun s hs h0 => (hp.alive a v hv s (lt_of_le_of_lt (by exact_mod_cast hs) hq) o).2 h0
    · exact (hc.tendsto _).comp (continuousWithinAt_Ioi_iff_Ici.1 ((path v).cadlag.isRightContinuous s))
    · rw [left_coord _ hs]
      exact (hc.tendsto _).comp (left_tendsto (path v) s)
  obtain ⟨c, c1, c2⟩ := one 0
  obtain ⟨c', c3, c4⟩ := one 1
  refine ⟨min c c', lt_min c1 c3, fun s hs o => ?_⟩
  fin_cases o
  exacts [(min_le_left _ _).trans (c2 s hs), (min_le_right _ _).trans (c4 s hs)]

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

theorem anti (r : Run c P x m t C) (a : S12.Address) : StrictAnti fun k => nodePerimeter (t (P873.child a k)) := by
  obtain ⟨H, g, hF⟩ := r.base
  have h := perims_anti g hF r.fine a
  have e : (fun k => nodePerimeter (t (P873.child a k))) = fun k => P594.perimOf (t (P873.child a k)) := by
    funext k
    obtain ⟨w, hw, -⟩ := r.fine.good.node (P873.child a k)
    exact perim_node _ (by rw [hw]; rfl)
  rw [e]; exact h

theorem last (r : Run c P x m t C) (hv : t a = .inr v) (τ : ℝ≥0) (h : G (path v) τ ≠ 0) : (τ : ℝ≥0∞) < life v := by
  have hN := node_good r hv
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_iff_lt_toReal τ.2 hN.life_top).2 (hN.last τ h)

/-- **Nodes of the limit tree.** -/
theorem node_room (r : Run c P x m t C) (K : Known t) (hv : t a = .inr v) : Room (path v) (life v) := by
  obtain ⟨τ, T⟩ := kids_of r hv
  exact room_of (fun i => ⟨_, ranked_of (θ := 0) (K.route a v hv).one (fun u => by rw [zero_add]) (fun s => by rw [zero_add]) (last r hv) T (anti r a) i⟩)
    fun q hq => low K.proper hv q hq

/-- **The first node of the entry of a stopped caller.** -/
theorem site_room (S : Site c P x m t C i e s a v b ι θ) (K : Known t) {w} (hw : C.2.2 b ι [] = .inr w) : Room (path w) (life w) := by
  obtain ⟨τ, T⟩ := kids_after S hw
  have hN : life v ≠ ⊤ := (node_good S.ctx.run S.ctx.node).life_top
  have hl : ∀ s : ℝ≥0, (s : ℝ≥0∞) < life w ↔ ((θ + s : ℝ≥0) : ℝ≥0∞) < life v := fun s => by
    rw [(S.head hw).2.2.2.2, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (sub_pos.2 S.early)]
    refine Iff.trans ?_ (ENNReal.ofReal_lt_iff_lt_toReal (θ + s).2 hN).symm
    change _ ↔ ((θ + s : ℝ≥0) : ℝ) < _
    rw [NNReal.coe_add]
    constructor <;> intro h <;> linarith
  refine room_of (fun i => ⟨_, ranked_of (K.route a v S.ctx.node).one (route S hw) hl (last S.ctx.run S.ctx.node) T
    ((anti S.ctx.run a).comp_strictMono (Nat.nth_strictMono (after_infinite S))) i⟩) fun q hq => ?_
  obtain ⟨d, h1, h2⟩ := low K.proper S.ctx.node _ ((hl q).1 hq)
  exact ⟨d, h1, fun r hr o => by rw [route S hw]; exact h2 _ (add_le_add_right hr θ) o⟩

end
end CriticalFK.P2144
#print axioms CriticalFK.P2144.site_room
