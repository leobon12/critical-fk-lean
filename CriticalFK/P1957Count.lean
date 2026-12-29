import CriticalFK.P1923Plan
import CriticalFK.P1790Jump
import CriticalFK.P593Jump

/-! P1957: the number of large jumps of a path up to a time is locally constant in path, time and size, away from the sizes of jumps;
and for the path of a word it is the number of large moves. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1957
open I01 P1402 P1923

/-- Direction of a jump: up or down. -/
def sgn (up : Bool) : ℝ := if up then 1 else -1

/-- Number of jumps up to the time d, beyond θ in the given direction, both sides counted. -/
def num (x : S12.SidePath) (d θ : ℝ) (up : Bool) : ℕ :=
  {q : Fin 2 × ℝ≥0 | (q.2 : ℝ) ≤ d ∧ θ < sgn up * leap x q.1 q.2}.ncard

theorem sgn_abs (up : Bool) (u : ℝ) : |sgn up * u| = |u| := by cases up <;> simp [sgn]

theorem leap_zero (x : S12.SidePath) (a : Fin 2) : leap x a 0 = 0 := by
  unfold leap
  rw [leftLim_eq_of_isBot (fun _ => zero_le), sub_self]

theorem leap_vec (x : S12.SidePath) (a : Fin 2) {t : ℝ≥0} (ht : 0 < t) : leap x a t = P1695.leap x t a := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hc : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u a := by fun_prop
  have h := leftLim_eq_of_tendsto ((hc.tendsto _).comp (P1790.left_tendsto x t))
  unfold leap P1695.leap
  rw [PiLp.sub_apply]
  congr 1

theorem leap_le (x : S12.SidePath) (a : Fin 2) (t : ℝ≥0) : |leap x a t| ≤ P1294.jumpSize x t := by
  rcases eq_or_ne t 0 with rfl | h
  · rw [leap_zero, abs_zero]; exact P593.size_nonneg _ _
  rw [leap_vec x a (pos_iff_ne_zero.2 h)]
  exact PiLp.norm_apply_le (P1695.leap x t) a

/-- Near paths have near jumps on each side. -/
theorem leap_close {x z : S12.SidePath} {l : ℝ≥0 ≃o ℝ≥0} {K : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t ≤ K, dist (z (l t)) (x t) ≤ ε)
    (a : Fin 2) {t : ℝ≥0} (ht : t ≤ K) : |leap z a (l t) - leap x a t| ≤ 2 * ε := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [show l 0 = 0 from l.map_bot, leap_zero, leap_zero, sub_self, abs_zero]; positivity
  have hp : 0 < t := pos_iff_ne_zero.2 h0
  have hq : 0 < l t := by
    have := l.strictMono hp
    rwa [show l 0 = 0 from l.map_bot] at this
  rw [leap_vec z a hq, leap_vec x a hp, ← PiLp.sub_apply]
  refine (PiLp.norm_apply_le (P1695.leap z (l t) - P1695.leap x t) a).trans ?_
  rw [← dist_eq_norm]
  exact P1790.leap_near h hp ht

/-- Large jumps keep a distance from the forbidden size and from the end. -/
theorem margin (x : S12.SidePath) {d θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : ∀ a (t : ℝ≥0), (t : ℝ) ≤ d → |leap x a t| ≠ θ₀)
    (h2 : ∀ a (t : ℝ≥0), (t : ℝ) = d → |leap x a t| < θ₀) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ δ < θ₀ / 2 ∧ ∀ a (t : ℝ≥0), (t : ℝ) ≤ d + 1 → θ₀ / 2 < |leap x a t| →
      ((t : ℝ) ≤ d → δ < abs (|leap x a t| - θ₀) ∧ (θ₀ < |leap x a t| → t < d - δ)) ∧ (d < t → d + δ < t) := by
  have hf : {q : Fin 2 × ℝ≥0 | (q.2 : ℝ) ≤ d + 1 ∧ θ₀ / 2 < |leap x q.1 q.2|}.Finite := by
    refine ((finite_univ (α := Fin 2)).prod (P593.finite_big x (Real.toNNReal (d + 1)) (half_pos h0))).subset ?_
    rintro ⟨a, t⟩ ⟨h3, h4⟩
    exact ⟨mem_univ _, NNReal.le_toNNReal_of_coe_le h3, h4.trans_le (leap_le x a t)⟩
  have small : ∀ u : ℝ, 0 < u → ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < u := fun u hu =>
    (gt_mem_nhds hu).filter_mono nhdsWithin_le_nhds
  have key : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ {q : Fin 2 × ℝ≥0 | (q.2 : ℝ) ≤ d + 1 ∧ θ₀ / 2 < |leap x q.1 q.2|},
      ((q.2 : ℝ) ≤ d → δ < abs (|leap x q.1 q.2| - θ₀) ∧ (θ₀ < |leap x q.1 q.2| → q.2 < d - δ)) ∧ (d < q.2 → d + δ < q.2) := by
    refine hf.eventually_all.2 ?_
    rintro ⟨a, t⟩ -
    dsimp only
    refine Filter.Eventually.and ?_ ?_
    · by_cases ht : (t : ℝ) ≤ d
      · filter_upwards [small _ (abs_pos.2 (sub_ne_zero.2 (h1 a t ht))),
          (if hb : θ₀ < |leap x a t| then (small (d - t) (sub_pos.2 (lt_of_le_of_ne ht fun he => (h2 a t he).not_gt hb))).mono fun _ h _ => h
            else Eventually.of_forall fun δ => by exact fun h => absurd h hb : ∀ᶠ δ : ℝ in 𝓝[>] 0, θ₀ < |leap x a t| → δ < d - t)] with δ e1 e2 _
        exact ⟨e1, fun h => by linarith [e2 h]⟩
      · exact Eventually.of_forall fun δ h => absurd h ht
    · by_cases ht : d < t
      · filter_upwards [small _ (sub_pos.2 ht)] with δ e _
        linarith
      · exact Eventually.of_forall fun δ h => absurd h ht
  obtain ⟨δ, e1, e2, e3, e4⟩ := (key.and ((small 1 one_pos).and ((small _ (half_pos h0)).and self_mem_nhdsWithin))).exists
  exact ⟨δ, e4, e2, e3, fun a t h3 h4 => e1 (a, t) ⟨h3, h4⟩⟩

/-- **The number of large jumps is locally constant.** -/
theorem num_near (x : S12.SidePath) {d θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : ∀ a (t : ℝ≥0), (t : ℝ) ≤ d → |leap x a t| ≠ θ₀)
    (h2 : ∀ a (t : ℝ≥0), (t : ℝ) = d → |leap x a t| < θ₀) :
    ∃ η, 0 < η ∧ ∀ᶠ z in 𝓝 x, ∀ (d' θ : ℝ) (up : Bool), |d' - d| < η → |θ - θ₀| < η → num z d' θ up = num x d θ₀ up := by
  obtain ⟨δ, hδ, hδ1, hδ2, H⟩ := margin x h0 h1 h2
  refine ⟨δ / 4, by positivity, ?_⟩
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 (tendsto_id (α := S12.SidePath) (x := 𝓝 x)) (δ / 4)
    (by positivity) (Real.toNNReal (d + 1))] with z hz d' θ up hd hθ
  obtain ⟨l, l1, l2⟩ := hz
  have l2 : ∀ t ≤ Real.toNNReal (d + 1), dist (z (l t)) (x t) ≤ δ / 4 := l2
  have hd := abs_lt.1 hd
  have hθ := abs_lt.1 hθ
  have near : ∀ a (t : ℝ≥0), (t : ℝ) ≤ d + 1 → |sgn up * leap z a (l t) - sgn up * leap x a t| ≤ δ / 2 := fun a t ht => by
    rw [← mul_sub, sgn_abs]
    exact (leap_close (by positivity) l2 a (NNReal.le_toNNReal_of_coe_le ht)).trans (by linarith)
  unfold num
  rw [← ncard_image_of_injective {q : Fin 2 × ℝ≥0 | (q.2 : ℝ) ≤ d ∧ θ₀ < sgn up * leap x q.1 q.2} (f := Prod.map (id : Fin 2 → Fin 2) l) (Function.injective_id.prodMap l.injective)]
  congr 1
  ext ⟨a, u⟩
  obtain ⟨t, rfl⟩ := l.surjective u
  have ht := abs_le.1 (l1 t)
  have hmem : (a, l t) ∈ Prod.map (id : Fin 2 → Fin 2) l '' {q : Fin 2 × ℝ≥0 | (q.2 : ℝ) ≤ d ∧ θ₀ < sgn up * leap x q.1 q.2} ↔
      ((t : ℝ) ≤ d ∧ θ₀ < sgn up * leap x a t) := by
    constructor
    · rintro ⟨⟨b, v⟩, h3, h4⟩
      simp only [Prod.map_apply, id, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact h3
    · exact fun h => ⟨(a, t), h, rfl⟩
  rw [hmem]
  change ((l t : ℝ≥0) : ℝ) ≤ d' ∧ θ < sgn up * leap z a (l t) ↔ _
  constructor
  · rintro ⟨h3, h4⟩
    have ht1 : (t : ℝ) ≤ d + δ / 2 := by linarith [ht.1, hd.2]
    have hn := abs_le.1 (near a t (by linarith))
    have hle := le_abs_self (sgn up * leap x a t)
    rw [sgn_abs] at hle
    obtain ⟨h5, h6⟩ := H a t (by linarith) (by linarith [hn.2, hθ.1])
    have htd : (t : ℝ) ≤ d := by
      by_contra hc
      linarith [h6 (not_le.1 hc)]
    refine ⟨htd, ?_⟩
    obtain ⟨h7, -⟩ := h5 htd
    have hpos : 0 < sgn up * leap x a t := by linarith [hn.2, hθ.1]
    have he : |leap x a t| = sgn up * leap x a t := by rw [← sgn_abs up, abs_of_pos hpos]
    rw [he] at h7
    rcases lt_abs.1 h7 with h8 | h8
    · linarith
    · linarith [hn.2, hθ.1]
  · rintro ⟨h3, h4⟩
    have hn := abs_le.1 (near a t (by linarith))
    have he : |leap x a t| = sgn up * leap x a t := by rw [← sgn_abs up, abs_of_pos (h0.trans h4)]
    obtain ⟨h5, -⟩ := H a t (by linarith) (by rw [he]; linarith)
    obtain ⟨h7, h8⟩ := h5 h3
    rw [he] at h7 h8
    rw [abs_of_pos (sub_pos.2 h4)] at h7
    exact ⟨by linarith [h8 h4, ht.2, hd.1], by linarith [hn.1, hθ.2]⟩

end CriticalFK.P1957
