import CriticalFK.P1192Near
import CriticalFK.P1192Regular

/-! P1192: convergence of the scaled data of one entry; the limit header as a function of the labels. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1192
open I01 P564

theorem mode_labels (g : EntryFrame) (w : World) : (g.mode w).2.2.1 = g.labels w := by
  unfold EntryFrame.mode EntryFrame.labels
  split_ifs with a b b
  · rfl
  · rfl
  · exact absurd b.1 a
  · rfl

theorem mode_order (g : EntryFrame) (w : World) : (g.mode w).2.2.2 = orderOf (g.mode w).2.2.1 := by
  unfold EntryFrame.mode
  split_ifs <;> rfl

/-- The mode reads only the pool and the coin of g. -/
theorem mode_congr {g : EntryFrame} {w v : World} (h2 : w.2 = v.2)
    (h1 : g.present = true → g.fresh = false → w.1 g.pool = v.1 g.pool) : g.mode w = g.mode v := by
  have : g.labels w = g.labels v := by
    funext k
    unfold EntryFrame.labels
    split_ifs with q
    · rw [h1 q.1 q.2]
    · rfl
  unfold EntryFrame.mode
  rw [h2, this]

theorem SizeNear.mono {ε δ : ℝ} (h : ε ≤ δ) {a b : Unit ⊕ ℝ} (hs : SizeNear ε a b) : SizeNear δ a b := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [SizeNear] at hs ⊢
  linarith

section
variable {X : Type*} {l : Filter X} {W V : X → World} {w : World} {g : EntryFrame}

theorem frame_tendsto (hg : g.present = true → g.fresh = false → g.Arc) (hw : Avoids g w)
    (hW : Tendsto W l (𝓝 w)) : Tendsto (fun x => g.mode (W x)) l (𝓝 (g.mode w)) ∧
      Tendsto (fun x => g.extra (W x)) l (𝓝 (g.extra w)) := by
  have h2 := labels_tend hg hw hW
  refine ⟨mode_tendsto hg hw hW (.of_forall fun x => ⟨rfl,rfl⟩) ?_ fun x => mode_order _ _,?_⟩
  · simpa only [mode_labels] using h2
  · refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun k => tendsto_nhds_of_eventually_eq ?_)
      tendsto_const_nhds
    simpa only [mode_labels] using h2.inside (labels_le hg w) k

/-- **One entry.** Data which are close to g converge to their limit, at good labels. -/
theorem entry_tendsto {e : X → EntryMode × Option ℕ} {P : X → ℝ}
    (hg : g.present = true → g.fresh = false → g.Arc) (hw : Avoids g w) (hW : Tendsto W l (𝓝 w))
    (hV2 : ∀ x, (W x).2 = (V x).2)
    (hV1 : g.present = true → g.fresh = false → ∀ x, (W x).1 g.pool = (V x).1 g.pool)
    (hc : ∀ x, (e x).1.2.1.2 = (V x).2 g.coin)
    (ho : ∀ x, (e x).1.2.2.2 = orderOf (e x).1.2.2.1)
    (hf : ∀ x, (e x).1.1 = true → ∀ k, (e x).1.2.2.1 k = .inl ())
    (h : ∀ n : ℕ, ∀ᶠ x in l, EntryNear (1 / ((n:ℝ) + 1)) n (P x) (V x) (e x) g) :
    Tendsto (fun x => (e x).1) l (𝓝 (g.mode w)) ∧
      Tendsto (fun x => scaledSize (P x) (e x).2) l (𝓝 g.scaled) ∧
      Tendsto (fun x => fixedExtra (e x).1) l (𝓝 (g.extra w)) := by
  have hm : ∀ x, g.mode (W x) = g.mode (V x) := fun x => mode_congr (hV2 x) fun a b => hV1 a b x
  have hlab : LabelsTend l (fun x => (e x).1.2.2.1) (g.labels w) := by
    intro k ε hε
    by_cases q : g.present = true ∧ g.fresh = false
    · obtain ⟨b1,b2⟩ := (hw q.1 q.2).1 k
      let δ := min (ε / 2) (min (|w.1 g.pool k - g.lo| / 2) (|w.1 g.pool k - g.hi| / 2))
      have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos (abs_pos.2 (sub_ne_zero.2 b1)))
        (half_pos (abs_pos.2 (sub_ne_zero.2 b2))))
      obtain ⟨n0,hn0⟩ := exists_nat_one_div_lt hδ
      let n := max n0 (k+1)
      have hn : 1 / ((n:ℝ) + 1) < δ := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by have : (n0:ℝ) ≤ n := by exact_mod_cast le_max_left _ _
            linarith)) hn0
      have d1 : δ ≤ ε / 2 := min_le_left _ _
      have d2 : δ ≤ |w.1 g.pool k - g.lo| / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have d3 : δ ≤ |w.1 g.pool k - g.hi| / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have t : Tendsto (fun x => (W x).1 g.pool k) l (𝓝 (w.1 g.pool k)) :=
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto w).comp hW) g.pool) k
      filter_upwards [h n, labels_tend hg hw hW k (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.1 t δ hδ] with x x1 x2 x3
      rw [Real.dist_eq] at x3
      have e0 : (W x).1 g.pool k = (V x).1 g.pool k := congrFun (hV1 q.1 q.2 x) k
      rw [e0] at x3
      have key : ∀ u, 2 * δ ≤ |w.1 g.pool k - u| → 1 / ((n:ℝ) + 1) ≤ |(V x).1 g.pool k - u| :=
        fun u hu => by
          have := abs_sub_le (w.1 g.pool k) ((V x).1 g.pool k) u
          rw [abs_sub_comm (w.1 g.pool k) ((V x).1 g.pool k)] at this
          linarith
      have x4 := x1.2.2.1 k (Nat.lt_of_succ_le (le_max_right _ _)) (key _ (by linarith))
        (key _ (by linarith))
      rw [← hm, mode_labels] at x4
      have x5 := x4.trans x2
      rcases hab : (e x).1.2.2.1 k with a | a <;> rcases hb : g.labels w k with b | b <;>
        rw [hab, hb] at x5 <;> simp only [LabelNear] at x5 ⊢
      exact ⟨by linarith [x5.1],x5.2⟩
    · have hl : g.labels w k = .inl () := by simp only [EntryFrame.labels, q, ite_false]
      filter_upwards [h 0] with x x1
      have : (g.mode (V x)).1 = true := by
        unfold EntryFrame.mode
        split_ifs with a
        · by_contra hb
          exact q ⟨a,Bool.eq_false_iff.2 hb⟩
        · rfl
      rw [hl, hf x (x1.1.trans this) k]
      trivial
  have hsmall : ∀ ε > (0:ℝ), ∃ n : ℕ, 1 / ((n:ℝ) + 1) < ε := fun ε hε => exists_nat_one_div_lt hε
  refine ⟨mode_tendsto hg hw hW ?_ hlab ho,tendsto_size fun ε hε => ?_,?_⟩
  · filter_upwards [h 0] with x hx
    rw [hm]
    refine ⟨hx.1,Prod.ext hx.2.1.1 ?_⟩
    by_cases a : g.present = true
    · rw [hc]; simp only [EntryFrame.mode, EntryFrame.signs, a, ite_true]
    · rw [hx.2.1.2 (Bool.eq_false_iff.2 a)]; simp only [EntryFrame.mode, a]; rfl
  · obtain ⟨n,hn⟩ := hsmall ε hε
    filter_upwards [h n] with x hx
    exact hx.2.2.2.1.mono hn.le
  · refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun k => tendsto_nhds_of_eventually_eq ?_)
      (Tendsto.prodMk_nhds (tendsto_real fun ε hε => ?_) (tendsto_real fun ε hε => ?_))
    · simpa only [mode_labels] using hlab.inside (labels_le hg w) k
    · obtain ⟨n,hn⟩ := hsmall ε hε
      filter_upwards [h n] with x hx
      exact hx.2.2.2.2.1.trans hn
    · obtain ⟨n,hn⟩ := hsmall ε hε
      filter_upwards [h n] with x hx
      exact hx.2.2.2.2.2.trans hn

end

/-! ### The limit header -/

theorem place_measurable (g : EntryFrame) : Measurable g.place :=
  Measurable.ite measurableSet_Ioo ((measurable_id.sub_const _).const_mul _ |>.const_add _)
    measurable_const

theorem frame_mode_measurable (g : EntryFrame) : Measurable g.mode := by
  have hc : Measurable fun w : World => g.signs w.2 :=
    measurable_const.prodMk ((measurable_pi_apply g.coin).comp measurable_snd)
  have hl : ∀ k, Measurable fun w : World => g.place (w.1 g.pool k) := fun k =>
    (place_measurable g).comp
      ((measurable_pi_apply k).comp ((measurable_pi_apply g.pool).comp measurable_fst))
  by_cases a : g.present = true
  swap
  · have : g.mode = fun _ => freshMode := by
      funext w; simp only [EntryFrame.mode, a]; rfl
    rw [this]; exact measurable_const
  by_cases b : g.fresh = false
  · have : g.mode = fun w => (g.fresh,g.signs w.2,(fun k => .inr (g.place (w.1 g.pool k))),
        fun n => .inr (if g.place (w.1 g.pool n.unpair.1) ≤ g.place (w.1 g.pool n.unpair.2)
          then 0 else 1)) := by
      funext w
      have hw : g.labels w = fun k => .inr (g.place (w.1 g.pool k)) := by
        funext k; simp only [EntryFrame.labels, a, b, and_self, ite_true]
      simp only [EntryFrame.mode, hw, a, ite_true]
      rfl
    rw [this]
    refine measurable_const.prodMk (hc.prodMk (Measurable.prodMk
      (measurable_pi_iff.2 fun k => measurable_inr.comp (hl k))
      (measurable_pi_iff.2 fun n => measurable_inr.comp ?_)))
    exact Measurable.ite (measurableSet_le (hl _) (hl _)) measurable_const measurable_const
  · have : g.mode = fun w => (g.fresh,g.signs w.2,(fun _ => .inl ()),fun _ => .inl ()) := by
      funext w
      have hw : g.labels w = fun _ => .inl () := by
        funext k; exact ite_eq_right fun h => b h.2
      simp only [EntryFrame.mode, hw, a, ite_true]
      rfl
    rw [this]
    exact measurable_const.prodMk (hc.prodMk (measurable_const.prodMk measurable_const))

theorem frame_extra_measurable (g : EntryFrame) : Measurable g.extra := by
  have h0 : Measurable fun r : ℝ => decide (r < 1) := measurable_to_bool (by
    convert measurableSet_Iio (a := (1:ℝ)) using 1
    ext
    simp)
  have h1 : Measurable insideLabel := measurable_fun_sum measurable_const h0
  exact (measurable_pi_iff.2 fun k => h1.comp ((measurable_pi_apply k).comp (measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (frame_mode_measurable g)))))).prodMk measurable_const

/-- The header of a family of frames. -/
def limitHeader (n : ℕ) (G : Option (Fin n) → ℕ → EntryFrame) (w : World) : ScaledHeader :=
  (((fun b i => if h : b < n then (G (some ⟨b,h⟩) i).mode w else freshMode,
    fun i => (G none i).mode w),fun i => (G none i).scaled),fun i => (G none i).extra w)

theorem limitHeader_measurable (n : ℕ) (G : Option (Fin n) → ℕ → EntryFrame) :
    Measurable (limitHeader n G) := by
  refine ((Measurable.prodMk (measurable_pi_iff.2 fun b => measurable_pi_iff.2 fun i => ?_)
    (measurable_pi_iff.2 fun i => frame_mode_measurable _)).prodMk measurable_const).prodMk
      (measurable_pi_iff.2 fun i => frame_extra_measurable _)
  by_cases h : b < n
  · simp only [h, dite_true]; exact frame_mode_measurable _
  · simp only [h, dite_false]; exact measurable_const

/-- The same frame with another name of the coin. -/
def EntryFrame.withCoin (g : EntryFrame) (k : Option ℕ × ℕ) : EntryFrame := { g with coin := k }

/-- Closeness does not depend on the coins. -/
theorem near_withCoin {ε P : ℝ} {K : ℕ} {w : World} {e : EntryMode × Option ℕ} {g : EntryFrame}
    (k : Option ℕ × ℕ) (h : EntryNear ε K P w e g) : EntryNear ε K P w e (g.withCoin k) := by
  obtain ⟨pr,fr,po,co,si,pl,lo,hi,st,sl⟩ := g
  cases pr <;> exact h

/-- No entry at all. -/
def noFrame : EntryFrame := ⟨false,true,false,(none,0),0,[],0,0,0,0⟩

theorem noFrame_regular (n : ℕ) (w : World) : RegularHeader (limitHeader n (fun _ _ => noFrame) w) :=
  fun _ => .inl rfl

#print axioms entry_tendsto
#print axioms limitHeader_measurable
end CriticalFK.P1192
