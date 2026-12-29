import CriticalFK.P2177Ring
import CriticalFK.P1996Match
import CriticalFK.P2066Side
import CriticalFK.P2067Names
import CriticalFK.P966Cut

/-! P2177, part 4 (deterministic): what a request reads is what its part says (`stop_from`, `stop_to`), and equal parts have equal sizes: the window of the path of a passage (`passage_path`), the sides of an end (`end_sides`),
perimeter times fraction of an arc (`slice_same`, `central_same`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2177
open I01 S08 P1153 P1374 P966 P598 P1548
open K13 (Visit)
open P1996 (span)
open P2036 (nd)
open P1995 (TreeName Picks)
open P2067 (CutAt JumpIs TreeFine ringPath)
open P2148 (Link Ring tt)

variable {v v' : SurfaceInput} {q : MosaicRequests} {u : MosaicMarks} {A a a' : S12.Address}

theorem jump_only (F : TreeFine v) {j n i : ℕ} {k : Fin 2} {s : ℝ≥0} (h : JumpIs v q u j A a n k s) (h' : ReadsJump v q u.2 A a j i) : BornAt v a i k s := by
  obtain ⟨r, f, ε, h1, -, h3, h4, h5, h6⟩ := h
  obtain ⟨r', f', ε', g1, -, g3, g4⟩ := h'
  cases h1.symm.trans g1
  cases h3.symm.trans g3
  rwa [← P2067.picks_unique F (by exact_mod_cast h4) h5 g4]

theorem stop_from (F : TreeFine v) {t : MosaicTime} {e : Stop} {s : ℝ≥0} (h : CutAt v q u A a true t s) (h' : ReadsFrom v q u A a t e) : e.At v a s := by
  cases t <;> cases e <;> simp only [ReadsFrom] at h'
  · exact ⟨NNReal.coe_injective (h.1.trans h'.2.2), NNReal.coe_injective (h.1.trans h'.2.2) ▸ h.2.1, NNReal.coe_injective (h.1.trans h'.2.2) ▸ h.2.2⟩
  · exact h.2
  · obtain ⟨-, n, k, h⟩ := h; exact ⟨k, jump_only F h h'⟩

theorem stop_to (F : TreeFine v) {t : MosaicTime} {e : Stop} {s : ℝ≥0} (h : CutAt v q u A a false t s) (h' : ReadsTo v q u A a t e) : e.At v a s := by
  cases t <;> cases e <;> simp only [ReadsTo] at h'
  · exact ⟨NNReal.coe_injective (h.1.trans h'.2.2), NNReal.coe_injective (h.1.trans h'.2.2) ▸ h.2.1, NNReal.coe_injective (h.1.trans h'.2.2) ▸ h.2.2⟩
  · obtain ⟨-, n, k, h⟩ := h; exact ⟨k, jump_only F h h'⟩

theorem cut_pos {t : MosaicTime} {e : Cut} (h : ReadsCut u t e) : mosaicTime u t = e.pos := by
  cases t <;> cases e <;> simp only [ReadsCut] at h
  · exact h.2.2
  · rfl
  · rfl

theorem path_ext {w w' : S12.SidePath} (h : ∀ r, w r = w' r) : w = w' := by
  cases w; cases w'; congr 1; exact funext h

/-- **Equal passages have the same window of the side path.** The child which is born at the end t need not lie in W: the window ends with the left limit. -/
theorem passage_path {W : Set ℂ} {s t s' : ℝ≥0} (hv : nodeAt v a = some (nd v a)) (hv' : nodeAt v' a' = some (nd v' a')) (h : SamePassage .marks W v a s t v' a' s') (hst : s < t) (hin : span v a s t ⊆ pt '' W) :
    cutPath (path (nd v a)) s t = cutPath (path (nd v' a')) s' (s' + (t - s)) := by
  obtain ⟨p, p', h1, h2, -, -, -, -, -, -, h3⟩ := h
  cases Option.some.inj (hv.symm.trans h1)
  cases Option.some.inj (hv'.symm.trans h2)
  have ht : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  have key : ∀ w < t - s, path (nd v a) (s + w) - path (nd v a) s = path (nd v' a') (s' + w) - path (nd v' a') s' := fun w hw => by
    ext k
    have key := h3 k 0 w bot_le hw.le fun i r r1 r2 hb => (P1996.kid_span hb (lt_add_of_pos_right s r1) (((add_lt_add_iff_left s).2 (r2.trans_lt hw)).trans_eq ht)).trans hin
    rw [add_zero, add_zero] at key; exact key
  have lim : lft (path (nd v a)) t - path (nd v a) s = lft (path (nd v' a')) (s' + (t - s)) - path (nd v' a') s' := by
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
    refine tendsto_nhds_unique ((lft_tendsto _ t).sub_const _) ?_
    have g : Tendsto (fun r : ℝ≥0 => s' + (r - s)) (𝓝[<] t) (𝓝[<] (s' + (t - s))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((Continuous.tendsto (by fun_prop) t)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with r h4 h5
      exact (add_lt_add_iff_left s').2 (tsub_lt_tsub_right_of_le (le_of_lt h5) h4)
    refine (((lft_tendsto _ _).comp g).sub_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with r h4 h5
    have := key (r - s) (tsub_lt_tsub_right_of_le (le_of_lt h5) h4)
    rw [add_tsub_cancel_of_le (le_of_lt h5)] at this
    exact this.symm
  refine path_ext fun w => ?_
  show cutFun _ s t w = cutFun _ s' (s' + (t - s)) w
  unfold cutFun
  by_cases hw : w < t - s
  · rw [ite_eq_left (by rw [← ht]; exact (add_lt_add_iff_left s).2 hw), ite_eq_left ((add_lt_add_iff_left s').2 hw)]
    exact key w hw
  · rw [ite_eq_right (by rw [← ht]; exact fun h => hw ((add_lt_add_iff_left s).1 h)), ite_eq_right fun h => hw ((add_lt_add_iff_left s').1 h)]
    exact lim

/-- Equal ends have the same sides at their begin. -/
theorem end_sides {s s' : ℝ≥0} (hv : nodeAt v a = some (nd v a)) (hv' : nodeAt v' a' = some (nd v' a')) (h : SameEnd .marks v a s v' a' s') (ha : P2067.Alive v a s) (k : Fin 2) :
    path (nd v a) s k = path (nd v' a') s' k := by
  obtain ⟨p, p', h1, h2, -, -, -, -, h3, -⟩ := h
  cases Option.some.inj (hv.symm.trans h1)
  cases Option.some.inj (hv'.symm.trans h2)
  obtain ⟨p, h4, h5⟩ := ha
  cases Option.some.inj (hv.symm.trans h4)
  have := h3 k 0 (by rwa [add_zero])
  rwa [add_zero, add_zero] at this

variable {W : Window} {r r' : Full} {V V' : S12.Address → Visit}

/-- **Equal slices have equal lengths.** -/
theorem slice_same (L : Link W (tt r) (tt r') V V') {i i' : ℕ} {e f e' f' : Cut} (h : SamePart (points W) r r' (.slice a i e f) (.slice a' i' e' f')) (hin : body r (.slice a i e f) ⊆ pt '' points W)
    (hp : ∃ c, nodeAt r.1.1 (kid a i) = some c ∧ c.2.1 = true) (h0 : 0 ≤ e.pos) (h1 : e.pos ≤ f.pos) (h2 : f.pos ≤ 1) (h0' : 0 ≤ e'.pos) (h1' : e'.pos ≤ f'.pos) (h2' : f'.pos ≤ 1) :
    P594.perimOf (r.1.1.1 (kid a i)) * (f.pos - e.pos) = P594.perimOf (r'.1.1.1 (kid a' i')) * (f'.pos - e'.pos) := by
  obtain ⟨-, hs, hc, -, -, hA⟩ := h
  obtain ⟨c, c1, c2⟩ := hp
  have g1 := L.one.good.signs (kid a i)
  have g2 := L.two.good.signs (kid a' i')
  have g3 := Prod.mk.inj (Option.some.inj ((g1.symm.trans hs).trans g2))
  have pos : (V (kid a i)).positive = true := by
    rw [show nodeAt (tt r).1 (kid a i) = some c from c1, Option.map_some] at g1
    exact (Prod.mk.inj (Option.some.inj g1)).1.symm.trans c2
  have hA := hA 0 1 le_rfl zero_le_one le_rfl
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hA
  have hin : arc r (kid a i) e.pos f.pos ⊆ pt '' points W := hin
  rw [P2148.arc_eq L.one.good] at hA hin
  rw [P2148.arc_eq L.two.good] at hA
  refine ring_length L ⟨pos, g3.1.symm.trans pos, ?_, ?_, hc, g3.2, ?_⟩ h0 h1 h2 h0' h1' h2' hA hin
  · exact ⟨fun k => absurd k (P1855.kid_ne _ _).1, fun k => absurd k (P1855.kid_ne _ _).1⟩
  · exact ⟨fun k => absurd k (P1855.kid_ne _ _).2, fun k => absurd k (P1855.kid_ne _ _).2⟩
  · exact ⟨_, P2082.ring_mem L.one.good pos e.pos, hin (mem_image_of_mem _ (left_mem_Icc.2 h1))⟩

/-- **The same for the central ring.** -/
theorem central_same (L : Link W (tt r) (tt r') V V') {e f e' f' : Cut} (h : SamePart (points W) r r' (.central e f) (.central e' f')) (hin : body r (.central e f) ⊆ pt '' points W)
    (h0 : 0 ≤ e.pos) (h1 : e.pos ≤ f.pos) (h2 : f.pos ≤ 1) (h0' : 0 ≤ e'.pos) (h1' : e'.pos ≤ f'.pos) (h2' : f'.pos ≤ 1) :
    P594.perimOf (r.1.1.1 []) * (f.pos - e.pos) = P594.perimOf (r'.1.1.1 []) * (f'.pos - e'.pos) := by
  obtain ⟨-, -, hA⟩ := h
  have hA := hA 0 1 le_rfl zero_le_one le_rfl
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hA
  have hin : arc r [] e.pos f.pos ⊆ pt '' points W := hin
  rw [P2148.arc_eq L.one.good] at hA hin
  rw [P2148.arc_eq L.two.good] at hA
  have pos := L.one.good.tour.tour.blue.positive
  obtain ⟨b', R⟩ := P2148.ring_partner L pos ⟨_, P2082.ring_mem L.one.good pos e.pos, hin (mem_image_of_mem _ (left_mem_Icc.2 h1))⟩
  obtain rfl := R.nil.1 rfl
  exact ring_length L R h0 h1 h2 h0' h1' h2' hA hin

end CriticalFK.P2177
#print axioms CriticalFK.P2177.passage_path
#print axioms CriticalFK.P2177.slice_same
#print axioms CriticalFK.P2177.central_same
