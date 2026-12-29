import CriticalFK.P2187Spots
import CriticalFK.P2114Plan

/-! P2187: `P2114.Gap4`, the readings converge. The cases of the induction which use another spot (`Env.fall`, `Env.stay`, `Env.born`), the induction and the assembly. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2187
open S08 I01 P598 P1645 P2069 P2114 P2110
open P965 (IsCut rimLen sourceAt targetAt innerBefore)
open P1153 (path)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω]

theorem fall_side (s : F14.Side) (L T r : ℝ) : ∃ k : ℤ, fall s L T r = (if s = .left then T - r else r - T) + k * L := by
  cases s <;> simp only [fall, fallLeft, fallRight, ite_true, reduceCtorEq, ite_false] <;> split_ifs
  exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩]

theorem fall_in {s : F14.Side} {L T r : ℝ} (hT : T ∈ Ioo 0 L) (hr : r ∈ Icc 0 L) (hne : r ≠ T) : fall s L T r ∈ Ioo 0 L := by
  obtain ⟨h1, h2⟩ := hT
  obtain ⟨h3, h4⟩ := hr
  cases s <;> simp only [fall, fallLeft, fallRight] <;> split_ifs with h <;> constructor <;>
    first | linarith | (have := lt_of_le_of_ne (not_lt.1 h) hne; linarith) | (have := lt_of_le_of_ne (not_lt.1 h) hne.symm; linarith)

namespace Env
variable {x : RawSurfaceData Ω} {h : ℕ} {ω : Ω} {u : MosaicMarks} (E : Env x h ω u) {A b : S12.Address} {l : Loc}
include E

/-- One case of the induction. -/
def Goal (_ : Env x h ω u) (f : Spot) : Prop := ∀ A l, Often x h ω u f A l → ∃ b V, Placed x h ω u f A l b V

theorem fall {f : Spot} (ih : E.Goal f) (s : F14.Side) : E.Goal (.fall s f) := by
  intro A l H
  have key : ∀ {j y}, Reads (stages x h (ω,u) j) (.fall s f) A l y → l = .side s .start ∧ (stages x h (ω,u) j).Explored A ∧ ∃ y', Reads (stages x h (ω,u) j) f A .rim y' ∧
      y = (if s = .left then targetAt (x.primary.finite j ω) A - 1 - y' else y' - targetAt (x.primary.finite j ω) A - 1) % rimLen (x.primary.finite j ω) A := fun {j y} hy => by
    cases hy with
    | fall_left a1 a2 => exact ⟨rfl, a1, _, a2, rfl⟩
    | fall_right a1 a2 => exact ⟨rfl, a1, _, a2, rfl⟩
  obtain ⟨j₀, y₀, hy₀⟩ := H.exists
  obtain ⟨rfl, hA, -⟩ := key hy₀
  obtain ⟨b, V, F⟩ := ih A .rim (H.mono fun j ⟨y, hy⟩ => by obtain ⟨-, -, y', h1, -⟩ := key hy; exact ⟨y', h1⟩)
  have hf := F.follows
  have hP := E.perim_pos b
  have one : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 1 / x.primary.scale j ≤ ε := fun ε hε => ((tendsto_const_nhds.div_atTop E.scale).eventually_lt_const hε).mono fun _ h => h.le
  by_cases ht : f = .target
  · subst ht
    refine ⟨b, _, hf, .aim (E.node b), fun ε hε => ?_, fun hn => (by cases hn), fun _ n => E.known_up b n (E.known_perim b)⟩
    filter_upwards [ev_of (E.rim_lim hf) (half_pos hε), one _ (half_pos hε), (E.rim_lim hf).eventually_const_lt hP, E.scale.eventually_gt_atTop 0] with j q1 q2 q3 q4 y hy
    obtain ⟨-, -, y', h1, rfl⟩ := key hy
    have h2 : y' = targetAt (x.primary.finite j ω) A := by cases h1; rfl
    subst h2
    have h3 : 0 < rimLen (x.primary.finite j ω) A := by exact_mod_cast (div_pos_iff_of_pos_right q4).1 q3
    have h4 : (if s = .left then targetAt (x.primary.finite j ω) A - 1 - targetAt (x.primary.finite j ω) A else targetAt (x.primary.finite j ω) A - targetAt (x.primary.finite j ω) A - 1) = -1 := by split_ifs <;> ring
    have h5 : (-1 : ℤ) % rimLen (x.primary.finite j ω) A = rimLen (x.primary.finite j ω) A - 1 := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> omega
    rw [h4, h5]
    push_cast
    have q5 : 0 < 1 / x.primary.scale j := by positivity
    rw [sub_div]
    rw [abs_le] at q1 ⊢
    constructor <;> linarith [q1.1, q1.2]
  · have hl : f ≠ .loose := by
      rintro rfl
      obtain ⟨-, -, y', h1, -⟩ := key hy₀
      cases h1 with | loose h2 => exact h2.1 hA
    obtain ⟨hV, hk⟩ := F.rim rfl
    have hk := hk ht hl
    have hne : V ≠ aimOf (nd (surfaceInput x ω) b) := fun e => E.aim_new b (e ▸ hk)
    have hin := fall_in (s := s) (E.aim_mem b) hV hne
    obtain ⟨k, e⟩ := fall_side s (perimOf (nd (surfaceInput x ω) b)) (aimOf (nd (surfaceInput x ω) b)) V
    refine ⟨b, _, hf, .fall (E.node b) F.reads hne, fun ε hε => ?_, fun hn => (by cases hn), fun _ n => ?_⟩
    · have h1 := mod_unif E.scale (R := fun j y => Reads (stages x h (ω,u) j) f A .rim y)
        (z := fun j y' => if s = .left then targetAt (x.primary.finite j ω) A - 1 - y' else y' - targetAt (x.primary.finite j ω) A - 1)
        (ζ := if s = .left then aimOf (nd (surfaceInput x ω) b) - V else V - aimOf (nd (surfaceInput x ω) b)) (fun δ hδ => by
          filter_upwards [F.conv (δ/4) (by positivity), ev_of (E.target_lim hf) (show 0 < δ/4 by positivity), one (δ/4) (by positivity), E.scale.eventually_gt_atTop 0] with j q1 q2 q3 q4 y hy
          have q1 := q1 y hy
          have q5 : 0 < 1 / x.primary.scale j := by positivity
          split_ifs <;> push_cast <;> rw [sub_div, sub_div] <;> rw [abs_le] at q1 q2 ⊢ <;> constructor <;> linarith [q1.1, q1.2, q2.1, q2.2])
        (E.rim_lim hf) (-k) (by rw [e]; push_cast; ring) hin.1 hin.2 ε hε
      filter_upwards [h1] with j q1 y hy
      obtain ⟨-, -, y', h2, rfl⟩ := key hy
      exact q1 y' h2
    · rw [e]
      have h1 := E.known_up b n hk
      have h2 := E.aim_up b n
      refine add_mem ?_ (mul_mem (intCast_mem _ k) (E.known_up b n (E.known_perim b)))
      split_ifs
      · exact sub_mem h2 h1
      · exact sub_mem h1 h2

theorem stay {f : Spot} (ih : E.Goal f) (t' : Tick) : E.Goal (.stay t' f) := by
  intro A l H
  have key : ∀ {j y}, Reads (stages x h (ω,u) j) (.stay t' f) A l y → ∃ s, l = .side s t' ∧ (stages x h (ω,u) j).IsTick A t' ∧ Reads (stages x h (ω,u) j) f A (.side s (timeAt f)) y ∧
      y ≤ P965.low (x.primary.finite j ω) A (min ((stages x h (ω,u) j).tick (timeAt f)) ((stages x h (ω,u) j).tick t')) (max ((stages x h (ω,u) j).tick (timeAt f)) ((stages x h (ω,u) j).tick t')) s := fun {j y} hy => by
    cases hy with | stay a1 a2 a3 =>
      obtain ⟨rfl, -⟩ := side_tick a2
      exact ⟨_, rfl, a1, a2, a3⟩
  obtain ⟨j₀, y₀, hy₀⟩ := H.exists
  obtain ⟨s, rfl, k1, k2, -⟩ := key hy₀
  have key' : ∀ {j y}, Reads (stages x h (ω,u) j) (.stay t' f) A (.side s t') y → Reads (stages x h (ω,u) j) f A (.side s (timeAt f)) y ∧
      y ≤ P965.low (x.primary.finite j ω) A (min ((stages x h (ω,u) j).tick (timeAt f)) ((stages x h (ω,u) j).tick t')) (max ((stages x h (ω,u) j).tick (timeAt f)) ((stages x h (ω,u) j).tick t')) s := fun {j y} hy => by
    obtain ⟨s', e, -, a2, a3⟩ := key hy
    cases e
    exact ⟨a2, a3⟩
  obtain ⟨b, V, F⟩ := ih A (.side s (timeAt f)) (H.mono fun j ⟨y, hy⟩ => ⟨y, (key' hy).1⟩)
  have hf := F.follows
  obtain ⟨T, b1, c1, d1⟩ := E.tick hf (side_tick k2).2
  obtain ⟨T', b2, c2, d2⟩ := E.tick hf k1
  have near : ∀ {T T'}, IsCut h A T → IsCut h A T' → (∃ᶠ j in atTop, ∃ y : ℤ, Reads (stages x h (ω,u) j) f A (.side s (timeAt f)) y ∧ y ≤ P965.low (x.primary.finite j ω) A (stepAt (stages x h (ω,u) j) A T) (stepAt (stages x h (ω,u) j) A T') s) →
      V ≤ lowLim (path (nd (surfaceInput x ω) b)) s (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T)) (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T')) := fun {T T'} hT hT' H' => by
    refine le_lim (P := x.primary.scale) (R := fun j y w => ∃ y' : ℤ, y = y' ∧ Reads (stages x h (ω,u) j) f A (.side s (timeAt f)) y' ∧ w = P965.low (x.primary.finite j ω) A (stepAt (stages x h (ω,u) j) A T) (stepAt (stages x h (ω,u) j) A T') s) ?_ ?_
    · refine (H'.and_eventually (E.scale.eventually_gt_atTop 0)).mono fun j ⟨⟨y, q1, q2⟩, q3⟩ => ⟨y, _, ⟨y, rfl, q1, rfl⟩, ?_⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast q2) q3.le
    · intro ε hε
      filter_upwards [F.conv ε hε, ev_of (E.low_lim hf s hT hT') hε] with j q1 q2 y w ⟨y', e1, e2, e3⟩
      subst e1; subst e3
      exact ⟨q1 y' e2, q2⟩
  refine ⟨b, V, hf, .stay (E.node b) c1 c2 F.reads ?_, fun ε hε => (F.conv ε hε).mono fun j q y hy => q y (key' hy).1, fun hn => (by cases hn), fun _ => F.side (by simp)⟩
  have split : (∃ᶠ j in atTop, (∃ y, Reads (stages x h (ω,u) j) (.stay t' f) A (.side s t') y) ∧ (stages x h (ω,u) j).tick (timeAt f) ≤ (stages x h (ω,u) j).tick t') ∨
      ∃ᶠ j in atTop, (∃ y, Reads (stages x h (ω,u) j) (.stay t' f) A (.side s t') y) ∧ (stages x h (ω,u) j).tick t' ≤ (stages x h (ω,u) j).tick (timeAt f) :=
    frequently_or_distrib.1 (H.mono fun j hj => (le_total _ _).imp (fun h => ⟨hj, h⟩) fun h => ⟨hj, h⟩)
  rcases split with H' | H'
  · refine .inl ⟨E.order hf b1 b2 ((H'.and_eventually (d1.and d2)).mono fun j ⟨⟨_, q1⟩, q2, q3⟩ => by rwa [q2, q3] at q1), near b1 b2 ((H'.and_eventually (d1.and d2)).mono fun j ⟨⟨⟨y, hy⟩, q1⟩, q2, q3⟩ => ?_)⟩
    obtain ⟨a1, a2⟩ := key' hy
    rw [min_eq_left q1, max_eq_right q1, q2, q3] at a2
    exact ⟨y, a1, a2⟩
  · refine .inr ⟨E.order hf b2 b1 ((H'.and_eventually (d1.and d2)).mono fun j ⟨⟨_, q1⟩, q2, q3⟩ => by rwa [q2, q3] at q1), near b2 b1 ((H'.and_eventually (d1.and d2)).mono fun j ⟨⟨⟨y, hy⟩, q1⟩, q2, q3⟩ => ?_)⟩
    obtain ⟨a1, a2⟩ := key' hy
    rw [min_eq_right q1, max_eq_left q1, q2, q3] at a2
    exact ⟨y, a1, a2⟩

theorem born {f : Spot} (ih : E.Goal f) (i : ℕ) : E.Goal (.born i f) := by
  intro A l H
  have key : ∀ {j y}, Reads (stages x h (ω,u) j) (.born i f) A l y → l = .rim ∧ ∃ r z e s k y', (mosaicRequests h)[i]? = some r ∧ r.isJump = true ∧
      P965.BornAt (x.primary.finite j ω) (x.primary.scale j) h u r.address A i z e ∧ e.step = .bridge s k ∧ Reads (stages x h (ω,u) j) f r.address (.side s (.first i)) y' ∧
      ((z.frame.sideList s).length : ℤ) - k ≤ y' ∧ y' ≤ (z.frame.sideList s).length ∧ y = if s = .left then ((z.frame.sideList s).length : ℤ) - 1 - y' else y' - ((z.frame.sideList s).length - k) := fun {j y} hy => by
    cases hy with
    | born_left a1 a2 a3 a4 a5 a6 => obtain ⟨r, b1, rfl, b3⟩ := a1; exact ⟨rfl, r, _, _, .left, _, _, b1, b3, a2, a3, a4, a5, a6, rfl⟩
    | born_right a1 a2 a3 a4 a5 a6 => obtain ⟨r, b1, rfl, b3⟩ := a1; exact ⟨rfl, r, _, _, .right, _, _, b1, b3, a2, a3, a4, a5, a6, rfl⟩
  obtain ⟨j₀, y₀, hy₀⟩ := H.exists
  obtain ⟨rfl, r, _, _, _, _, _, hr, hj, -⟩ := key hy₀
  obtain ⟨b, hf⟩ := E.owner hr
  obtain ⟨g, n, s, τ, L, F⟩ := E.kid hr hj hf
  obtain rfl : g = false := by
    obtain ⟨j, ⟨y, hy⟩, q⟩ := (H.and_eventually (F.bridge 1 one_pos)).exists
    obtain ⟨-, r', z, e, s', k, y', a1, a2, a3, a4, -⟩ := key hy
    cases hr.symm.trans a1
    exact (q _ _ _ _ a3.1 a4).1
  -- what a reading is, from some size on
  have see : ∀ᶠ j in atTop, ∀ y, Reads (stages x h (ω,u) j) (.born i f) A .rim y → ∃ z e k y', P965.BornAt (x.primary.finite j ω) (x.primary.scale j) h u r.address A i z e ∧ e.step = .bridge s k ∧
      Reads (stages x h (ω,u) j) f r.address (.side s (.first i)) y' ∧ ((z.frame.sideList s).length : ℤ) - k ≤ y' ∧ y' ≤ (z.frame.sideList s).length ∧
      y = if s = .left then ((z.frame.sideList s).length : ℤ) - 1 - y' else y' - ((z.frame.sideList s).length - k) := by
    filter_upwards [F.bridge 1 one_pos] with j q y hy
    obtain ⟨-, r', z, e, s', k, y', a1, a2, a3, a4, a5⟩ := key hy
    cases hr.symm.trans a1
    obtain ⟨-, rfl, -⟩ := q _ _ _ _ a3.1 a4
    exact ⟨z, e, k, y', a3, a4, a5⟩
  have hf' := E.child_name F (A' := A) ((H.and_eventually see).mono fun j ⟨⟨y, hy⟩, q⟩ => by
    obtain ⟨z, e, k, y', a1, -⟩ := q y hy
    exact ⟨z, e, a1⟩)
  obtain ⟨b', V, G⟩ := ih r.address (.side s (.first i)) ((H.and_eventually see).mono fun j ⟨⟨y, hy⟩, q⟩ => by
    obtain ⟨z, e, k, y', a1, a2, a3, -⟩ := q y hy
    exact ⟨y', a3⟩)
  obtain rfl := E.same hf G.follows
  have hh := F.height
  simp only [Bool.false_eq_true, ite_false] at hh
  have hL := E.kid_perim F
  set a := valAt (path (nd (surfaceInput x ω) b)) s (τ, false) with ha
  set c := sideVal (path (nd (surfaceInput x ω) b)) s τ with hcdef
  -- numbers of the parent
  have nums : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ z e k y', P965.BornAt (x.primary.finite j ω) (x.primary.scale j) h u r.address A i z e → e.step = .bridge s k → Reads (stages x h (ω,u) j) f r.address (.side s (.first i)) y' →
      |((z.frame.sideList s).length : ℝ) / x.primary.scale j - a| ≤ δ ∧ |(k : ℝ) / x.primary.scale j - L| ≤ δ ∧ |(y' : ℝ) / x.primary.scale j - V| ≤ δ := fun δ hδ => by
    filter_upwards [F.before δ hδ, F.bridge δ hδ, G.conv δ hδ] with j q1 q2 q3 z e k y' a1 a2 a3
    exact ⟨q1 _ _ a1.1, (q2 _ _ _ _ a1.1 a2).2.2, q3 _ a3⟩
  have lo : c ≤ V := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, ⟨y, hy⟩, q1, q2, hP⟩ := (H.and_eventually (see.and ((nums (ε/4) (by positivity)).and (E.scale.eventually_gt_atTop 0)))).exists
    obtain ⟨z, e, k, y', a1, a2, a3, a4, -⟩ := q1 y hy
    obtain ⟨b1, b2, b3⟩ := q2 z e k y' a1 a2 a3
    have h1 : ((z.frame.sideList s).length : ℝ) / x.primary.scale j - k / x.primary.scale j ≤ y' / x.primary.scale j := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast a4) hP.le
    rw [abs_le] at b1 b2 b3
    linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have hi : V ≤ a := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, ⟨y, hy⟩, q1, q2, hP⟩ := (H.and_eventually (see.and ((nums (ε/4) (by positivity)).and (E.scale.eventually_gt_atTop 0)))).exists
    obtain ⟨z, e, k, y', a1, a2, a3, -, a5, -⟩ := q1 y hy
    obtain ⟨b1, b2, b3⟩ := q2 z e k y' a1 a2 a3
    have h1 : (y' : ℝ) / x.primary.scale j ≤ ((z.frame.sideList s).length : ℝ) / x.primary.scale j := div_le_div_of_nonneg_right (by exact_mod_cast a5) hP.le
    rw [abs_le] at b1 b3
    linarith [b1.1, b1.2, b3.1, b3.2]
  refine ⟨_, _, hf', .born (E.node b) F.picked F.kid G.reads lo hi, fun ε hε => ?_, fun _ => ⟨?_, fun _ _ => ?_⟩, fun hn => absurd rfl hn⟩
  · have one : ∀ᶠ j in atTop, 1 / x.primary.scale j ≤ ε / 4 := ((tendsto_const_nhds.div_atTop E.scale).eventually_lt_const (by positivity : (0:ℝ) < ε / 4)).mono fun _ h => h.le
    filter_upwards [see, nums (ε/4) (by positivity), one, E.scale.eventually_gt_atTop 0] with j q1 q2 q3 hP y hy
    obtain ⟨z, e, k, y', a1, a2, a3, -, -, rfl⟩ := q1 y hy
    obtain ⟨b1, b2, b3⟩ := q2 z e k y' a1 a2 a3
    have q5 : 0 < 1 / x.primary.scale j := by positivity
    clear_value a c
    cases s <;> simp only [ite_true, reduceCtorEq, ite_false, onKid] <;> push_cast
    · rw [sub_div, sub_div]
      rw [abs_le] at b1 b3 ⊢
      constructor <;> linarith [b1.1, b1.2, b3.1, b3.2]
    · rw [sub_div, sub_div]
      rw [abs_le] at b1 b2 b3 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  · rw [hL]
    clear_value a c
    cases s <;> simp only [onKid] <;> constructor <;> linarith
  · have h1 := G.side (by simp) n
    have h2 : a ∈ _ := known_jump F s false n
    have h3 : c ∈ _ := known_jump F s true n
    cases s
    · exact sub_mem h2 h1
    · exact sub_mem h1 h3

/-- **The readings converge.** -/
theorem placed (f : Spot) : E.Goal f := by
  induction f with
  | root => exact fun _ _ => E.root
  | full => exact fun _ _ => E.full
  | source => exact fun _ _ => E.source
  | target => exact fun _ _ => E.target
  | loose => exact fun _ _ => E.loose
  | low => exact fun _ _ => E.low
  | slice => exact fun _ _ => E.slices_
  | blue => exact fun _ _ => E.blue
  | red => exact fun _ _ => E.red
  | inside => exact fun _ _ => E.inside
  | fall s f ih => exact E.fall ih s
  | stay t f ih => exact E.stay ih t
  | born i f ih => exact E.born ih i

end Env

/-- **`P2114.Gap4`.** -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2114.Gap4 := by
  intro κ Ω _ x hx _ h
  filter_upwards [env_ae hT hF hx h] with p hp ha
  have E := hp ha
  intro i n f l H
  obtain ⟨b, V, P⟩ := E.placed f ((stages x h p 0).addr i n) l H
  exact ⟨b, V, E.name P.follows, P.reads, P.conv⟩

end CriticalFK.P2187
#print axioms CriticalFK.P2187.Gap4_of
