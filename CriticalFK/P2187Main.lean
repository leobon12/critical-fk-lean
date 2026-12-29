import CriticalFK.P2187Ring

/-! P2187: **the readings converge** (`Env.placed`), by induction over the spot. Besides the limit the induction carries where it lies: a limit on the rim of b, except the target, is a known number above b (so it is not the target), and a limit on a side of b is known above every child of b. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2187
open S08 I01 P598 P1645 P2069 P2114 P2110
open P965 (IsCut rimLen sourceAt targetAt innerBefore)
open P1153 (path)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Remainders have limits**, uniformly. -/
theorem mod_unif {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {R : ℕ → ℤ → Prop} {z : ℕ → ℤ → ℤ} {L : ℕ → ℤ} {ζ l r : ℝ} (hz : ∀ ε > 0, ∀ᶠ j in atTop, ∀ y, R j y → |(z j y : ℝ) / P j - ζ| ≤ ε)
    (hL : Tendsto (fun j => (L j : ℝ) / P j) atTop (𝓝 l)) (k : ℤ) (e : ζ = r + k * l) (h0 : 0 < r) (h1 : r < l) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ y, R j y → |((z j y % L j : ℤ) : ℝ) / P j - r| ≤ ε := by
  intro ε hε
  set m := min ε (min r (l - r)) with hm
  have m0 : 0 < m := lt_min hε (lt_min h0 (sub_pos.2 h1))
  have m1 : m ≤ ε := min_le_left _ _
  have m2 : m ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ l - r := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hz (m/4) (by positivity), ev_of hL (show 0 < m/4 by positivity), ev_of (P := P) (z := fun j => k * (L j : ℝ)) ((hL.const_mul (k:ℝ)).congr fun j => by ring) (show 0 < m/4 by positivity), hP.eventually_gt_atTop 0] with j a1 a2 a3 hj y hy
  have b1 := a1 y hy
  have b2 : ((z j y - k * L j : ℤ) : ℝ) / P j = (z j y : ℝ) / P j - k * (L j : ℝ) / P j := by push_cast; ring
  rw [abs_le] at a2 a3 b1
  have b3 : 0 < ((z j y - k * L j : ℤ) : ℝ) / P j := by rw [b2]; linarith [a3.1, a3.2, b1.1, b1.2]
  have b4 : ((z j y - k * L j : ℤ) : ℝ) / P j < (L j : ℝ) / P j := by rw [b2]; linarith [a2.1, a2.2, a3.1, a3.2, b1.1, b1.2]
  have h6 : 0 < z j y - k * L j := by exact_mod_cast (div_pos_iff_of_pos_right hj).1 b3
  have h7 : z j y - k * L j < L j := by exact_mod_cast (div_lt_div_iff_of_pos_right hj).1 b4
  rw [← Int.sub_mul_emod_self_right (z j y) k, Int.emod_eq_of_lt h6.le h7, b2, abs_le]
  constructor <;> linarith [a3.1, a3.2, b1.1, b1.2]

/-- An inequality which holds infinitely often goes to the limits. -/
theorem le_lim {P : ℕ → ℝ} {R : ℕ → ℝ → ℝ → Prop} {V W : ℝ} (h : ∃ᶠ j in atTop, ∃ y w, R j y w ∧ y / P j ≤ w / P j) (h1 : ∀ ε > 0, ∀ᶠ j in atTop, ∀ y w, R j y w → |y / P j - V| ≤ ε ∧ |w / P j - W| ≤ ε) : V ≤ W := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, ⟨y, w, h2, h3⟩, h4⟩ := (h.and_eventually (h1 (ε/2) (half_pos hε))).exists
  obtain ⟨h5, h6⟩ := h4 y w h2
  rw [abs_le] at h5 h6
  linarith [h5.1, h6.2]

/-- The cut at which a spot on a side is read. -/
def timeAt : Spot → Tick
  | .low _ _ _ v => v
  | .slice i _ => .last i
  | .stay t _ => t
  | _ => .start

theorem side_tick {S : Stage} {f A s t y} (h : Reads S f A (.side s t) y) : t = timeAt f ∧ S.IsTick A t := by
  cases h with
  | low h1 h2 h3 h4 => exact ⟨rfl, h4⟩
  | slice h1 h2 h3 => obtain ⟨r, a1, a2, a3⟩ := h3; exact ⟨rfl, r, a1, a2, moves_jump a3⟩
  | fall_left => exact ⟨rfl, trivial⟩
  | fall_right => exact ⟨rfl, trivial⟩
  | stay h1 => exact ⟨rfl, h1⟩

theorem low_one (w : S12.SidePath) (s : F14.Side) (c : Cut) : lowLim w s c c = valAt w s c := by
  obtain ⟨t, e⟩ := c
  have : lowSet w s (t, e) (t, e) = {valAt w s (t, e)} := by
    ext y
    simp only [lowSet, mem_union, mem_ofPred_eq, mem_singleton_iff, valAt]
    cases e
    · simp only [Bool.false_eq_true, imp_false, le_refl, true_and, ite_false]
      exact ⟨fun h => h.elim (fun ⟨r, h1, h2, h3, _⟩ => absurd (le_antisymm h2 h1) h3) id, .inr⟩
    · simp only [Bool.true_eq_false, false_and, or_false, ite_true, implies_true, true_and]
      exact ⟨fun ⟨r, h1, h2, h3⟩ => by rw [h3, le_antisymm h2 h1], fun h => ⟨t, le_rfl, le_rfl, h⟩⟩
  rw [lowLim, this, csInf_singleton]

/-- **The spot f of the caller A has the limit V at b, read at l.** -/
structure Placed (x : RawSurfaceData Ω) (h : ℕ) (ω : Ω) (u : MosaicMarks) (f : Spot) (A : S12.Address) (l : Loc) (b : S12.Address) (V : ℝ) : Prop where
  follows : P873.Follows x.primary ω A b
  reads : LReads (surfaceInput x ω) (mosaicRequests h) u (cutsOf (mosaicRequests h) u) f b l V
  conv : ∀ ε > 0, ∀ᶠ j in atTop, ∀ y : ℤ, Reads (stages x h (ω,u) j) f A l y → |(y : ℝ) / x.primary.scale j - V| ≤ ε
  rim : l = .rim → V ∈ Icc 0 (perimOf (nd (surfaceInput x ω) b)) ∧ (f ≠ .target → f ≠ .loose → V ∈ known h u (x.primary.limit ω) b)
  side : l ≠ .rim → ∀ n, V ∈ known h u (x.primary.limit ω) (P598.kid b n)

/-- The spot is read infinitely often. -/
def Often (x : RawSurfaceData Ω) (h : ℕ) (ω : Ω) (u : MosaicMarks) (f : Spot) (A : S12.Address) (l : Loc) : Prop := ∃ᶠ j in atTop, ∃ y, Reads (stages x h (ω,u) j) f A l y

namespace Env
variable {x : RawSurfaceData Ω} {h : ℕ} {ω : Ω} {u : MosaicMarks} (E : Env x h ω u) {A b : S12.Address}
include E

theorem owner {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) : ∃ b, P873.Follows x.primary ω r.address b := by
  obtain ⟨a, h1, -⟩ := (P2066.request_names E.fit E.legal hr).1 r.address.length
  rw [List.take_length] at h1
  exact ⟨a, h1⟩

theorem explored {j : ℕ} (hA : (stages x h (ω,u) j).Explored A) : ∃ b, P873.Follows x.primary ω A b := by
  obtain ⟨i, r, hr, rfl, -⟩ := hA
  exact E.owner hr

theorem called (hA : ∃ᶠ j in atTop, (mosaicCaller (x.primary.finite j ω) A).isSome = true) : ∃ b, P873.Follows x.primary ω A b := by
  obtain ⟨b, h1, -⟩ := names_often E.fit A (hA.mono fun j hj => Option.isSome_iff_exists.1 hj)
  exact ⟨b, h1⟩

omit E in
/-- Heights at a designated jump are known below. -/
theorem known_jump {i r f n s τ L} (F : Lims x h ω u i r b f n s τ L) (s' : F14.Side) (e : Bool) (m : ℕ) :
    valAt (path (nd (surfaceInput x ω) b)) s' (τ, e) ∈ known h u (x.primary.limit ω) (P598.kid b m) := by
  rw [← low_one, ← F.cut e]
  exact known_low b m s' _ _

/-- The rim of the child of a designated jump. -/
theorem kid_perim {i r f n s τ L} (F : Lims x h ω u i r b f n s τ L) : perimOf (nd (surfaceInput x ω) (P598.kid b n)) = L := by
  obtain ⟨-, c, h1, -, h3⟩ := F.kid
  cases Option.some.inj ((E.node _).symm.trans h1)
  exact h3

/-- The child which is cut off has the tree name of the limit. -/
theorem child_name {i r f n s τ L} (F : Lims x h ω u i r b f n s τ L) {A' : S12.Address} (hA : ∃ᶠ j in atTop, ∃ z e, P965.BornAt (x.primary.finite j ω) (x.primary.scale j) h u r.address A' i z e) :
    P873.Follows x.primary ω A' (P598.kid b n) := by
  obtain ⟨d, hd⟩ := E.called (A := A') (hA.mono fun j ⟨z, e, _, c, _, hc⟩ => by rw [hc]; rfl)
  obtain ⟨j, ⟨z, e, hB⟩, q1, q2, q3⟩ := (hA.and_eventually (F.child.and (hd.and (P1483.names_ev E.fit.sam.fine.full d)))).exists
  have h1 := q1 A' z e hB
  obtain ⟨-, c, -, hc⟩ := hB
  have := q3 (P598.kid b n) _ (q2.symm.trans hc) (h1.symm.trans hc)
  exact this ▸ hd

end Env
end CriticalFK.P2187
