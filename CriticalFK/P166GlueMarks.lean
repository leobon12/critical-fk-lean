import CriticalFK.P166Children
import CriticalFK.P166Cells
import CriticalFK.P166JumpTests

/-! **One generation of the target tree is matched** if the reference route and the
families in the children are matched. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

variable {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence} {v : S07.CornerPath}

/-- A sequence made of finitely many matched sequences is matched. -/
lemma marked_merge {ι : Type} [Finite ι] {B : ι → ℕ → SideLengths} {W : ι → ℕ → PeelingSequence}
    (H : ∀ c, MarkedPreterminal P (B c) (W c) v) (h : ∀ᶠ n in atTop, ∃ c, b n = B c n ∧ w n = W c n) :
    MarkedPreterminal P b w v := by
  constructor
  · refine preterminal_iff.2 fun m => ?_
    filter_upwards [h, eventually_all.2 fun c => preterminal_iff.1 (H c).1 m] with n ⟨c, h1, h2⟩ h3
    rw [h1, h2]; exact h3 c
  · refine jumps_iff.2 fun m => ?_
    filter_upwards [h, eventually_all.2 fun c => jumps_iff.1 (H c).2 m] with n ⟨c, h1, h2⟩ h3
    rw [h1, h2]; exact h3 c

def redirectBy (b : SideLengths) (w child : PeelingSequence) : DiscreteRequest → PeelingSequence
  | none => w
  | some a => redirectSequence b w child a.side a.height

/-- Requests of vanishing height follow the reference route. -/
lemma small_marked {z : ℝ × ℝ} (hc : ConvergingStarts P b z) (hm : MarkedPreterminal P b w v)
    (hv : S07.CornerRegular v) {r : ℕ → DiscreteRequest} (hr : ReqNear P b r none)
    (child : ℕ → PeelingSequence) :
    MarkedPreterminal P (fun n => requestStart (b n) (r n))
      (fun n => redirectBy (b n) (w n) (child n) (r n)) v := by
  let good : ℕ → Prop := fun n => 0 < (b n).left ∧ 0 < (b n).right
  have hgood : ∀ᶠ n in atTop, good n := by
    filter_upwards [hc.2.2.2.2.1.eventually_const_lt hc.2.2.1,
      hc.2.2.2.2.2.eventually_const_lt hc.2.2.2.1] with n h1 h2
    have hP : 0 < P n := by linarith [hc.1 n]
    constructor
    · by_contra h0
      rw [Nat.eq_zero_of_not_pos h0] at h1; simp at h1
    · by_contra h0
      rw [Nat.eq_zero_of_not_pos h0] at h2; simp at h2
  let b' : ℕ → SideLengths := fun n => if good n then b n else ⟨1, 1⟩
  have hb' : ∀ᶠ n in atTop, b' n = b n := hgood.mono fun n hn => ite_eq_left hn
  let h : Side → ℕ → ℕ := fun a n => match r n with
    | none => 0
    | some o => if o.side = a ∧ o.height < (b' n).get a then o.height else 0
  have hlt : ∀ a n, h a n < (b' n).get a := by
    intro a n
    have h0 : 0 < (b' n).get a := by
      simp only [b']
      split_ifs with hg
      · cases a
        · exact hg.1
        · exact hg.2
      · cases a <;> simp [SideLengths.get]
    simp only [h]
    cases r n with
    | none => exact h0
    | some o =>
      simp only
      split_ifs with hh
      · exact hh.2
      · exact h0
  have hlim : ∀ a, Tendsto (fun n => (h a n : ℝ) / P n) atTop (𝓝 0) := by
    intro a
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hr ε hε] with n hn
    have hP : 0 < P n := by linarith [hc.1 n]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    simp only [h]
    cases hrn : r n with
    | none => simpa using hε
    | some o =>
      simp only
      split_ifs
      · exact (hn o hrn).2
      · simpa using hε
  have hm' : MarkedPreterminal P b' w v :=
    marked_congr (hb'.mono fun _ h => h.symm) (.of_forall fun _ => rfl) hm
  have hside : ∀ a : Side, MarkedPreterminal P (fun n => redirectStart (b' n) a (h a n))
      (fun n => redirectSequence (b' n) (w n) (child n) a (h a n)) v := fun a =>
    redirect_marked hc.1 hc.2.1 (hlt a) (hlim a) hm' (away_of_regular hv _)
      fun n => agrees_redirect _ _ _ _ _
  let B : Option Side → ℕ → SideLengths := fun c n => match c with
    | none => b n | some a => redirectStart (b' n) a (h a n)
  let W : Option Side → ℕ → PeelingSequence := fun c n => match c with
    | none => w n | some a => redirectSequence (b' n) (w n) (child n) a (h a n)
  have hfin : Finite Side := Finite.of_injective (fun a : Side => decide (a = .left))
    (by intro a b h; cases a <;> cases b <;> simp_all)
  refine marked_merge (B := B) (W := W) (fun c => ?_) ?_
  · cases c with
    | none => exact hm
    | some a => exact hside a
  · filter_upwards [hb', hr 1 one_pos] with n h1 h2
    cases hrn : r n with
    | none => exact ⟨none, rfl, rfl⟩
    | some o =>
      have h3 : h o.side n = o.height := by
        simp only [h, hrn]
        rw [ite_eq_left ⟨trivial, by rw [h1]; exact (h2 o hrn).1⟩]
      refine ⟨some o.side, ?_, ?_⟩
      · simp only [B, h1, h3]; rfl
      · simp only [W, h1, h3]; rfl

variable {k : ℕ} {z : ℝ × ℝ} {r : ℕ → Fin k → DiscreteRequest} {q : Fin k → RealRequest}

def redirectRealBy (v child : S07.CornerPath) : RealRequest → S07.CornerPath
  | none => v
  | some (a, u) => redirectCorner v child a u

/-- **Gluing of matched generations.** -/
theorem glue_marked (hc : TreeConv P b z r q) (hm : MarkedPreterminal P b w v)
    (hv : GoodParent q v) {W : ℕ → Fin k → Fin k → PeelingSequence}
    {C : Fin k → Fin k → S07.CornerPath}
    (hC : ∀ l, realLeader v q l = l → (realForkKey v (q l)).isSome → ∀ i,
      MarkedPreterminal P (fun n => requestStart (childDiscreteStart (b n) (w n) (r n l))
        (childDiscreteRequests (b n) (w n) (r n) l i)) (fun n => W n l i) (C l i)) (i : Fin k) :
    MarkedPreterminal P (fun n => requestStart (b n) (r n i))
      (fun n => redirectBy (b n) (w n) (W n (discreteLeader (b n) (w n) (r n) i) i) (r n i))
      (redirectRealBy v (C (realLeader v q i) i) (q i)) := by
  cases hqi : q i with
  | none =>
    have hn := hc.near i
    rw [hqi] at hn
    exact small_marked hc.starts hm hv.regular hn _
  | some x =>
    obtain ⟨a, u⟩ := x
    obtain ⟨h, τ, hr, S⟩ := exists_swallows hc hm hv hqi
    have hsome : (realForkKey v (q i)).isSome := by rw [hqi, key_real S.strict]; rfl
    set L := realLeader v q i with hL
    have hkL : realForkKey v (q L) = realForkKey v (q i) := leader_key v q i
    have hsomeL : (realForkKey v (q L)).isSome := by rw [hkL]; exact hsome
    have h1 := hC L (leader_idem v q i) hsomeL i
    have h2 : MarkedPreterminal P (fun n => childDiscreteStart (b n) (w n) (some ⟨a, h n⟩))
        (fun n => W n L i) (C L i) := by
      refine marked_congr ?_ (.of_forall fun _ => rfl) h1
      filter_upwards [keys hc hm hv hsomeL, hr] with n g1 g2
      rw [requestStart_child g1.1 ((g1.2 i).2 hkL.symm), g2]
    refine marked_congr ?_ ?_ (S.concat h2)
    · filter_upwards [hr] with n hn
      rw [hn]; rfl
    · filter_upwards [hr, leaders hc hm hv hsome] with n hn hl
      rw [hl, hn]; rfl

end CriticalFK.P166
