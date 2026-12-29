import CriticalFK.P1651View

/-! P1651: the finite requests which find the children of the limit tree pass to every recoupling. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1651
open I01 P1641

/-- Face or bridge, both cutoffs, both ranks, time and gap. -/
abbrev RequestCode := Bool × ℚ × ℚ × ℕ × ℕ × ℚ × ℚ

/-- The body of `PrimaryRequests` at one stage. -/
def Found (x : PalmSample) (a b : S12.Address) (P : ℝ) (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ) (t η : ℝ) : Prop :=
  (∀ e ∈ requestTrace x a, η * P ≤ |(stepSize e.step : ℝ) - ε * P|) ∧
  ∃ s e c, requestJump x a P ε face rank = some (s, e) ∧
    requestJump x a (palmBlue x) ε' face rank' = some (s, e) ∧
    0 < s ∧ (s : ℝ) ≤ t * F05.peelingTime P ∧ finiteCaller x a = some c ∧
    finiteCaller x b = some (detachedCaller x.2.1 c e)

def FoundKey (P : ℝ) : RequestCode → Key → Prop := fun ⟨face,ε,ε',rank,rank',t,η⟩ v =>
  (∀ e ∈ v.trace, (η : ℝ) * P ≤ |(stepSize e.step : ℝ) - ε * P|) ∧
  ∃ s e c d, jumpOf v.trace P ε face rank = some (s, e) ∧
    jumpOf v.trace (palmBlue v.palm) ε' face rank' = some (s, e) ∧
    0 < s ∧ (s : ℝ) ≤ t * F05.peelingTime P ∧ v.caller = some c ∧ v.detached[s]? = some d ∧ v.child = some d

theorem found_key (x : PalmSample) (a b : S12.Address) (P : ℝ) (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ) (t η : ℚ) :
    FoundKey P (face,ε,ε',rank,rank',t,η) (key a b x) ↔ Found x a b P face ε ε' rank rank' t η := by
  constructor
  · rintro ⟨h0,s,e,c,d,h1,h2,h3,h4,h5,h6,h7⟩
    refine ⟨h0,s,e,c,h1,h2,h3,h4,h5,?_⟩
    rw [detached_key a b x h5 (get_of_jump h1)] at h6
    exact Eq.trans h7 h6.symm
  · rintro ⟨h0,s,e,c,h1,h2,h3,h4,h5,h6⟩
    exact ⟨h0,s,e,c,_,h1,h2,h3,h4,h5,detached_key a b x h5 (get_of_jump h1),h6⟩

theorem exists_after {T : Unit ⊕ S12.PrimaryNode} {t : ℝ} (h : ∀ v, T = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) :
    ∃ q : ℚ, t < q ∧ ∀ v, T = .inr v → ENNReal.ofReal (q : ℝ) < v.2.2.2.2.1 := by
  cases T with
  | inl u =>
    obtain ⟨q,hq⟩ := exists_rat_gt t
    exact ⟨q,hq,fun v hv => by cases hv⟩
  | inr v =>
    obtain ⟨q,-,h1,h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (h v rfl)
    refine ⟨q,lt_of_not_ge fun h3 => (ENNReal.ofReal_le_ofReal h3).not_gt h1,fun w hw => ?_⟩
    cases hw
    exact h2

theorem requests_transfers : P1382.Transfers fun _ _ y => PrimaryRequests y.primary := by
  refine transfers_point (fun Ω _ x ω => ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] →
    (∃ v, (x.limit ω).tree (a ++ [i]) = .inr v) →
    ∃ (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ) (t η : ℝ), 0 < ε ∧ 0 < ε' ∧ 0 < η ∧
      (∀ v, (x.limit ω).tree a = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) ∧ ∀ᶠ j in atTop,
      Found (x.finite j ω) a (a ++ [i]) (x.scale j) face ε ε' rank rank' t η)
    (I := S12.Address × ℕ × RequestCode)
    (fun i P => readEvent i.1 (i.1 ++ [i.2.1]) (FoundKey P i.2.2))
    (fun i P => readEvent_measurable _ _ _) (fun κ Ω _ x hx => requests_of_surface hx) ?_
  intro Ω Ω' _ _ p ω q ω' ⟨h1,h2,hl,hk⟩ hp a i hai hv
  rw [hl] at hv
  obtain ⟨face,ε,ε',k,k',t,η,h3,h4,h5,h6,hev⟩ := hp a i hai hv
  obtain ⟨t',ht,ht'⟩ := exists_after h6
  obtain ⟨η',hη,hη'⟩ := exists_rat_btwn h5
  refine ⟨face,ε,ε',k,k',t',η',h3,h4,hη,by rwa [hl],?_⟩
  have h7 := hk (a,i,face,ε,ε',k,k',t',η') (by
    filter_upwards [hev, h1] with j hj h1
    refine (found_key _ _ _ _ _ _ _ _ _ _ _).2 ⟨fun e he =>
      (mul_le_mul_of_nonneg_right hη'.le (by linarith)).trans (hj.1 e he),?_⟩
    obtain ⟨s,e,c,b1,b2,b3,b4,b5,b6⟩ := hj.2
    exact ⟨s,e,c,b1,b2,b3,b4.trans (mul_le_mul_of_nonneg_right ht.le (time_nonneg h1)),b5,b6⟩)
  exact h7.mono fun j hj => (found_key _ _ _ _ _ _ _ _ _ _ _).1 hj

end CriticalFK.P1651
