import CriticalFK.P1695Defs

/-! P1695: a Borel form of `Tame`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 S08 P1153 P1163 P560

def time (s : Seeds) (lo hi : ℚ) (k : ℕ) : ℝ := mosaicTime (s, []) (.mark lo hi k)

def tameSet : Set (S12.PrimaryInput × Seeds) :=
  {q | (∀ lo hi : ℚ, ∀ k : ℕ, lo < hi → (∀ a, time q.2 lo hi k ∉ P1160.Bad (niceVal q.1 a)) ∧ time q.2 lo hi k ≠ 0 ∧ time q.2 lo hi k ≠ 1) ∧
    ∀ lo hi lo' hi' : ℚ, ∀ k k' : ℕ, lo < hi → lo' < hi' → time q.2 lo hi k = time q.2 lo' hi' k' → lo = lo' ∧ hi = hi' ∧ k = k'}

theorem tame_of {t : S12.PrimaryInput} {u : MosaicMarks} (h : (t, u.1) ∈ tameSet) : Tame t u := by
  refine ⟨fun lo hi k hl a v hv => ?_, fun lo hi k hl => (h.1 lo hi k hl).2, h.2⟩
  have h1 := (h.1 lo hi k hl).1 a
  unfold niceVal at h1
  change t a = .inr v at hv
  dsimp only at h1
  rw [hv] at h1
  simp only [P1160.Bad, mem_ofPred_eq, not_or, not_not] at h1
  exact h1

theorem time_measurable (lo hi : ℚ) (k : ℕ) : Measurable fun s : Seeds => time s lo hi k := by
  change Measurable fun s : Seeds => (lo : ℝ) + ((hi : ℝ) - lo) * s (4, [], k)
  exact measurable_const.add (measurable_const.mul (measurable_pi_apply _))

theorem tameSet_measurable : MeasurableSet tameSet := by
  have m1 : ∀ lo hi k, Measurable fun q : S12.PrimaryInput × Seeds => time q.2 lo hi k := fun lo hi k =>
    (time_measurable lo hi k).comp measurable_snd
  have e : tameSet = (⋂ lo : ℚ, ⋂ hi : ℚ, ⋂ k : ℕ, ⋂ (_ : lo < hi), ((⋂ a, {q : S12.PrimaryInput × Seeds | time q.2 lo hi k ∈ P1160.Bad (niceVal q.1 a)}ᶜ) ∩
      ({q | time q.2 lo hi k = 0}ᶜ ∩ {q | time q.2 lo hi k = 1}ᶜ))) ∩
      ⋂ lo : ℚ, ⋂ hi : ℚ, ⋂ lo' : ℚ, ⋂ hi' : ℚ, ⋂ k : ℕ, ⋂ k' : ℕ, ⋂ (_ : lo < hi), ⋂ (_ : lo' < hi'), ⋂ (_ : ¬ (lo = lo' ∧ hi = hi' ∧ k = k')),
        {q : S12.PrimaryInput × Seeds | time q.2 lo hi k = time q.2 lo' hi' k'}ᶜ := by
    ext q
    simp only [tameSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact and_congr Iff.rfl ⟨fun h lo hi lo' hi' k k' h1 h2 h3 h4 => h3 (h lo hi lo' hi' k k' h1 h2 h4),
      fun h lo hi lo' hi' k k' h1 h2 h4 => by_contra fun h3 => h lo hi lo' hi' k k' h1 h2 h3 h4⟩
  rw [e]
  refine (MeasurableSet.iInter fun lo => .iInter fun hi => .iInter fun k => .iInter fun _ => ?_).inter
    (.iInter fun lo => .iInter fun hi => .iInter fun lo' => .iInter fun hi' => .iInter fun k => .iInter fun k' => .iInter fun _ =>
      .iInter fun _ => .iInter fun _ => (measurableSet_eq_fun (m1 _ _ _) (m1 _ _ _)).compl)
  refine (MeasurableSet.iInter fun a => MeasurableSet.compl ?_).inter
    ((measurableSet_eq_fun (m1 _ _ _) measurable_const).compl.inter (measurableSet_eq_fun (m1 _ _ _) measurable_const).compl)
  exact (((niceVal_measurable a).comp measurable_fst).prodMk (m1 lo hi k)) P1160.bad_measurable

end CriticalFK.P1695
