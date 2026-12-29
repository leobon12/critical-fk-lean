import CriticalFK.P1949Facts
import CriticalFK.P1949Area

/-! P1949: the entry data of a disk are a Borel function of the entry modes, of the source and of what is seen from the source. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1949
open I01 P1768 P1785

/-- Label from its place, counted from the source σ. -/
def unlab (σ : ℝ) (z : ℂ) : ℝ := Int.fract (unwheel z + σ)

theorem unlab_wheel {σ y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) : unlab σ (wheel (y - σ)) = y := by
  obtain ⟨n,hn⟩ := unwheel_wheel (y - σ)
  unfold unlab
  rw [hn, show y - σ + n + σ = y + n by ring, Int.fract_add_intCast, Int.fract_eq_self.2 hy]

theorem unlab_measurable (k : ℕ) : Measurable fun q : ℝ × Ring => unlab q.1 (q.2 k) := by
  unfold unlab unwheel
  exact measurable_fract.comp (((Complex.measurable_arg.comp ((measurable_pi_apply k).comp measurable_snd)).div_const _).add measurable_fst)

def labelsOf (q : ℝ × Ring) : ℕ → Unit ⊕ ℝ := fun k => .inr (unlab q.1 (q.2 k))
def ordersOf (q : ℝ × Ring) : ℕ → Unit ⊕ ℕ := fun j => .inr (if unlab q.1 (q.2 j.unpair.1) ≤ unlab q.1 (q.2 j.unpair.2) then 0 else 1)

theorem labelsOf_measurable : Measurable labelsOf := measurable_pi_iff.2 fun k => measurable_inr.comp (unlab_measurable k)
theorem ordersOf_measurable : Measurable ordersOf := measurable_pi_iff.2 fun j =>
  measurable_inr.comp (Measurable.ite (measurableSet_le (unlab_measurable _) (unlab_measurable _)) measurable_const measurable_const)

def buildNode (r : (Bool × Bool) × ℝ × Ring) (v : S12.PrimaryNode) : S12.PrimaryNode :=
  (v.1,r.1.1,r.1.2,r.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1,v.2.2.2.2.2.2.1,labelsOf r.2,ordersOf r.2)

theorem buildNode_measurable : Measurable fun q : ((Bool × Bool) × ℝ × Ring) × S12.PrimaryNode => buildNode q.1 q.2 := by
  have h1 : Measurable fun q : ((Bool × Bool) × ℝ × Ring) × S12.PrimaryNode => labelsOf q.1.2 := labelsOf_measurable.comp (by fun_prop)
  have h2 : Measurable fun q : ((Bool × Bool) × ℝ × Ring) × S12.PrimaryNode => ordersOf q.1.2 := ordersOf_measurable.comp (by fun_prop)
  exact measurable_snd.fst.prodMk (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk (measurable_fst.snd.fst.prodMk
    (measurable_snd.snd.snd.snd.snd.fst.prodMk (measurable_snd.snd.snd.snd.snd.snd.fst.prodMk (measurable_snd.snd.snd.snd.snd.snd.snd.fst.prodMk
      (h1.prodMk h2)))))))

def buildRoot (q : ((Bool × Bool) × ℝ × Ring) × Node) : Node := q.2.map id (buildNode q.1)

theorem buildRoot_measurable : Measurable buildRoot := by
  rw [← (MeasurableEquiv.prodSumDistrib ((Bool × Bool) × ℝ × Ring) Unit S12.PrimaryNode).symm.measurable_comp_iff]
  have hl : Measurable fun _ : ((Bool × Bool) × ℝ × Ring) × Unit => (Sum.inl () : Node) := measurable_const
  exact measurable_fun_sum hl (measurable_inr.comp buildNode_measurable)

/-- Modes, what is seen, and the source give the entry data. -/
def build (q : (ℕ → EntryMode) × Seen × ℝ) : EntryData :=
  (q.2.1.1,q.1,fun k => if k = 0 then Function.update q.2.1.2.2 [] (buildRoot (((q.1 0).2.1,q.2.2,q.2.1.2.1),q.2.1.2.2 [])) else S12.emptyPrimary)

theorem build_measurable : Measurable build := by
  have h0 : Measurable fun q : (ℕ → EntryMode) × Seen × ℝ => q.2.1.2.2 := measurable_snd.fst.snd.snd
  have h1 : Measurable fun q : (ℕ → EntryMode) × Seen × ℝ => buildRoot (((q.1 0).2.1,q.2.2,q.2.1.2.1),q.2.1.2.2 []) := by
    refine buildRoot_measurable.comp (Measurable.prodMk (Measurable.prodMk ?_ (measurable_snd.snd.prodMk measurable_snd.fst.snd.fst)) ((measurable_pi_apply _).comp h0))
    exact ((measurable_pi_apply 0).comp measurable_fst).snd.fst
  refine measurable_snd.fst.fst.prodMk (measurable_fst.prodMk (measurable_pi_iff.2 fun k => ?_))
  by_cases hk : k = 0
  · simp only [hk, ite_true]
    refine measurable_pi_iff.2 fun a => ?_
    by_cases ha : a = []
    · subst ha; simp only [Function.update_self]; exact h1
    · simp only [Function.update_of_ne ha]; exact (measurable_pi_apply a).comp h0
  · simp only [hk, ite_false]; exact measurable_const

/-- Two roots which agree up to signs. -/
theorem same_root {n m : Node} (h : core n = core m) (ha : areN n = areN m) :
    srcN n = srcN m ∧ labN n = labN m ∧ labS n = labS m ∧ ordS n = ordS m ∧ n.map id bareNode = m.map id bareNode := by
  cases n with
  | inl =>
    cases m with
    | inl => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | inr w => cases h
  | inr v =>
    cases m with
    | inl => cases h
    | inr w =>
      obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := v
      obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8,w9⟩ := w
      have h1 := Sum.inr.inj h
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h1
      obtain rfl : v6 = w6 := ha
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem root_build {n : Node} (hS : Strong n) {sg : Bool × Bool} (hg : ∀ v, n = .inr v → (v.2.1,v.2.2.1) = sg) :
    n = buildRoot ((sg,srcN n,labN n),n.map id bareNode) := by
  cases n with
  | inl => rfl
  | inr v =>
    have h1 : ∀ k, ∃ y ∈ Ico (0:ℝ) 1, v.2.2.2.2.2.2.2.1 k = .inr y := hS.1
    have h2 : ∀ j : ℕ, v.2.2.2.2.2.2.2.2 j = .inr (if val (v.2.2.2.2.2.2.2.1 j.unpair.1) ≤ val (v.2.2.2.2.2.2.2.1 j.unpair.2) then 0 else 1) := hS.2
    have h3 : ∀ k, unlab v.2.2.2.1 (labN (.inr v) k) = val (v.2.2.2.2.2.2.2.1 k) := fun k => by
      obtain ⟨y,hy,e⟩ := h1 k
      change unlab v.2.2.2.1 (circ v.2.2.2.1 (v.2.2.2.2.2.2.2.1 k)) = _
      rw [e]; exact unlab_wheel hy
    have h4 : v.2.2.2.2.2.2.2.1 = labelsOf (v.2.2.2.1,labN (.inr v)) := funext fun k => by
      obtain ⟨y,hy,e⟩ := h1 k
      change _ = Sum.inr (unlab v.2.2.2.1 (labN (.inr v) k))
      rw [h3, e]; rfl
    have h5 : v.2.2.2.2.2.2.2.2 = ordersOf (v.2.2.2.1,labN (.inr v)) := funext fun j => by
      change _ = Sum.inr (if unlab v.2.2.2.1 (labN (.inr v) _) ≤ unlab v.2.2.2.1 (labN (.inr v) _) then 0 else 1)
      rw [h3, h3]; exact h2 j
    have h6 := hg v rfl
    change Sum.inr v = Sum.inr (v.1,sg.1,sg.2,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1,v.2.2.2.2.2.2.1,labelsOf (v.2.2.2.1,labN (.inr v)),ordersOf (v.2.2.2.1,labN (.inr v)))
    rw [← h4, ← h5, ← h6]

/-- What entry data show from the source, and their source. -/
def seenE (e : EntryData) : Seen := (e.1,labN (e.2.2 0 []),bareT (e.2.2 0))
def srcE (e : EntryData) : ℝ := srcN (e.2.2 0 [])

theorem seenE_measurable : Measurable seenE := by
  have h0 : Measurable fun e : EntryData => e.2.2 0 := (measurable_pi_apply 0).comp measurable_snd.snd
  exact measurable_fst.prodMk ((labN_continuous.measurable.comp ((measurable_pi_apply _).comp h0)).prodMk (bareT_continuous.measurable.comp h0))

/-- **Rebuild.** Fresh entries with the facts of the limit law. -/
theorem entry_build {e : EntryData} {x : Block} (h1 : e.1 = x.1)
    (hr : ∀ k, core (e.2.2 k []) = core (payloadTree x.2 k 0 [])) (ha : areN (e.2.2 0 []) = areN (payloadTree x.2 0 0 []))
    (hg : ∀ v, e.2.2 0 [] = .inr v → (v.2.1,v.2.2.1) = (e.2.1 0).2.1) (ht : ∀ k a, a ≠ [] → payloadTree x.2 k 0 a = e.2.2 k a)
    (hS : Strong (payloadTree x.2 0 0 [])) (h0 : ∀ k, k ≠ 0 → payloadTree x.2 k 0 = S12.emptyPrimary) :
    seenE e = seenX x ∧ Strong (e.2.2 0 []) ∧ e = build (e.2.1,seenX x,srcX x) := by
  obtain ⟨a1,a2,a3,a4,a5⟩ := same_root (hr 0) ha
  have hb : bareT (e.2.2 0) = bareT (payloadTree x.2 0 0) := by
    funext a
    unfold bareT
    by_cases hx : a = []
    · subst hx; simp only [Function.update_self]; exact a5
    · simp only [Function.update_of_ne hx]; exact (ht 0 a hx).symm
  have hSe : Strong (e.2.2 0 []) := by unfold Strong; rw [a3, a4]; exact hS
  refine ⟨Prod.ext h1 (Prod.ext a2 hb),hSe,Prod.ext h1 (Prod.ext rfl (funext fun k => ?_))⟩
  by_cases hk : k = 0
  · subst hk
    change e.2.2 0 = if 0 = 0 then Function.update (bareT (payloadTree x.2 0 0)) [] (buildRoot (((e.2.1 0).2.1,srcX x,labX x),bareT (payloadTree x.2 0 0) [])) else S12.emptyPrimary
    rw [ite_eq_left rfl, ← hb]
    funext a
    by_cases hx : a = []
    · subst hx
      rw [Function.update_self, root_build hSe hg]
      unfold bareT srcX labX
      rw [Function.update_self, ← a1, ← a2, ← root_build hSe hg]
    · rw [Function.update_of_ne hx]
      unfold bareT; rw [Function.update_of_ne hx]
  · change e.2.2 k = if k = 0 then _ else S12.emptyPrimary
    rw [ite_eq_right hk]
    funext a
    by_cases hx : a = []
    · subst hx
      have := hr k
      rw [h0 k hk] at this
      cases hv : e.2.2 k [] with
      | inl => rfl
      | inr v => rw [hv] at this; cases this
    · rw [← ht k a hx, h0 k hk]

end CriticalFK.P1949
