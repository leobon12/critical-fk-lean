import CriticalFK.P1734Swap
import CriticalFK.P1734Defs
import CriticalFK.P660Resample

/-! P1734: the change of the tape. The weight of a point does not change when its disk is replaced; at a ring of degree 1 the coin is drawn apart. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1734
open I01 P594 S03 P1158 P480

variable {l : S12.Address} {A : Set PalmSample} {H : Set S08.Filling}

theorem outside_with {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} (h : Outside x x' D D' ρ) (u u' : Seeds) :
    Outside (withTape x u) (withTape x' u') D D' ρ :=
  ⟨h.bit, h.bit', h.pos, h.per, h.blue, h.inj, h.inj', h.located, h.located', h.left, h.right, h.one, h.next, h.flip, h.link, h.color, h.slots, h.start⟩

/-- The sample stays in `A` when the disk at `l` is replaced; `Q` is a further condition on the two samples. -/
def Step (l : S12.Address) (A : Set PalmSample) (H : Set S08.Filling) (Q : ∀ x x' : PalmSample, ED x → ED x' → Prop) : Prop :=
  ∀ (x x' : PalmSample) (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop), Outside x x' D D' ρ → Tape x x' ρ → D.filling ∈ H → D'.filling ∈ H →
    Q x x' D D' → HoleDisk l x D → x ∈ A → HoleDisk l x' D' ∧ x' ∈ A

theorem same_plain (h3 : CriticalFK.P1158.Gap3) (hs : Step l A H fun _ _ _ _ => True) (a b : Pt) (h : Same a b) (ha : fillOf a ∈ H)
    (hb : fillOf b ∈ H) : prt l A a = prt l A b := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨σ, hσ, ht⟩ := h3 a.1 b.1 _ _ ρ h
  unfold prt
  refine Eq.trans ?_ (hσ.measure_preimage_equiv _)
  congr 1
  ext u
  have ho := outside_with h u (σ u)
  exact ⟨fun ⟨h1, h2⟩ => hs (withTape a.1 u) (withTape b.1 (σ u)) (ofCore (x := a.1) a.2) (ofCore (x := b.1) b.2) ρ ho (ht u) ha hb trivial h1 h2, fun ⟨h1, h2⟩ => hs _ _ _ _ _ ho.symm (ht u).symm hb ha trivial h1 h2⟩

theorem five : (5 : Fin 6) ≠ 0 := by decide

theorem tape_update {x x' : PalmSample} {ρ : Sd x → Sd x' → Prop} {u u' : Seeds} (h : Tape (withTape x u) (withTape x' u') ρ) {k k' : ℕ}
    (hk : ∀ s s', ρ (.inl s) (.inl s') → physicalLoopKey (ST1.representative x.2.1.1.1) s ≠ k)
    (hk' : ∀ s s', ρ (.inl s) (.inl s') → physicalLoopKey (ST1.representative x'.2.1.1.1) s' ≠ k') (v : ℝ) :
    Tape (withTape x (Function.update u (0,[],k) v)) (withTape x' (Function.update u' (0,[],k') v)) ρ where
  loops s s' hs := by
    change Function.update u (0,[],k) v (0,[],_) = Function.update u' (0,[],k') v (0,[],_)
    rw [Function.update_of_ne fun h => hk s s' hs (congrArg (fun q : SeedKey => q.2.2) h), Function.update_of_ne fun h => hk' s s' hs (congrArg (fun q : SeedKey => q.2.2) h)]
    exact h.loops s s' hs
  births q hq K K' hK j := by
    have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> decide
    change Function.update u (0,[],k) v (q,K,j) = Function.update u' (0,[],k') v (q,K',j)
    rw [Function.update_of_ne fun h => hq0 (congrArg Prod.fst h), Function.update_of_ne fun h => hq0 (congrArg Prod.fst h)]
    exact h.births q hq K K' hK j
  localTape K K' hK i m j := by
    change Function.update u (0,[],k) v (5,_,j) = Function.update u' (0,[],k') v (5,_,j)
    rw [Function.update_of_ne fun h => five (congrArg Prod.fst h), Function.update_of_ne fun h => five (congrArg Prod.fst h)]
    exact h.localTape K K' hK i m j
  fixed L hL j := by
    change Function.update u (0,[],k) v (5,_,j) = Function.update u' (0,[],k') v (5,_,j)
    rw [Function.update_of_ne fun h => five (congrArg Prod.fst h), Function.update_of_ne fun h => five (congrArg Prod.fst h)]
    exact h.fixed L hL j

/-- One coordinate is drawn apart. -/
theorem seeds_split (k : SeedKey) {S : Set Seeds} (hS : MeasurableSet S) :
    seedsLaw S = ∫⁻ v, seedsLaw {u | Function.update u k v ∈ S} ∂seedLaw := by
  have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  have h := P660.resample_one (ι := SeedKey) seedLaw k
  have h' : seedsLaw = (seedsLaw.prod seedLaw).map fun p : Seeds × ℝ => Function.update p.1 k p.2 := h.symm
  conv_lhs => rw [h']
  have hm := P660.measurable_update (ι := SeedKey) (X := ℝ) k
  rw [Measure.map_apply hm hS, Measure.prod_apply_symm (hm hS)]
  rfl

theorem same_coin (h3 : CriticalFK.P1158.Gap3) (hA : MeasurableSet A) {j : ℕ}
    (hH : ∀ F ∈ H, 2 ≤ F.1 ∧ j < F.1 ∧ rr j F ∈ Prof none)
    (hs : Step l A H fun x x' D D' => loopSign x.2.1.2 (slotKey D j) = loopSign x'.2.1.2 (slotKey D' j)) (a b : Pt) (h : Same a b)
    (ha : fillOf a ∈ H) (hb : fillOf b ∈ H) : prt l A a = prt l A b := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨σ, hσ, ht⟩ := h3 a.1 b.1 _ _ ρ h
  have mS : ∀ z : Pt, MeasurableSet {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2) ∧ withTape z.1 u ∈ A} := fun z =>
    (holeDisk_measurable l z.1 z.2).inter (withTape_measurable z.1 hA)
  obtain ⟨a1, a2, a3⟩ := hH _ ha
  obtain ⟨b1, b2, b3⟩ := hH _ hb
  set k := slotKey (ofCore (x := a.1) a.2) j with hk
  set k' := slotKey (ofCore (x := b.1) b.2) j with hk'
  have k1 : ∀ s s', ρ (.inl s) (.inl s') → physicalLoopKey (ST1.representative a.1.2.1.1.1) s ≠ k := fun s s' hr => slot_inner h a1 a2 a3 hr
  have k2 : ∀ s s', ρ (.inl s) (.inl s') → physicalLoopKey (ST1.representative b.1.2.1.1.1) s' ≠ k' := fun s s' hr =>
    slot_inner h.symm b1 b2 b3 (s := s') (s' := s) hr
  unfold prt
  rw [seeds_split (0,[],k) (mS a), seeds_split (0,[],k') (mS b)]
  refine lintegral_congr fun v => ?_
  refine Eq.trans ?_ (hσ.measure_preimage_equiv _)
  congr 1
  ext u
  have ho := outside_with h (Function.update u (0,[],k) v) (Function.update (σ u) (0,[],k') v)
  have hT := tape_update (ht u) k1 k2 v
  have hc : loopSign (Function.update u (0,[],k) v) k = loopSign (Function.update (σ u) (0,[],k') v) k' := by
    simp only [loopSign, Function.update_self]
  exact ⟨fun ⟨h1, h2⟩ => hs (withTape a.1 (Function.update u (0,[],k) v)) (withTape b.1 (Function.update (σ u) (0,[],k') v)) (ofCore (x := a.1) a.2)
    (ofCore (x := b.1) b.2) ρ ho hT ha hb hc h1 h2, fun ⟨h1, h2⟩ => hs _ _ _ _ _ ho.symm hT.symm hb ha hc.symm h1 h2⟩

end CriticalFK.P1734
