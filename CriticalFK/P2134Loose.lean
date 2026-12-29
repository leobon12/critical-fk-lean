import CriticalFK.P2134Defs

/-! P2134: late stages of a typical sample are `Loose`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2134
open S08 I01 S03 P873 P872 P865 P1514

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}
open P1153 P1374 P1160

local notation "Q" => mosaicRequests h

theorem fin_ev {R : ℕ → ℕ → MosaicRequest → Prop} (hR : ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → ∀ᶠ j in atTop, R j i r) :
    ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → R j i r := by
  have : ∀ᶠ j in atTop, ∀ i ∈ Iio (Q).length, ∀ r, (Q)[i]? = some r → R j i r := by
    refine (finite_Iio _).eventually_all.2 fun i hi => ?_
    have h1 := List.getElem?_eq_getElem (show i < (Q).length from hi)
    exact (hR i _ h1).mono fun j hj r hr => by
      obtain rfl := Option.some.inj (h1.symm.trans hr); exact hj
  exact this.mono fun j hj i r hr => hj i (List.getElem?_eq_some_iff.mp hr).1 r hr

/-- **Late stages are loose.** -/
theorem loose_ev (H : Typ p ω m h) : ∀ᶠ j in atTop, Loose (p.finite j ω) (p.scale j) Q m := by
  have g := H.base
  -- a ring step is a jump of the limit
  have ring : ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → isRing r = true → ∃ a v, (p.limit ω).tree a = .inr v ∧ Follows p ω r.address a ∧ ∃ I τ,
      (G (path v) τ ≠ 0 ∧ At p ω a v I τ) ∧ ∀ᶠ j in atTop, firstAt (p.finite j ω) (p.scale j) m Q i = I j := by
    intro i r hi hr
    obtain ⟨hj, hc⟩ := ring_jump hr
    obtain ⟨a, v, hv, hf⟩ := node_of H (named_of_occurs (occurs_of hi hc))
    obtain ⟨I, τ, E⟩ := lab_ends H hv hf (u := .first i) ⟨r, hi, rfl, .inr (.inl hj)⟩
    exact ⟨a, v, hv, hf, I, τ, E.jump (.inl ⟨i, r, rfl, hi, hj⟩), E.eq⟩
  have h1 : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → ∀ (i' : ℕ) (r' : MosaicRequest), (Q)[i']? = some r' → isRing r = true → r'.isJump = true → r'.address = r.address →
      firstAt (p.finite j ω) (p.scale j) m Q i' ≠ firstAt (p.finite j ω) (p.scale j) m Q i + 1 := by
    refine fin_ev fun i r hi => fin_ev fun i' r' hi' => ?_
    by_cases hr : isRing r = true
    swap; · exact .of_forall fun j h => absurd h hr
    by_cases hj : r'.isJump = true
    swap; · exact .of_forall fun j _ h => absurd h hj
    by_cases ha : r'.address = r.address
    swap; · exact .of_forall fun j _ _ h => absurd h ha
    obtain ⟨a, v, hv, hf, I, τ, J, e⟩ := ring i r hi hr
    obtain ⟨I', τ', E⟩ := lab_ends H hv hf (u := .first i') ⟨r', hi', ha, .inr (.inl hj)⟩
    filter_upwards [e, E.eq, P1683.jumps_far g hv (E.jump (.inl ⟨i', r', rfl, hi', hj⟩)) J] with j k1 k2 k3 _ _ _
    change firstAt _ _ _ _ _ = _ at k2
    rw [k1, k2]; exact k3.symm
  have h2 : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → isRing r = true → ∀ s ∈ {s | Occurs Q (child r.address s)},
      birthStep (p.finite j ω) r.address s ≠ firstAt (p.finite j ω) (p.scale j) m Q i + 1 := by
    refine fin_ev fun i r hi => ?_
    by_cases hr : isRing r = true
    swap; · exact .of_forall fun j h => absurd h hr
    obtain ⟨a, v, hv, hf, I, τ, J, e⟩ := ring i r hi hr
    refine ((births_finite Q r.address).eventually_all.2 fun s hs => ?_).mono fun j hj _ => hj
    obtain ⟨I', τ', E, -⟩ := birth_ends H hv hf hs
    filter_upwards [e, E.eq, P1683.jumps_far g hv (E.jump (.inr ⟨s, rfl⟩)) J] with j k1 k2 k3
    change birthStep _ _ _ = _ at k2
    rw [k1, k2]; exact k3.symm
  have h3 : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (Q)[i]? = some r → ∀ (i' : ℕ) (r' : MosaicRequest), (Q)[i']? = some r' → ∀ t ∈ {t | t ∈ r'.times}, isRing r = true → ∀ (lo hi : ℚ) (k : ℕ), t = MosaicTime.mark lo hi k →
      lo < hi → 0 ≤ mosaicTime m (MosaicTime.mark lo hi k) →
      ⌊F05.peelingTime (p.scale j) * mosaicTime m (MosaicTime.mark lo hi k)⌋₊ ≠ firstAt (p.finite j ω) (p.scale j) m Q i + 1 := by
    refine fin_ev fun i r hi => fin_ev fun i' r' hi' => (List.finite_toSet r'.times).eventually_all.2 fun t _ => ?_
    by_cases hr : isRing r = true
    swap; · exact .of_forall fun j h => absurd h hr
    by_cases ht : ∃ (lo hi : ℚ) (k : ℕ), t = MosaicTime.mark lo hi k ∧ lo < hi ∧ 0 ≤ mosaicTime m (MosaicTime.mark lo hi k)
    swap; · exact .of_forall fun j _ lo hi k h1 h2 h3 => absurd ⟨lo, hi, k, h1, h2, h3⟩ ht
    obtain ⟨lo, hh, k, rfl, hlt, h0⟩ := ht
    obtain ⟨a, v, hv, hf, I, τ, J, e⟩ := ring i r hi hr
    have hG := (H.quiet lo hh k hlt a v hv).1
    have E' : P1374.End p ω a v (fun j => ⌊F05.peelingTime (p.scale j) * ((mosaicTime m (MosaicTime.mark lo hh k)).toNNReal : ℝ)⌋₊)
        (mosaicTime m (MosaicTime.mark lo hh k)).toNNReal := .inl ⟨hG, fun _ => rfl⟩
    filter_upwards [e, P1648.ne_jump H hv J.1 J.2 E' (by intro h; rw [h] at hG; exact J.1 hG)] with j k1 k2 _ lo' hi' k' he _ _
    cases he
    rw [k1]
    rw [Real.coe_toNNReal _ h0] at k2
    exact k2.2
  filter_upwards [h1, h2, h3] with j k1 k2 k3
  exact ⟨fun i r hi hr i' r' hi' hj ha => k1 i r hi i' r' hi' hr hj ha, fun i r hi hr s hs => k2 i r hi hr s hs,
    fun i r hi hr i' r' hi' lo hh k ht hlt h0 => k3 i r hi i' r' hi' _ ht hr lo hh k rfl hlt h0⟩

end CriticalFK.P2134
