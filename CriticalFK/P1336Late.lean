import CriticalFK.P1683
import CriticalFK.P1336Side

/-! P1336: designated steps of late stages are not at the start, no two are neighbours, and each has a constant side. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1336
open S08 I01 P1153 P1374 P865 P1514 P1683

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}

theorem jumps_ev (H : Typ p ω m h) : ∃ sd : ℕ → F14.Side, ∀ᶠ j in atTop,
    (∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → r.isJump = true →
      firstAt (p.finite j ω) (p.scale j) m (mosaicRequests h) i ≠ 0) ∧
    (∀ (i i' : ℕ) (r r' : MosaicRequest), (mosaicRequests h)[i]? = some r → (mosaicRequests h)[i']? = some r' → r.isJump = true →
      r'.isJump = true → r'.address = r.address →
      firstAt (p.finite j ω) (p.scale j) m (mosaicRequests h) i' + 1 ≠ firstAt (p.finite j ω) (p.scale j) m (mosaicRequests h) i) ∧
    ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → r.isJump = true →
      ∀ e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1), (mosaicTrace (p.finite j ω) r.address)[
        firstAt (p.finite j ω) (p.scale j) m (mosaicRequests h) i]? = some e → sideOf e.step = sd i := by
  let q := mosaicRequests h
  have g := H.base
  have fin : ∀ Q : ℕ → ℕ → MosaicRequest → Prop, (∀ i r, q[i]? = some r → ∀ᶠ j in atTop, Q j i r) →
      ∀ᶠ j in atTop, ∀ i r, q[i]? = some r → Q j i r := by
    intro Q hQ
    have : ∀ᶠ j in atTop, ∀ i ∈ Iio q.length, ∀ r, q[i]? = some r → Q j i r := by
      refine (finite_Iio _).eventually_all.2 fun i hi => ?_
      have h1 := List.getElem?_eq_getElem (show i < q.length from hi)
      exact (hQ i _ h1).mono fun j hj r hr => by
        obtain rfl := Option.some.inj (h1.symm.trans hr); exact hj
    exact this.mono fun j hj i r hr => hj i (List.getElem?_eq_some_iff.mp hr).1 r hr
  have lab : ∀ {i : ℕ} {r : MosaicRequest}, q[i]? = some r → r.isJump = true → ∀ {a v}, (p.limit ω).tree a = .inr v →
      P873.Follows p ω r.address a → ∃ I τ, Ends p ω m h r.address a v (.first i) I τ ∧ G (path v) τ ≠ 0 ∧ At p ω a v I τ := by
    intro i r hi hr a v hv hf
    obtain ⟨I, τ, E⟩ := lab_ends H hv hf (u := .first i) ⟨r, hi, rfl, .inr (.inl hr)⟩
    exact ⟨I, τ, E, E.jump (.inl ⟨i, r, rfl, hi, hr⟩)⟩
  have node : ∀ {i : ℕ} {r : MosaicRequest}, q[i]? = some r → r.isJump = true → ∃ a v, (p.limit ω).tree a = .inr v ∧
      P873.Follows p ω r.address a := fun hi hr => node_of H (named_of_occurs (occurs_of hi (by
        rintro ⟨_, _, rfl⟩; simp [MosaicRequest.isJump] at hr)))
  have sides : ∀ i, ∃ s : F14.Side, ∀ r, q[i]? = some r → r.isJump = true → ∀ᶠ j in atTop,
      ∀ e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1),
        (mosaicTrace (p.finite j ω) r.address)[firstAt (p.finite j ω) (p.scale j) m q i]? = some e → sideOf e.step = s := by
    intro i
    by_cases hex : ∃ r, q[i]? = some r ∧ r.isJump = true
    swap
    · exact ⟨.left, fun r hi hr => (hex ⟨r, hi, hr⟩).elim⟩
    obtain ⟨r, hi, hr⟩ := hex
    obtain ⟨a, v, hv, hf⟩ := node hi hr
    obtain ⟨I, τ, E, h0, hI⟩ := lab hi hr hv hf
    obtain ⟨s, hs⟩ := side_ev g hv h0 hI
    refine ⟨s, fun r' hi' _ => ?_⟩
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    filter_upwards [hs, E.eq, hf] with j k1 k2 k3 e he
    change firstAt _ _ _ _ _ = _ at k2
    rw [k2, P1374.trace_same k3] at he
    exact k1 e he
  choose sd hsd using sides
  refine ⟨sd, ?_⟩
  have h1 := fin (fun j i r => r.isJump = true → firstAt (p.finite j ω) (p.scale j) m q i ≠ 0) fun i r hi => by
    by_cases hr : r.isJump = true
    swap
    · exact .of_forall fun j h => (hr h).elim
    obtain ⟨a, v, hv, hf⟩ := node hi hr
    obtain ⟨I, τ, E, h0, hI⟩ := lab hi hr hv hf
    have E0 : P1374.End p ω a v (fun _ => 0) 0 := .inl ⟨G_zero _, fun j => by simp⟩
    filter_upwards [E.eq, ends_ne g hv E.isEnd E0 (by rintro rfl; exact h0 (G_zero _))] with j k1 k2 _
    change firstAt _ _ _ _ _ = _ at k1
    rw [k1]; exact k2
  have h2 := fin (fun j i r => ∀ i' r', q[i']? = some r' → r.isJump = true → r'.isJump = true → r'.address = r.address →
      firstAt (p.finite j ω) (p.scale j) m q i' + 1 ≠ firstAt (p.finite j ω) (p.scale j) m q i) fun i r hi =>
    fin (fun j i' r' => r.isJump = true → r'.isJump = true → r'.address = r.address →
      firstAt (p.finite j ω) (p.scale j) m q i' + 1 ≠ firstAt (p.finite j ω) (p.scale j) m q i) fun i' r' hi' => by
    by_cases hr : r.isJump = true ∧ r'.isJump = true ∧ r'.address = r.address
    swap
    · exact .of_forall fun j a b d => (hr ⟨a, b, d⟩).elim
    obtain ⟨hr, hr', ha⟩ := hr
    obtain ⟨a, v, hv, hf⟩ := node hi hr
    obtain ⟨I, τ, E, J⟩ := lab hi hr hv hf
    obtain ⟨I', τ', E', J'⟩ := lab hi' hr' hv (ha ▸ hf)
    filter_upwards [E.eq, E'.eq, jumps_far g hv J J'] with j k1 k2 k3 _ _ _
    change firstAt _ _ _ _ _ = _ at k1
    change firstAt _ _ _ _ _ = _ at k2
    rw [k1, k2]; exact k3
  have h3 := fin (fun j i r => r.isJump = true → ∀ e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1),
      (mosaicTrace (p.finite j ω) r.address)[firstAt (p.finite j ω) (p.scale j) m q i]? = some e → sideOf e.step = sd i)
    fun i r hi => by
      by_cases hr : r.isJump = true
      · exact (hsd i r hi hr).mono fun j hj _ => hj
      · exact .of_forall fun j h => (hr h).elim
  filter_upwards [h1, h2, h3] with j k1 k2 k3
  exact ⟨k1, fun i i' r r' hi hi' hr hr' ha => k2 i r hi i' r' hi' hr hr' ha, k3⟩

end CriticalFK.P1336
