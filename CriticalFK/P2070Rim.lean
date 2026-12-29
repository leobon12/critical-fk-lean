import CriticalFK.P2070Close
import CriticalFK.P1805

/-! P2070: `RimStep`, i.e. `P1805.Gap9_of` for two codes. The child is cut off by the same bridge in both codes (`TwinWalk.born`), on the same side (`TwinWalk.side`); the wrap around the root is decided by the type (`SameLift2`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P1805 (jump place_step slot_lies born_at first_born next_cases under_prefix)
open P865 (Occurs)
open P873 (child child_length)

variable {c c' : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {a a' : S12.Address} {s : ℕ}

/-- **One code**: the difference of the two places of a slot, at one realization. -/
theorem step_value {q : Row} (hq : q.In c) (hon : OnRim c q a) (hpre : child a s <+: q.address c) (hne : child a s ≠ []) {i r} (hi : (reqs c)[i]? = some r) (hju : r.isJump = true)
    (hra : r.address = a) (hx : c.Realized x P m) (hB : Born c x P m i (child a s)) : ∃ e k σ, jumpEvent c x P m i = some e ∧ e.step = .bridge σ k ∧
      rimPos x (child a s) (slot c q x P m) - rimPos x a (slot c q x P m) = jump σ (rimPos x a (slot c q x P m) < sourceAt x a)
        (sideLen ((piece c x P m i).bind (·.before)) σ - sideLen (mosaicState x a 0) σ) (sourceAt x a) (rim x a).length (rim x (child a s)).length := by
  obtain ⟨k1, k2⟩ := slot_lies hq hx hne hpre
  obtain ⟨e, σ, k, h1, h2, h3, h4⟩ := place_step k1 (hon x P m hx) k2
  obtain ⟨e', g1, g2, g3⟩ := born_at hx hi hju hra hB h3
  obtain rfl := Option.some.inj (h1.symm.trans g1)
  refine ⟨e, k, σ, g2, h2, ?_⟩
  have hz : sideLen (mosaicState x a 0) σ = P965.sideLen x a 0 σ := by unfold sideLen P965.sideLen; cases mosaicState x a 0 <;> rfl
  rw [h4, g3, hz]

theorem not_birth {q : Row} (hpre : child a s <+: q.address c) : ¬ AtBirth c q.consumer.1 a := by
  intro h
  have : q.address c = a := by
    have h : (reqs c)[q.consumer.1]? = _ := h
    rw [Row.address, h]; rfl
  have h1 := hpre.length_le
  rw [this, child_length] at h1
  omega

theorem rimStep : RimStep := by
  intro c c' K hL hL' hL2 led q hq a n a' n' hM hpre hon hon2
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  have hla : a'.length = a.length := by have := mate_length K.form hM; simpa using this
  have hMa : Mate c c' a a' := by
    have := mate_take K.form hM a.length
    rwa [List.take_left, ← hla, List.take_left] at this
  have hne : a ++ [n] ≠ [] := by simp
  have hap : a <+: q.address c := (List.prefix_append _ _).trans hpre
  -- children
  obtain ⟨s, hs⟩ : ∃ s, a ++ [n] = child a s := by
    rcases next_cases a n with ⟨rfl, rfl⟩ | h
    · obtain ⟨⟨d, hd⟩, w, hw, hwv⟩ := slot_lies hq h0 hne hpre
      obtain ⟨p, hp⟩ := P1805.place_rim (hon x0 P0 m0 h0)
      obtain ⟨w', hw', hwv'⟩ := hp.lies
      obtain rfl := P656.sideNumber_injective (hwv.trans hwv'.symm)
      exact absurd hw (Set.disjoint_left.1 (P1805.roots_apart hd) hw')
    · exact h
  have hqa := K.adr (consumer_lt hq h0)
  have hpre' : a' ++ [n'] <+: q.address c' := (prefix_iff K.form hqa hM).1 hpre
  obtain ⟨x1, P1, m1, h1⟩ := K.real'
  have hq' := K.row_in hq
  have hon' : OnRim c' q a' := fun x P m hx => (((hL2 q hq _ _ _ _ _ _ h0 hx).type a a' hMa hap).1).1 (hon _ _ _ h0)
  obtain ⟨s', hs'⟩ : ∃ s, a' ++ [n'] = child a' s := by
    rcases next_cases a' n' with ⟨rfl, rfl⟩ | h
    · obtain ⟨⟨d, hd⟩, w, hw, hwv⟩ := slot_lies hq' h1 (by simp) hpre'
      obtain ⟨p, hp⟩ := P1805.place_rim (hon' x1 P1 m1 h1)
      obtain ⟨w', hw', hwv'⟩ := hp.lies
      obtain rfl := P656.sideNumber_injective (hwv.trans hwv'.symm)
      exact absurd hw (Set.disjoint_left.1 (P1805.roots_apart hd) hw')
    · exact h
  have hne' : a' ++ [n'] ≠ [] := by simp
  rw [hs] at hpre hne hM ⊢
  rw [hs'] at hpre' hne' hM ⊢
  -- the bridge
  have hKs : Known c (child a s) := hM.known
  obtain ⟨r, hr, hrp⟩ := hKs
  have hocc : Occurs (reqs c) (child a s) := ⟨r, hr, by rintro ⟨_, _, rfl⟩; exact hne (List.prefix_nil.1 hrp), under_prefix hne hrp⟩
  obtain ⟨i, r', hi, hju, hra', hB0⟩ := first_born h0 K.normal.chains hocc (hocc.up (.single ⟨s, rfl⟩))
  obtain ⟨r2, hi2, hsr, -⟩ := form_get K.form hi
  have hju2 : r2.isJump = true := by rw [SR.jump hsr]; exact hju
  have hra2 : r2.address = a' := (mate_inj K.form (mate_address K.form hi hi2) hMa).1 hra'
  have hB1 : ∀ x P m, c.Realized x P m → Born c x P m i (child a s) := fun x P m hx => ((K.steady.1 _ _ _ _ _ _ h0 hx).born i r' _ hi hju hM.known).1 hB0
  have hB2 : ∀ x P m, c'.Realized x P m → Born c' x P m i (child a' s') := fun x P m hx => by
    obtain ⟨j, t, t', l, g1, g2, g3, g4, g5⟩ := hM
    have := (K.walk _ _ _ _ _ _ h0 hx).born i r' j t t' l hi hju g1 g2 g3
    rw [← g4, ← g5] at this
    exact this.1 hB0
  have v1 := fun x P m (hx : c.Realized x P m) => step_value hq hon hpre hne hi hju hra' hx (hB1 x P m hx)
  have v2 := fun x P m (hx : c'.Realized x P m) => step_value hq' hon' hpre' hne' hi2 hju2 hra2 hx (hB2 x P m hx)
  obtain ⟨e0, k0, σ, hj0, hs0, -⟩ := v1 _ _ _ h0
  have hmv : moves r' = true := by cases r' <;> first | rfl | cases hju
  have aS := led.source a a' hMa (.inl ⟨_, List.mem_of_getElem? hi, hra', by cases r' <;> first | rfl | cases hju⟩)
  have aD := led.before i _ _ σ hi hi2 hmv
  rw [hra', hra2] at aD
  have aR := led.perimeter a a' hMa
  have ak := led.perimeter _ _ hM
  set b : Prop := rimPos x0 a (slot c q x0 P0 m0) < sourceAt x0 a with hb
  have main : TwinOn c c' (fun x P m => jump σ b (sideLen ((piece c x P m i).bind (·.before)) σ - sideLen (mosaicState x a 0) σ) (sourceAt x a) (rim x a).length (rim x (child a s)).length)
      fun x P m => jump σ b (sideLen ((piece c' x P m i).bind (·.before)) σ - sideLen (mosaicState x a' 0) σ) (sourceAt x a') (rim x a').length (rim x (child a' s')).length := by
    cases σ with
    | left => exact ((aD.sub (.const 1)).sub aS).add (by by_cases h : b <;> simp only [h, ite_true, ite_false]; exacts [aR, .const 0])
    | right => exact ((ak.sub aS).sub aD).sub (by by_cases h : b <;> simp only [h, ite_true, ite_false]; exacts [.const 0, aR])
  refine main.congr (fun x P m hx => ?_) fun x P m hx => ?_
  · obtain ⟨e, k, τ, hj, hs1, hv⟩ := v1 _ _ _ hx
    have hside := (K.steady.1 _ _ _ _ _ _ h0 hx).side i _ hi hju
    rw [hj0, hj] at hside
    obtain rfl : σ = τ := by simpa [hs0, hs1, F14.Step.side] using hside
    have hbb : b = (rimPos x a (slot c q x P m) < sourceAt x a) := propext ((hL q hq _ _ _ _ _ _ h0 hx).lift a hap (hon _ _ _ h0) fun h => not_birth hpre h.1).1
    rw [hv, hbb]
  · obtain ⟨e, k, τ, hj, hs1, hv⟩ := v2 _ _ _ hx
    have hside := (K.walk _ _ _ _ _ _ h0 hx).side i _ hi hju
    rw [hj0, hj] at hside
    obtain rfl : σ = τ := by simpa [hs0, hs1, F14.Step.side] using hside
    have hbb : b = (rimPos x a' (slot c' q x P m) < sourceAt x a') :=
      propext (((hL2 q hq _ _ _ _ _ _ h0 hx).type a a' hMa hap).2 (hon _ _ _ h0) fun h => not_birth hpre h.1).1
    rw [hv, hbb]

end CriticalFK.P2070
#print axioms CriticalFK.P2070.rimStep
