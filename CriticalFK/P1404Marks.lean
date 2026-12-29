import CriticalFK.P1404Pieces
import CriticalFK.P1404Raw

/-! P1404: the callers above the requests, the births of the pools and the values of the birth marks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865 P564
open P874 (IsFresh)

/-- The final clause of admissibility: one address for one disk. -/
def OneName (x : PalmSample) (q : MosaicRequests) : Prop :=
  ∀ r ∈ q, ∀ s ∈ q, ∀ i ≤ r.address.length, ∀ j ≤ s.address.length, ∀ c d,
      mosaicCaller x (r.address.take i) = some c → mosaicCaller x (s.address.take j) = some d →
      c.disk.key = d.disk.key → r.address.take i = s.address.take j

def firstTarget {n : ℕ+} {M : ST1.Decorated n} (c : FanCaller M) (T : ℕ → Option ℕ) : Option ℕ :=
  if h : ∃ j, ∃ t, T j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active then some (Nat.find h) else none

theorem targetPool_eq {x : PalmSample} {a : S12.Address} {c} (hc : mosaicCaller x a = some c) :
    targetPoolIndex x a = firstTarget c (c.targetAt x.2.1) := by
  simp only [targetPoolIndex, hc]
  rfl

theorem poolBirth_eq {x : PalmSample} {a : S12.Address} {c} (hc : mosaicCaller x a = some c) :
    poolBirth x a = a.take (((List.range (a.length+1)).find? fun j =>
      ((mosaicCaller x (a.take j)).map (fun d => decide (d.poolKey = c.poolKey))).getD false).getD a.length) := by
  simp only [poolBirth, hc]
  refine congrArg (fun f => a.take (((List.range (a.length+1)).find? f).getD a.length)) (funext fun j => ?_)
  cases mosaicCaller x (a.take j) <;> simp

/-- A requested caller other than the target of a bare `.start` is needed. -/
theorem mark_needs {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} (A : Alive x P q m) {i : ℕ} {r : MosaicRequest}
    (hi : q[i]? = some r) (hc : ¬ IsCentral r) (hs : ∀ a, r ≠ .terminal a .start) : ∃ l j r', Needs x P q m r.address l j r' := by
  by_cases hf : IsFresh r
  · obtain ⟨a, rfl⟩ := hf
    exact fresh_needs A hi
  have hv := A.valid i r hi
  have hp : Plain r := ⟨hc, fun a h => hf ⟨a, h⟩⟩
  have hl : 0 < (readMosaicPiece x P q m i r).last := by
    cases r with
    | fresh b => exact absurd rfl (hp.2 b)
    | central s u => exact absurd ⟨s, u, rfl⟩ hc
    | sweep b s u => exact (Nat.zero_le _).trans_lt hv.2.2.2.2.2.1
    | terminal b s => exact hv.2.2.2.2 fun h => hs b (by rw [h])
    | bridge b ε | face b ε | chunk b ε s u =>
      obtain ⟨c, hc'⟩ := caller_of hv hc
      obtain ⟨e, z, -, -, hl, -⟩ := jump_read hc' rfl rfl hv
      rw [hl]; omega
  exact ⟨0, i, r, hi, hp, .inl ⟨rfl, hl⟩⟩

theorem caller_root {x : PalmSample} {a : S12.Address} {c} (h : mosaicCaller x a = some c) :
    ∃ D : EmbeddedDisk (ST1.representative x.2.1.1.1), ∀ u : Seeds,
      mosaicCaller (P1302.setTape x u) [] = some (freshCaller (P1302.setTape x u).2.1 D true) := by
  obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨pair.1, fun u => Option.bind_eq_some_iff.2 ⟨pair, hp, rfl⟩⟩

section
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {u : Seeds} (A : Alive x P q m) (H : Hidden x P q m u)
include A H

/-- Every caller above a request keeps its disk. -/
theorem prefix_twin {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (j : ℕ) :
    ∃ c c', mosaicCaller x (r.address.take j) = some c ∧ mosaicCaller (P1302.setTape x u) (r.address.take j) = some c' ∧ Twin x u c c' := by
  have hroot : ∀ {a c}, mosaicCaller x a = some c →
      ∃ c c', mosaicCaller x [] = some c ∧ mosaicCaller (P1302.setTape x u) [] = some c' ∧ Twin x u c c' := by
    intro a c h
    obtain ⟨D, hD⟩ := caller_root h
    exact ⟨_, _, hD x.2.1.2, hD u, twin_fresh x u D true⟩
  by_cases hc : IsCentral r
  · obtain ⟨s, v, rfl⟩ := hc
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (A.valid i _ hi).2.1
    have hz : mosaicState x [] 0 = some z := hz
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz
    have : (MosaicRequest.central s v).address.take j = [] := List.take_nil
    rw [this]
    exact hroot hc
  have hnc := hc
  obtain ⟨c, hc⟩ := caller_of (A.valid i r hi) hc
  obtain ⟨i', r', hi', hr', ha⟩ : ∃ i' r', q[i']? = some r' ∧ Plain r' ∧ Under r.address r'.address := by
    by_cases hf : IsFresh r
    · obtain ⟨a, rfl⟩ := hf
      obtain ⟨l, j, r', hN⟩ := fresh_needs A hi
      exact ⟨j, r', hN.1, hN.2.1, hN.occurs.1⟩
    · exact ⟨i, r, hi, ⟨hnc, fun a h => hf ⟨a, h⟩⟩, .refl⟩
  rcases take_under r.address j with h | h
  · rw [h]; exact hroot hc
  · obtain ⟨d, hd, -⟩ := under_some h hc
    obtain ⟨d', hd', T⟩ := twin_of A H hi' hr' (h.trans ha) hd
    exact ⟨d, d', hd, hd', T⟩

theorem oneName_new (h : OneName x q) : OneName (P1302.setTape x u) q := by
  intro r hr s hs i hi j hj c d hc hd hk
  obtain ⟨i1, h1⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨i2, h2⟩ := List.mem_iff_getElem?.1 hs
  obtain ⟨c1, c1', a1, a2, T⟩ := prefix_twin A H h1 i
  obtain ⟨d1, d1', b1, b2, S⟩ := prefix_twin A H h2 j
  obtain rfl := Option.some.inj (a2.symm.trans hc)
  obtain rfl := Option.some.inj (b2.symm.trans hd)
  refine h r hr s hs i hi j hj c1 d1 a1 b1 ?_
  rw [← T.disk, ← S.disk]; exact hk

theorem birth_same {a : S12.Address} {l i : ℕ} {r : MosaicRequest} (hN : Needs x P q m a l i r) :
    poolBirth (P1302.setTape x u) a = poolBirth x a := by
  obtain ⟨c, hc⟩ := hN.caller A
  rw [poolBirth_eq hc, poolBirth_eq ((caller_agree A H a hN).trans hc)]
  refine congrArg (fun o : Option ℕ => a.take (o.getD a.length)) (List.find?_congr fun j hj => ?_)
  have ht : a.take j = r.address.take (min j a.length) := by
    obtain ⟨-, h⟩ := hN.occurs.1.length
    conv_lhs => rw [← h]
    rw [List.take_take]
  rw [ht]
  obtain ⟨d, d', hd, hd', T⟩ := prefix_twin A H hN.1 (min j a.length)
  rw [hd, hd']
  exact congrArg (fun k : List ℕ => decide (k = c.poolKey)) T.pool

theorem markKeys_same {a : S12.Address} {l i : ℕ} {r : MosaicRequest} (hN : Needs x P q m a l i r) :
    callerMarkKeys (P1302.setTape x u) a = callerMarkKeys x a := by
  obtain ⟨c, hc⟩ := hN.caller A
  unfold callerMarkKeys
  rw [birth_same A H hN, targetPool_eq hc, targetPool_eq ((caller_agree A H a hN).trans hc), (target_agree A H hN hc).1]
  rfl

omit H in
/-- The birth of a needed pool is needed. -/
theorem birth_needs (h1 : OneName x q) {a : S12.Address} {l i : ℕ} {r : MosaicRequest} (hN : Needs x P q m a l i r) :
    ∃ l' , Needs x P q m (poolBirth x a) l' i r := by
  obtain ⟨c, hc⟩ := hN.caller A
  have key : ∀ b, Under b a → ∃ l', Needs x P q m b l' i r := by
    intro b hb
    by_cases h : b = a
    · subst h; exact ⟨l, hN⟩
    · exact needs_up A hN.1 hN.2.1 hb hN.occurs.1 h
  rw [poolBirth_eq hc]
  cases hf : (List.range (a.length+1)).find? fun j =>
      ((mosaicCaller x (a.take j)).map (fun d => decide (d.poolKey = c.poolKey))).getD false with
  | none => exact key _ (by simp only [Option.getD_none, List.take_length]; exact .refl)
  | some j =>
    rcases take_under a j with h | h
    · simp only [Option.getD_some, h]
      have h2 := List.find?_some hf
      rw [h] at h2
      obtain ⟨D, hD⟩ := caller_root hc
      have hD : mosaicCaller x [] = some (freshCaller x.2.1 D true) := hD x.2.1.2
      rw [hD] at h2
      have h2 : D.key = c.poolKey := of_decide_eq_true h2
      obtain ⟨b, d, hb, hd, hk, -⟩ := pool_origin a hc
      have hb' := Under.length (hb.trans hN.occurs.1)
      have hr := List.mem_of_getElem? hN.1
      have := h1 r hr r hr 0 (Nat.zero_le _) b.length hb'.1 _ d (by rw [List.take_zero]; exact hD) (by rw [hb'.2]; exact hd)
        (h2.trans hk.symm)
      rw [List.take_zero, hb'.2] at this
      exact key _ (this ▸ hb)
    · exact key _ h

theorem value_same {a : S12.Address} {l i : ℕ} {r : MosaicRequest} (hN : Needs x P q m a l i r) (j : ℕ) :
    birthMarkValue (P1302.setTape x u) (a, j) = birthMarkValue x (a, j) := by
  obtain ⟨c, hc⟩ := hN.caller A
  have hc' := (caller_agree A H a hN).trans hc
  have ht := (target_agree A H hN hc).1
  cases j with
  | zero => simp only [birthMarkValue, hc, hc']
  | succ j =>
    simp only [birthMarkValue, hc, hc']
    exact congrArg (fun T : ℕ → Option ℕ => (((T j).map fun t => c.originalRim.idxOf t).getD 0 : ℤ)) ht

end

section
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {u : Seeds} (A : Alive x P (mosaicRequests h) m)
  (H : Hidden x P (mosaicRequests h) m u)
include A

/-- Every mark of a chart is read at a needed request. -/
theorem marks_needs {b : BirthMark} (hb : b ∈ chartMarkKeys x h) :
    ∃ a l i r, Needs x P (mosaicRequests h) m a l i r ∧ b.1 = poolBirth x a := by
  obtain ⟨r, hr, hb⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hb)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  have key : b ∈ callerMarkKeys x r.address → b.1 = poolBirth x r.address := by
    intro h
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
      rfl
  have hc : ¬ IsCentral r := by rintro ⟨s, v, rfl⟩; cases hb
  have hs : ∀ a, r ≠ .terminal a .start := by rintro a rfl; cases hb
  obtain ⟨l, j, r', hN⟩ := mark_needs A hi hc hs
  refine ⟨_, l, j, r', hN, key ?_⟩
  split at hb
  · cases hb
  · cases hb
  · exact hb

include H in
theorem chartMarks_same : chartMarkKeys (P1302.setTape x u) h = chartMarkKeys x h := by
  unfold chartMarkKeys
  refine congrArg List.dedup ?_
  simp only [List.flatMap]
  refine congrArg List.flatten (List.map_congr_left fun r hr => ?_)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  split
  · rfl
  · rfl
  · rename_i h1 h2
    obtain ⟨l, j, r', hN⟩ := mark_needs A hi (by rintro ⟨s, v, rfl⟩; exact h2 _ _ rfl) (fun a h => h1 a h)
    exact markKeys_same A H hN

end
end CriticalFK.P1404
