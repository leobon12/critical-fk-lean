import CriticalFK.P2221Low
import CriticalFK.P2178Plan
import CriticalFK.P2177
import CriticalFK.P1649Sweep

/-! P2221: **`P2178.Gap5`**, the interfaces of a passage. The slots which a passage loses, and those which are new, are intervals of the side lists (`P1649.lost_reads`, `new_reads`); their lengths are side minus running minimum, up to one slot, and `P2221Low` gives the limits. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2221
open S08 I01 P1548 P2153 P2178 P2177
open P1153 (path)
open P1311 (fs sd cd)
open P2036 (nd)
open P598 (nodeAt sideOf lifeOf)

/-! ### One finite map -/
section finite
variable {x : PalmSample} {A a : S12.Address}

theorem state_ex {c} (hc : mosaicCaller x A = some c) {i : ℕ} (hi : i ≤ (mosaicTrace x A).length) : ∃ z, mosaicState x A i = some z := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact ⟨_, by simp only [mosaicState, hc, Option.bind_eq_bind, Option.bind_some, ite_true]; rfl⟩
  · have e : mosaicTrace x A = callerTrace x.2.1 c := by simp [mosaicTrace, hc]
    rw [e] at hi
    refine ⟨((callerTrace x.2.1 c)[i - 1]'(by omega)).after, ?_⟩
    simp only [mosaicState, hc, Option.bind_eq_bind, Option.bind_some, h0.ne', ite_false, List.getElem?_eq_getElem (show i - 1 < (callerTrace x.2.1 c).length by omega), Option.map_some]

theorem state_same (hf : mosaicCaller x A = finiteCaller x a) (i : ℕ) : mosaicState x A i = requestState x a i := by simp only [mosaicState, requestState, hf]

theorem len_eq (hf : mosaicCaller x A = finiteCaller x a) {i : ℕ} {z} (hz : mosaicState x A i = some z) (k : Fin 2) : P965.sideLen x A i (sideName k) = sd (fs x a i) k := by
  rw [P1649.sideLen_eq hz, ← P1311.state_sides hf hz]
  fin_cases k <;> rfl

theorem low_eq (hf : mosaicCaller x A = finiteCaller x a) {c} (hc : mosaicCaller x A = some c) {l r : ℕ} (hr : r ≤ (mosaicTrace x A).length) (k : Fin 2) :
    P965.low x A l r (sideName k) = least x a l r k := by
  unfold P965.low least
  congr 1; ext n
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun h2 => ?_
  obtain ⟨z, hz⟩ := state_ex hc (h2.trans hr)
  rw [len_eq hf hz]

theorem label_iff {b : SlotFrame} {s : F14.Side} {ℓ n : ℕ} : (sideLabels b s)[n]? = some (ℓ,n) ↔ (b.active :: (b.sideList s).reverse)[n]? = some ℓ := by
  unfold sideLabels
  rw [List.getElem?_zipIdx]
  cases (b.active :: (b.sideList s).reverse)[n]? <;> simp

theorem label_mem {b : SlotFrame} {s : F14.Side} {ℓ n : ℕ} : (ℓ,n) ∈ sideLabels b s ↔ (sideLabels b s)[n]? = some (ℓ,n) := by
  rw [label_iff]; unfold sideLabels; exact List.mem_zipIdx_iff_getElem?

/-- A filtered side which reads the places from T to B - 1. -/
theorem part_mem {i : ℕ} {s : F14.Side} {z : PeelState (ST1.representative x.2.1.1.1)} (hz : mosaicState x A i = some z) {L : List ℕ} {T B : ℕ}
    (H : P1649.Reads ((z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ L)) (T : ℕ) (B : ℕ) (P1649.Dep x A i s)) :
    ((sideLabels z.frame s).filter fun a => a.1 ∉ L).length = B - T ∧ ∀ n ℓ, ((ℓ,n) ∈ (sideLabels z.frame s).filter (fun a => a.1 ∉ L) → (sideLabels z.frame s)[n]? = some (ℓ,n)) ∧
      (T ≤ n → n < B → (sideLabels z.frame s)[n]? = some (ℓ,n) → (ℓ,n) ∈ (sideLabels z.frame s).filter fun a => a.1 ∉ L) := by
  obtain ⟨h1, h2⟩ := H
  refine ⟨?_, fun n ℓ => ⟨fun h => label_mem.1 (List.mem_filter.1 h).1, fun h3 h4 h5 => List.mem_filter.2 ⟨label_mem.2 h5, ?_⟩⟩⟩
  · have := congrArg List.length (P1649.fst_filter z.frame s L)
    rw [List.length_map] at this
    rw [this, h1]; omega
  · have k1 : n - T < ((z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ L)).length := by omega
    have k2 := (h2 _ _ (List.getElem?_eq_getElem k1) ℓ).1 (by
      have := ((P1649.side_reads s hz).2 n ℓ (label_iff.1 h5) ℓ).2 rfl
      rwa [show ((T : ℤ) + ((n - T : ℕ) : ℤ)) = 0 + n by omega])
    have k3 := List.getElem_mem k1
    rw [k2] at k3
    exact (List.mem_filter.1 k3).2

end finite

/-! ### Limits -/
section limit
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address}

theorem near_two {m n : ℕ} (h1 : m ≤ n + 2) (h2 : n ≤ m + 2) : |(m : ℝ) - n| ≤ 2 := by
  have h1 : (m : ℝ) ≤ n + 2 := by exact_mod_cast h1
  have h2 : (n : ℝ) ≤ m + 2 := by exact_mod_cast h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An interface which consists, up to two numbers, of the slots below N, where N over the scale tends to L. -/
theorem shown_of {F : ℕ → List (ℕ × ℕ)} {S : ℕ → ℕ → ℕ → Prop} {N : ℕ → ℝ} {L : ℝ} (hP : Tendsto y.primary.scale atTop atTop) (hN : Tendsto (fun j => N j / y.primary.scale j) atTop (𝓝 L))
    (h1 : ∀ᶠ j in atTop, |((F j).length : ℝ) - N j| ≤ 2) (h2 : ∀ᶠ j in atTop, ∀ n ℓ : ℕ, ((ℓ,n) ∈ F j → S j n ℓ) ∧ (0 < n → (n : ℝ) < N j → S j n ℓ → (ℓ,n) ∈ F j)) : Shown y F S L := by
  have z : Tendsto (fun j => 2 / y.primary.scale j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  constructor
  · have lo := hN.sub z
    have up := hN.add z
    rw [sub_zero] at lo
    rw [add_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_ <;> filter_upwards [h1, hP.eventually_gt_atTop 0] with j k1 k2
    · rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith [(abs_le.1 k1).1]) k2.le
    · rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [(abs_le.1 k1).2]) k2.le
  · intro ψ hψ
    filter_upwards [h2, hN.eventually_const_lt hψ, hP.eventually_gt_atTop 0] with j k1 k2 k3 n ℓ hn
    rw [lt_div_iff₀ k3] at k2
    exact ⟨(k1 n ℓ).1, fun h0 => (k1 n ℓ).2 h0 (hn.trans_lt k2)⟩

theorem start_stop {v : S12.PrimaryNode} {f : ℕ → ℕ} {s : ℝ≥0} (g : P1374.Base y.primary ω) (hv : (y.primary.limit ω).tree a = .inr v) (h : P966.StartAt y.primary ω a v f s) : P1823.Stop y.primary ω a v 1 f s := by
  refine ⟨h.tendsto g hv, fun hG => ?_⟩
  rcases h with ⟨h0, -⟩ | ⟨-, h1, h2⟩
  · exact absurd h0 hG
  · exact ⟨_, h1, h2.mono fun j hj => by omega⟩

theorem stop_stop {v : S12.PrimaryNode} {f : ℕ → ℕ} {s : ℝ≥0} (g : P1374.Base y.primary ω) (hv : (y.primary.limit ω).tree a = .inr v) (h : P966.StopAt y.primary ω a v f s) : P1823.Stop y.primary ω a v 0 f s := by
  refine ⟨h.tendsto g hv, fun hG => ?_⟩
  rcases h with ⟨h0, -⟩ | ⟨-, h1⟩
  · exact absurd h0 hG
  · exact ⟨_, h1, .of_forall fun j => rfl⟩

/-- **One passage at one good sample.** -/
theorem sweeps_of {b : Block Ω} (S : Site y b.ω b.u) (hc : ∀ᶠ j in atTop, b.e.1.Realized (y.primary.finite j b.ω) (y.primary.scale j) b.u) (e : surfaceInput y b.ω = b.r.1.1)
    (hR : ReadsAll b.r.1.1 b.h b.u b.J b.π) : Sweeps y b := by
  intro p i a c d hp s t v hs ht hv hst _
  obtain ⟨A, τ, τ', hr, hA, k1, k2⟩ : Reads b.r.1.1 (mosaicRequests b.h) b.u i (.sweep a c d) := by
    obtain ⟨l1, m1⟩ := List.getElem?_eq_some_iff.1 hp.1
    obtain ⟨l2, m2⟩ := List.getElem?_eq_some_iff.1 hp.2
    have := (List.forall₂_iff_get.1 hR).2 p l1 l2
    simp only [List.get_eq_getElem, m1, m2] at this
    exact this
  have hr' : (mosaicRequests b.e.1.key.requests)[i]? = some (.sweep A τ τ') := hr
  have F := fine_at S e
  obtain rfl : v = nd (surfaceInput y b.ω) a := by rw [e]; exact Option.some.inj (hv.symm.trans (node_at S e a))
  have hA' : P1995.TreeName (surfaceInput y b.ω) A a := e ▸ hA
  obtain ⟨s₁, t₁, c1, c2, -⟩ := sweep_out S hc hr' hA'
  obtain rfl := P2148.at_only F (stop_from F (e ▸ c1) k1) hs
  obtain rfl := P2148.at_only F (stop_to F (e ▸ c2) k2) ht
  have hl : P1311.Legal y.primary b.ω b.u b.h := hc.mono fun j hj => hj.1.2.1
  have hf : P873.Follows y.primary b.ω A a := P2135.follows_of S.fit hl hr hA'
  have q1 := start_at S hf c1
  have q2 := stop_at S hf c2
  have g := S.mark
  have w := S.node a
  have hP := g.base.scale
  set f := fun j => requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A τ with hfd
  set h := fun j => requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A τ' with hhd
  have hV : ∀ᶠ j in atTop, f j < h j ∧ h j ≤ (mosaicTrace (y.primary.finite j b.ω) A).length := (hl.at hr).mono fun j hj => by
    have h4 : f j < h j := hj.2.2.2.2.2.1
    have h5 : (((mosaicTrace (y.primary.finite j b.ω) A).drop (f j)).take (h j - f j)).length = h j - f j := hj.2.2.2.2.2.2
    rw [List.length_take, List.length_drop] at h5
    exact ⟨h4, by omega⟩
  refine ⟨f, h, start_stop g.base w q1, stop_stop g.base w q2, fun k => ?_⟩
  obtain ⟨M, M0, hM, lim⟩ := low_limit g.base w q1 q2 hst (hV.mono fun j hj => hj.1.le) k
  have side1 := start_sides S q1 k
  have side2 := stop_sides g w q2 k
  -- the finite facts
  have fin : ∀ᶠ j in atTop, ∃ z z', requestState (y.primary.finite j b.ω) a (f j) = some z ∧ requestState (y.primary.finite j b.ω) a (h j) = some z' ∧
      (∃ T ≤ 1, least (y.primary.finite j b.ω) a (f j) (h j) k ≤ sd (fs (y.primary.finite j b.ω) a (f j)) k ∧
        P1649.Reads ((z.frame.active :: (z.frame.sideList (sideName k)).reverse).filter fun a => decide (a ∉ z'.disk.boundary)) (0 : ℕ)
          ((sd (fs (y.primary.finite j b.ω) a (f j)) k + 1 - (least (y.primary.finite j b.ω) a (f j) (h j) k + T) : ℕ) : ℤ) (P1649.Dep (y.primary.finite j b.ω) A (f j) (sideName k))) ∧
      (∃ T ≤ 1, least (y.primary.finite j b.ω) a (f j) (h j) k ≤ sd (fs (y.primary.finite j b.ω) a (h j)) k ∧
        P1649.Reads ((z'.frame.active :: (z'.frame.sideList (sideName k)).reverse).filter fun a => decide (a ∉ z.disk.boundary)) (T : ℕ)
          ((sd (fs (y.primary.finite j b.ω) a (h j)) k + 1 - least (y.primary.finite j b.ω) a (f j) (h j) k : ℕ) : ℤ) (P1649.Dep (y.primary.finite j b.ω) A (h j) (sideName k))) ∧
      b.face y (i,false,(k : ℕ)) j = (sideLabels z.frame (sideName k)).filter (fun a => a.1 ∉ z'.disk.boundary) ∧
      b.face y (i,true,(k : ℕ)) j = (sideLabels z'.frame (sideName k)).filter (fun a => a.1 ∉ z.disk.boundary) := by
    filter_upwards [hV, hf, P1374.call_ev g.base w] with j ⟨h1, h2⟩ h3 ⟨c, hc⟩
    have hc' := h3.trans hc
    obtain ⟨z, hz⟩ := state_ex hc' (h1.le.trans h2)
    obtain ⟨z', hz'⟩ := state_ex hc' h2
    have al : P1649.Alive (y.primary.finite j b.ω) A := ⟨⟨c, hc'⟩, by omega⟩
    have R1 := P1649.lost_reads al h1 (sideName k) hz hz' rfl
    have R2 := P1649.new_reads al h1 (sideName k) hz hz' rfl
    rw [len_eq h3 hz, low_eq h3 hc' h2] at R1
    rw [len_eq h3 hz', low_eq h3 hc' h2] at R2
    refine ⟨z, z', state_same h3 _ ▸ hz, state_same h3 _ ▸ hz', ⟨_, ?_, least_le le_rfl h1.le k, R1⟩, ⟨_, ?_, least_le h1.le le_rfl k, R2⟩, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · have hz1 : mosaicState (y.primary.finite j b.ω) A (requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A τ) = some z := hz
      have hz2 : mosaicState (y.primary.finite j b.ω) A (requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A τ') = some z' := hz'
      unfold Block.face chartInterface
      rw [P1179.pieces_get hr]
      simp only [MosaicPiece.inputs, readMosaicPiece, MosaicRequest.address, hz1, hz2, PeelState.freshSides]
      fin_cases k <;> rfl
    · have hz1 : mosaicState (y.primary.finite j b.ω) A (requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A τ) = some z := hz
      have hz2 : mosaicState (y.primary.finite j b.ω) A (requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A τ') = some z' := hz'
      unfold Block.face chartInterface
      rw [P1179.pieces_get hr]
      simp only [MosaicPiece.outputs, readMosaicPiece, MosaicRequest.address, hz1, hz2, PeelState.freshSides]
      fin_cases k <;> rfl
  refine ⟨Function.leftLim (cd (path (nd (surfaceInput y b.ω) a)) k) t₁, path (nd (surfaceInput y b.ω) a) s₁ k - M, Function.leftLim (cd (path (nd (surfaceInput y b.ω) a)) k) t₁ - M,
    ⟨P1311.cd_left _ _ _, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [show sideOf (nd (surfaceInput y b.ω) a) k s₁ - (path (nd (surfaceInput y b.ω) a) s₁ k - M) = M from sub_sub_cancel _ _]; exact hM
  · rw [sub_sub_cancel]; exact hM
  · exact sub_le_self _ M0
  · refine shown_of (N := fun j => (sd (fs (y.primary.finite j b.ω) a (f j)) k : ℝ) - least (y.primary.finite j b.ω) a (f j) (h j) k) hP ((side1.sub lim).congr fun j => (sub_div _ _ _).symm) ?_ ?_ <;>
      filter_upwards [fin, hf] with j ⟨z, z', hz, hz', ⟨T, T1, le1, R⟩, _, e1, _⟩ h3
    · have := (part_mem (state_same h3 _ ▸ hz) R).1
      rw [e1, this, ← Nat.cast_sub le1]
      exact near_two (by omega) (by omega)
    · intro n ℓ
      obtain ⟨m1, m2⟩ := (part_mem (state_same h3 _ ▸ hz) R).2 n ℓ
      rw [e1]
      refine ⟨fun h => ⟨z, hz, m1 h⟩, fun h0 hn ⟨z₁, hz₁, h⟩ => ?_⟩
      cases Option.some.inj (hz.symm.trans hz₁)
      refine m2 (Nat.zero_le _) ?_ h
      rw [← Nat.cast_sub le1, Nat.cast_lt] at hn
      omega
  · refine shown_of (N := fun j => (sd (fs (y.primary.finite j b.ω) a (h j)) k : ℝ) - least (y.primary.finite j b.ω) a (f j) (h j) k) hP ((side2.sub lim).congr fun j => (sub_div _ _ _).symm) ?_ ?_ <;>
      filter_upwards [fin, hf] with j ⟨z, z', hz, hz', _, ⟨T, T1, le1, R⟩, _, e1⟩ h3
    · have := (part_mem (state_same h3 _ ▸ hz') R).1
      rw [e1, this, ← Nat.cast_sub le1]
      exact near_two (by omega) (by omega)
    · intro n ℓ
      obtain ⟨m1, m2⟩ := (part_mem (state_same h3 _ ▸ hz') R).2 n ℓ
      rw [e1]
      refine ⟨fun h => ⟨z', hz', m1 h⟩, fun h0 hn ⟨z₁, hz₁, h⟩ => ?_⟩
      cases Option.some.inj (hz'.symm.trans hz₁)
      refine m2 (by omega) ?_ h
      rw [← Nat.cast_sub le1, Nat.cast_lt] at hn
      omega

end limit

/-- **The task.** Both hypotheses are named statements. -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2178.Gap5 := by
  intro Ω _ _ y hy q _ K W _ _
  refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, Site y ω u}, univ, site_ae h1 h3 hy, .of_forall fun _ => trivial, fun ω hω r _ e => ?_⟩
  filter_upwards [hω] with u S c J π H
  obtain ⟨bound, hb⟩ := H.1.1.2.1
  exact sweeps_of (b := ⟨ω,r,u,c,J,π⟩) S (hb.mono fun j hj => hj.2) e H.2.2.1

end CriticalFK.P2221
#print axioms CriticalFK.P2221.Gap5_of
#check (CriticalFK.P2221.Gap5_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2178.Gap5)
