import CriticalFK.P2178Ports
import CriticalFK.P1345Consume

/-! P2222, part 1: a jump reads at most two slots of one side: the active one and, for a bridge, its partner. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2222
open I01 S08 P1548 P2153 P2178

/-- If all slots of a side but one are in L, at most two labels are not in L. -/
theorem filter_short {b : SlotFrame} {s : F14.Side} {L : List ℕ} (m : ℕ) (hL : ∀ h v, (b.sideList s)[h]? = some v → h ≠ m → v ∈ L) :
    ((sideLabels b s).filter fun a => a.1 ∉ L).length ≤ 2 := by
  have h1 := P1647.labels_sorted b s fun a => a.1 ∉ L
  have h2 : (((sideLabels b s).filter fun a => a.1 ∉ L).map Prod.snd).Nodup :=
    List.Pairwise.map _ (fun a b h => (show a.2 < b.2 from h).ne) h1
  have h3 : ((sideLabels b s).filter fun a => a.1 ∉ L).map Prod.snd ⊆ [0, (b.sideList s).length - m] := by
    intro d hd
    obtain ⟨⟨v, d'⟩, h4, rfl⟩ := List.mem_map.1 hd
    obtain ⟨h5, h6⟩ := List.mem_filter.1 h4
    have h6 : v ∉ L := by simpa using h6
    rcases P1647.mem_sideLabels.1 h5 with ⟨h7, -⟩ | ⟨h, h7, h8⟩
    · simp [h7]
    · by_cases h9 : h = m
      · subst h9
        have : d' = (b.sideList s).length - h := by omega
        simp [this]
      · exact absurd (hL h v h8 h9) h6
  simpa using (List.subperm_of_subset h2 h3).length_le

section step
variable {x : PalmSample} {A : S12.Address} {l : ℕ} {z : PeelState (ST1.representative x.2.1.1.1)} {e : PeelEvent (ST1.representative x.2.1.1.1)}

theorem caller_of (he : (mosaicTrace x A)[l]? = some e) : ∃ c, mosaicCaller x A = some c := by
  cases h : mosaicCaller x A with
  | some c => exact ⟨c, rfl⟩
  | none => simp [mosaicTrace, h] at he

/-- **A jump reads at most two slots.** -/
theorem step_short (hz : mosaicState x A l = some z) (he : (mosaicTrace x A)[l]? = some e) (hr : ∀ s runs, e.step = .face s runs → 2 ≤ runs.length) (k : ℕ) :
    (((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD []).length ≤ 2 := by
  obtain ⟨c, hc⟩ := caller_of he
  have h0 : 0 < (mosaicTrace x A).length := (Nat.zero_le l).trans_lt (List.getElem?_eq_some_iff.1 he).1
  rcases P1647.fresh_get x k with ⟨s, h⟩ | h
  · rw [h]
    cases hs : e.step with
    | bridge s' q =>
      obtain ⟨-, -, -, h4⟩ := P1647.bridge_eats hc h0 hz he hs
      refine filter_short ((e.after.frame.sideList s').length + 1) fun i v h5 h6 => ?_
      by_contra h7
      exact h6 ((h4 s i v h5).1 h7).2
    | face s' runs =>
      obtain ⟨-, -, -, h4⟩ := P1647.face_eats hc h0 hz he hs (hr s' runs hs)
      exact filter_short 0 fun i v h5 _ => List.mem_append_left _ (h4 s i v h5)
  · rw [h]; simp

/-- The interfaces which a legal jump piece consumes have at most two slots. -/
theorem jump_short {P : ℝ} {h i : ℕ} {u : MosaicMarks} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true)
    (hv : (readMosaicPiece x P (mosaicRequests h) u i r).Valid P (mosaicRequests h) u)
    (hr : ∀ e s runs, (mosaicTrace x r.address)[(readMosaicPiece x P (mosaicRequests h) u i r).first]? = some e → e.step = .face s runs → 2 ≤ runs.length) (k : ℕ) :
    (chartInterface x P h u (i, false, k)).length ≤ 2 := by
  obtain ⟨z, e, -, h2, h3, h4, h5⟩ := P1647.jump_read hi hj hv
  have key := step_short h2 h3 (fun s runs => hr e s runs h3) k
  rw [P1648.port_read hi]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hq : P865.isRing r = true
  · have e1 : (readMosaicPiece x P (mosaicRequests h) u i r).inputs = if (readMosaicPiece x P (mosaicRequests h) u i r).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      cases r <;> simp only [P865.isRing, Bool.false_eq_true] at hq <;> (unfold MosaicPiece.inputs; rw [P865.request_eq, h4, h5]; rfl)
    rw [e1]
    split_ifs
    · exact key
    · simp
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hq rfl).elim
      | chunk => exact (hq rfl).elim
      | _ => cases hj
    have e1 : (readMosaicPiece x P (mosaicRequests h) u i (.bridge a ε)).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [P865.request_eq, h4, h5]; rfl
    rw [e1, List.getElem?_map]
    cases h6 : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
    | none => simp
    | some l => rw [h6] at key; simpa using key

end step

/-! ### Lengths over the scale -/
section
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω}

/-- An interface with a bounded number of slots has no length. -/
theorem reach_zero (hP : Tendsto y.primary.scale atTop atTop) {q : BoundaryPort} (N : ℕ) (h : ∀ᶠ j in atTop, (b.face y q j).length ≤ N) : b.Reach y q 0 := by
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (N : ℝ))).div_atTop hP)
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj using by positivity
  · filter_upwards [hP.eventually_gt_atTop 0, h] with j hj h1
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hj.le

theorem quiet_nil (hP : Tendsto y.primary.scale atTop atTop) {i : ℕ} {o : Bool} (h : ∀ k j, b.face y (i,o,k) j = []) : Quiet y b i o :=
  fun k _ => reach_zero hP 0 (.of_forall fun j => by rw [h k j]; rfl)

/-- An interface with N slots, up to two, which are the slots S. -/
theorem shown_of (hP : Tendsto y.primary.scale atTop atTop) {F : ℕ → List (ℕ × ℕ)} {S : ℕ → ℕ → ℕ → Prop} {L : ℝ} {N : ℕ → ℕ} (hN : Tendsto (fun j => (N j : ℝ) / y.primary.scale j) atTop (𝓝 L))
    (h : ∀ᶠ j in atTop, N j ≤ (F j).length ∧ (F j).length ≤ N j + 2 ∧ ∀ n ℓ, n < N j → ((ℓ,n) ∈ F j ↔ S j n ℓ)) : Shown y F S L := by
  constructor
  · have up := hN.add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hP)
    rw [add_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hN up ?_ ?_
    · filter_upwards [h, hP.eventually_gt_atTop 0] with j h1 h2
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1.1) h2.le
    · filter_upwards [h, hP.eventually_gt_atTop 0] with j h1 h2
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1.2.1) h2.le
  · intro ψ hψ
    filter_upwards [h, hP.eventually_gt_atTop 0, hN.eventually_const_lt hψ] with j h1 h2 h3 n ℓ hn
    have h4 : n < N j := by exact_mod_cast hn.trans_lt ((lt_div_iff₀ h2).1 h3)
    exact ⟨(h1.2.2 n ℓ h4).1, fun _ => (h1.2.2 n ℓ h4).2⟩

end
end CriticalFK.P2222
