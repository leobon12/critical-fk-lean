import CriticalFK.P1345All
import CriticalFK.P1648Main

/-! P1345: **the values of every transport are readings** of the caller of the consumer (`port_vals`). Proofs of `P1648Main` and `P1647`, with `ValsIn`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1345
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral)
open P1648 (Eater SeenBy port_read jump_vl jump_named zip_sorted central_ev central_read face_read blue_rim red_rim outer_mem outer_anch inner_rim inner_mem root_seen outer_seen inner_seen)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)}

theorem no_source {K : (ℕ → ℤ) → Prop} (hS : ∀ᶠ j in atTop, S j = []) : ValsIn K S T :=
  ⟨false, [], fun _ h => (List.not_mem_nil h).elim, hS.mono fun j hj => by simp [hj, transportReversed, transportValues]⟩

theorem consumer_vals (E : Env p ω h m) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (H : ∀ i' r' t', Eater p ω h m i' r' t' → SeenBy p ω h m S r'.address t') {i' : ℕ} {r' : MosaicRequest} (hi : (mosaicRequests h)[i']? = some r') (k' : ℕ) :
    ValsIn (KK p ω h m r'.address) S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  have hv := E.set.legal.at hi
  have jump : ∀ (hj : r'.isJump = true), ValsIn (KK p ω h m r'.address) S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := fun hj => by
    have hc : ¬ IsCentral r' := by rintro ⟨_, _, rfl⟩; cases hj
    have W : Eater p ω h m i' r' (.beforeJump i') :=
      { get := hi, cen := hc, fre := (by rintro a rfl; cases hj), work := ⟨hi, rfl, .inr (.inl hj)⟩, cut := .before hi rfl hj
        first := by
          filter_upwards [hv] with j hv
          simp [stp, requestStep, (jump_first hj hi hv).1]
        live := jump_live E hi rfl hj }
    have := all_jump_vals E hi rfl hj k' ((H _ _ _ W).imp id And.left) hS
    simpa only [port_read hi, Bool.false_eq_true, if_false] using this
  cases r' with
  | central a b => exact empty_vals (.of_forall fun j => by rw [port_read hi]; rfl)
  | fresh a => exact empty_vals (.of_forall fun j => by rw [port_read hi]; rfl)
  | sweep a t u =>
    have W : Eater p ω h m i' (.sweep a t u) t :=
      { get := hi, cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hi, rfl, .inl rfl⟩
        cut := .sweep_first (List.mem_of_getElem? hi), first := .of_forall fun j => rfl
        live := (sweep_states E hi).mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
    exact all_sweep_vals E hi k' ((H _ _ _ W).imp id And.left) hS
  | terminal a t =>
    have hc : ¬ IsCentral (.terminal a t) := by rintro ⟨_, _, h⟩; cases h
    have hl : Live p ω h m a t := live_of E hi hc (hv.mono fun j hj => hj.2.2.1)
    have W : Eater p ω h m i' (.terminal a t) t :=
      { get := hi, cen := hc, fre := (by rintro a h; cases h), work := ⟨hi, rfl, .inr (.inr ⟨t, rfl⟩)⟩
        cut := .stop (List.mem_of_getElem? hi), first := .of_forall fun j => rfl, live := hl }
    exact all_terminal_vals E hi k' hl (H _ _ _ W) hS
  | bridge a ε => exact jump rfl
  | face a ε => exact jump rfl
  | chunk a ε t u => exact jump rfl

/-- Transports out of ring slices. -/
theorem slice_vals (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) (k : ℕ)
    {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (k' : ℕ) :
    ValsIn (KK p ω h m r'.address) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  have none : (∀ᶠ j in atTop, chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) = []) →
      ValsIn (KK p ω h m r'.address) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') :=
    fun h0 => no_source h0
  have hv := E.set.legal.at hi
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    have G := central_ev E hi
    rcases k with - | - | k
    · refine consumer_vals E ?_ (fun _ _ _ W => root_seen E W (.inl rfl) (blue_rim E hi).1 (blue_rim E hi).2) hi' k'
      filter_upwards [G, hv] with j ⟨pair, _, _, hp, _⟩ hv
      rw [(central_read hi hv hp).2.2.1]; simpa using zip_sorted _ fun _ => true
    · refine consumer_vals E ?_ (fun _ _ _ W => root_seen E W (.inr rfl) (red_rim E hi).1 (red_rim E hi).2) hi' k'
      filter_upwards [G, hv] with j ⟨pair, _, _, hp, _⟩ hv
      rw [(central_read hi hv hp).2.2.2.1]; simpa using zip_sorted _ fun _ => true
    · refine none ?_
      filter_upwards [G, hv] with j ⟨pair, _, _, hp, _⟩ hv
      exact (central_read hi hv hp).2.2.2.2 k
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  have hj := (ring_jump hring).1
  rcases k with - | - | k
  · refine consumer_vals E ?_ (fun _ _ _ W => outer_seen E hi hj W (outer_anch E hi hring) (outer_mem E hi hring)) hi' k'
    filter_upwards [hv] with j hv
    obtain ⟨z, e, s, runs, -, -, -, -, -, ⟨ρ, -, h1⟩, -⟩ := face_read hi hring hv
    rw [h1]; exact zip_sorted _ _
  · refine consumer_vals E ?_ (fun _ _ _ W => inner_seen E hi hj W (fun n' hn' hb => inner_rim E hi hring hn' hb) (inner_mem E hi hring)) hi' k'
    filter_upwards [hv] with j hv
    obtain ⟨z, e, s, runs, -, -, -, -, -, -, h1, -⟩ := face_read hi hring hv
    rw [h1]; simpa using zip_sorted _ fun _ => true
  · refine none ?_
    filter_upwards [hv] with j hv
    obtain ⟨z, e, s, runs, -, -, -, -, -, -, -, h1⟩ := face_read hi hring hv
    exact h1 k

/-- **All ports.** -/
theorem port_vals (E : Env p ω h m) {i i' : ℕ} {r r' : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hi' : (mosaicRequests h)[i']? = some r') (k k' : ℕ) :
    ValsIn (KK p ω h m r'.address) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  cases r with
  | central a b => exact slice_vals E hi rfl k hi' k'
  | face a ε => exact slice_vals E hi rfl k hi' k'
  | chunk a ε t u => exact slice_vals E hi rfl k hi' k'
  | sweep a t u =>
    rcases source_eq hi k with ⟨s0, hs⟩ | hs
    · have e : (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) = fun j => newLabels (p.finite j ω) (p.scale j) h m a t u s0 := funext fun j => hs _ _
      rw [e]
      exact consumer_vals E (.of_forall fun j => source_sorted _ _ _ _ _) (fun _ _ _ W => seen_by E hi s0 W.get W.cen W.fre W.work W.first W.cut W.live) hi' k'
    · exact no_source (.of_forall fun j => hs _ _)
  | bridge a ε => exact no_source (.of_forall fun j => by rw [port_read hi]; simp only [ite_true, MosaicPiece.outputs, request_eq]; rfl)
  | fresh a => exact no_source (.of_forall fun j => by rw [port_read hi]; rfl)
  | terminal a t => exact no_source (.of_forall fun j => by rw [port_read hi]; rfl)

end CriticalFK.P1345
