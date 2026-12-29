import CriticalFK.P1648Outer
import CriticalFK.P1648Reach
import CriticalFK.P1647Main
import CriticalFK.P1647Jump

/-! P1648: the transports out of ring slices settle (`P965.Gap7`, with the tame readings and the settled tops as hypotheses). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1648
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral)

theorem zip_sorted (l : List ℕ) (q : ℕ × ℕ → Bool) : (l.zipIdx.filter q).Pairwise fun a b => a.2 < b.2 := by
  refine List.Pairwise.sublist List.filter_sublist ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- **All consuming interfaces**, for labels which every working piece sees as arcs or not at all. -/
theorem consumers (E : Env p ω h m) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (H : ∀ i' r' t', Eater p ω h m i' r' t' → SeenBy p ω h m S r'.address t') (i' k' : ℕ) :
    Settled S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  cases hi : (mosaicRequests h)[i']? with
  | none => exact empty_fixed (.of_forall fun j => by simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_none])
  | some r' =>
    have hv := E.set.legal.at hi
    have jump : ∀ (hj : r'.isJump = true), Settled S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := fun hj => by
      have hc : ¬ IsCentral r' := by rintro ⟨_, _, rfl⟩; cases hj
      have W : Eater p ω h m i' r' (.beforeJump i') :=
        { get := hi, cen := hc, fre := (by rintro a rfl; cases hj), work := ⟨hi, rfl, .inr (.inl hj)⟩, cut := .before hi rfl hj
          first := by
            filter_upwards [hv] with j hv
            simp [stp, requestStep, (jump_first hj hi hv).1]
          live := jump_live E hi rfl hj }
      have := use_all_jump E hi rfl hj k' ((H _ _ _ W).imp id And.left) hS
      simpa only [port_read hi, Bool.false_eq_true, if_false] using this
    cases r' with
    | central a b => exact empty_fixed (.of_forall fun j => by rw [port_read hi]; rfl)
    | fresh a => exact empty_fixed (.of_forall fun j => by rw [port_read hi]; rfl)
    | sweep a t u =>
      have W : Eater p ω h m i' (.sweep a t u) t :=
        { get := hi, cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hi, rfl, .inl rfl⟩
          cut := .sweep_first (List.mem_of_getElem? hi), first := .of_forall fun j => rfl
          live := (sweep_states E hi).mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
      exact use_all_sweep E hi k' ((H _ _ _ W).imp id And.left) hS
    | terminal a t =>
      have hc : ¬ IsCentral (.terminal a t) := by rintro ⟨_, _, h⟩; cases h
      have hl : Live p ω h m a t := live_of E hi hc (hv.mono fun j hj => hj.2.2.1)
      have W : Eater p ω h m i' (.terminal a t) t :=
        { get := hi, cen := hc, fre := (by rintro a h; cases h), work := ⟨hi, rfl, .inr (.inr ⟨t, rfl⟩)⟩
          cut := .stop (List.mem_of_getElem? hi), first := .of_forall fun j => rfl, live := hl }
      exact use_all_terminal E hi k' hl (H _ _ _ W) hS
    | bridge a ε => exact jump rfl
    | face a ε => exact jump rfl
    | chunk a ε t u => exact jump rfl

/-- **Transports out of ring slices** at one good sample and choice of marks. -/
theorem slice_fixed (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) (k i' k' : ℕ) :
    Settled (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  have none : (∀ᶠ j in atTop, chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) = []) →
      Settled (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') :=
    fun h0 => ⟨(false, []), h0.mono fun j hj => quiet_read hj⟩
  have hv := E.set.legal.at hi
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    have G := central_ev E hi
    rcases k with - | - | k
    · refine consumers E ?_ (fun _ _ _ W => root_seen E W (.inl rfl) (blue_rim E hi).1 (blue_rim E hi).2) i' k'
      filter_upwards [G, hv] with j ⟨pair, _, _, hp, _⟩ hv
      rw [(central_read hi hv hp).2.2.1]; simpa using zip_sorted _ fun _ => true
    · refine consumers E ?_ (fun _ _ _ W => root_seen E W (.inr rfl) (red_rim E hi).1 (red_rim E hi).2) i' k'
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
  · refine consumers E ?_ (fun _ _ _ W => outer_seen E hi hj W (outer_anch E hi hring) (outer_mem E hi hring)) i' k'
    filter_upwards [hv] with j hv
    obtain ⟨z, e, s, runs, -, -, -, -, -, ⟨ρ, -, h1⟩, -⟩ := face_read hi hring hv
    rw [h1]; exact zip_sorted _ _
  · refine consumers E ?_ (fun _ _ _ W => inner_seen E hi hj W (fun n' hn' hb => inner_rim E hi hring hn' hb) (inner_mem E hi hring)) i' k'
    filter_upwards [hv] with j hv
    obtain ⟨z, e, s, runs, -, -, -, -, -, -, h1, -⟩ := face_read hi hring hv
    rw [h1]; simpa using zip_sorted _ fun _ => true
  · refine none ?_
    filter_upwards [hv] with j hv
    obtain ⟨z, e, s, runs, -, -, -, -, -, -, -, h1⟩ := face_read hi hring hv
    exact h1 k

/-- **`P965.Gap7` with the hypotheses which it needs.** -/
theorem Gap7_repaired (hT : S48.TreeExists) (hF : S48.FanTheorem) (hS : SeenTame true) (hO : TopsFixed) : TransportsFixed MosaicRequest.isChunk := by
  intro Ω _ p hp hm h
  filter_upwards [setting_ae hT hF hS hp hm h, hO Ω p hp hm h] with z h1 h2 hA i r k i' k' hi hr
  exact slice_fixed ⟨h1 hA, hA, fun n t u s => h2 hA n t u s⟩ hi hr k i' k'

end CriticalFK.P1648
