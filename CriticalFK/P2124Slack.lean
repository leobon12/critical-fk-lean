import CriticalFK.P2124Edge
import CriticalFK.P2124Shape
import CriticalFK.P2124Steps

/-! P2124: slots which stay on a side up to a bridge, and the gap `Slack` behind a bridge: the side after it is long, and its old slots end
well before its end. No limit. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2124
open S03 S08 S48 I01 P656 P799 P1230 P1879

/-- The side s after the event e has at least δ slots, and no slot of E among the last δ. -/
def Slack {k : ℕ+} {M : ST1.Decorated k} (δ : ℝ) (E : List ℕ) (e : PeelEvent M) (s : F14.Side) : Prop :=
  δ ≤ (e.after.frame.sideList s).length ∧
    ∀ (m u : ℕ), (e.after.frame.sideList s)[m]? = some u → u ∈ E → (m : ℝ) + δ ≤ (e.after.frame.sideList s).length

theorem Slack.mono {k : ℕ+} {M : ST1.Decorated k} {δ δ' : ℝ} {E : List ℕ} {e : PeelEvent M} {s : F14.Side} (h : Slack δ E e s) (hd : δ' ≤ δ) :
    Slack δ' E e s := ⟨hd.trans h.1, fun m u h1 h2 => by linarith [h.2 m u h1 h2]⟩

variable {k : ℕ} {x : FiniteSample k} {d : FanCaller (ST1.representative x.1.1)}

theorem sides_state {t : ℕ} (ht : d.target x = some t) (i : ℕ) :
    runLengths (P872.start x d).frame.lengths (((callerTrace x d).map (·.step)).take i) = some (P661.callerSides x d i) := by
  have h := P661.callerSides_run x d i
  have h1 : callerSplit x d = (P872.start x d).frame.lengths := by simp [callerSplit, ht, P872.start]
  rwa [h1] at h

/-- **Slots which stay.** K slots of the side s at the start are on the side up to the bridge. -/
theorem stay {t : ℕ} (hc : CallerValid d) (ht : d.target x = some t) (hC : P964.Clear x d) {n : ℕ} {e} (he : (callerTrace x d)[n]? = some e)
    {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j) :
    ∃ K : ℕ, (∀ m ≤ n, K ≤ (P661.callerSides x d m).get s) ∧ (∃ m ≤ n, K = (P661.callerSides x d m).get s) ∧
      (∀ m u, (e.after.frame.sideList s)[m]? = some u → u ∈ d.eligible → m < K ∧ ((P872.start x d).frame.sideList s)[m]? = some u) ∧
      ((detachedCaller x d e).fresh = true → ∀ m u, ((P872.start x d).frame.sideList s)[m]? = some u → u ∈ d.eligible →
        (e.after.frame.sideList s).length + 2 ≤ m → K ≤ m) := by
  set z := P872.start x d with hz
  have hzv : z.Valid := start_valid hc ht
  have htr : callerTrace x d = peelTrace x (6 * (k + 1) + 1) z := trace_eq hc ht
  have hO : OldBoundary z.disk.boundary z.disk := fun a ha => by
    obtain ⟨a', h1, h2⟩ := P964.boundary_slot ha
    rwa [← hzv.1 (sideNumber_injective h2)]
  have hrim : ∀ u, u ∈ frameRim z.frame ↔ u ∈ z.disk.boundary := fun u => by
    obtain ⟨i, hi⟩ := valid_frameRim hzv
    rw [← hi, List.mem_rotate]
  have hmem : ∀ s m u, (z.frame.sideList s)[m]? = some u → u ∈ z.disk.boundary := fun s m u h => by
    rw [← hrim]
    cases s with
    | left => exact List.mem_of_getElem? (P1232.rim_left _ h)
    | right => exact List.mem_of_getElem? (P1232.rim_right _ h)
  have hP : SidePrefix z.disk.boundary z.frame z.frame.lengths := fun s => ⟨by rw [lengths_get], fun i hi => by
    rw [lengths_get]; exact iff_of_true (hmem s i _ (List.getElem?_eq_getElem hi)) hi⟩
  have he' := he
  rw [htr] at he'
  obtain ⟨b, b1, b2, b3, b4, b5, -⟩ := child_window hO hP he' hs
  obtain ⟨y, y1, y2, y3, y4⟩ := trace_state z.disk.boundary z.frame.sideList _ z _ hO hP (fun _ _ _ => rfl) n e he'
  have hsp := kept_spec ((peelTrace x (6 * (k + 1) + 1) z).map (·.step)) z.frame.lengths z.frame.lengths n (fun _ => le_rfl) s
  have hy : y.frame.lengths = b := Option.some.inj (y2.symm.trans b1)
  set K := (kept z.frame.lengths z.frame.lengths ((peelTrace x (6 * (k + 1) + 1) z).map (·.step)) n).get s with hK
  have hrun : ∀ i, runLengths z.frame.lengths (((peelTrace x (6 * (k + 1) + 1) z).map (·.step)).take i) = some (P661.callerSides x d i) := fun i => by
    rw [← htr]; exact sides_state ht i
  have hEl : ∀ u ∈ d.eligible, u ∈ z.disk.boundary := fun u hu => ((hC.el u).1 hu).2
  have hlen : (e.after.frame.sideList s).length + j + 2 = (b.get s) := by
    have h1 := y1.2.2.2.1
    rw [hs] at h1
    simp only [lengthStep] at h1
    split_ifs at h1 with h2
    have h1 := Option.some.inj h1
    rw [← lengths_get, ← h1, ← hy]
    cases s <;> simp only [SideLengths.set, SideLengths.get] at h2 ⊢ <;> omega
  refine ⟨K, fun m hm => hsp.2.1 m hm _ (hrun m), ?_, fun m u h1 h2 => ?_, fun hf m u h1 h2 h3 => ?_⟩
  · rcases hsp.2.2 with h | ⟨m, m1, c, m2, m3⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have : P661.callerSides x d 0 = z.frame.lengths := Option.some.inj ((hrun 0).symm.trans (by rw [List.take_zero]; rfl))
      rw [this]; exact h
    · exact ⟨m, m1, by rw [m3, Option.some.inj ((hrun m).symm.trans m2)]⟩
  · have hl := (List.getElem?_eq_some_iff.1 h1).1
    have hly : m < (y.frame.sideList s).length := by rw [← lengths_get, hy]; omega
    have h3 : (y.frame.sideList s)[m]? = some u := by rw [← apply_get y1.2.2.1 s hly hl]; exact h1
    obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 h3
    have h4 : m < K := ((y3 s).2 m q1).1 (by rw [q2]; exact hEl u h2)
    exact ⟨h4, (y4 s m h4).symm.trans h3⟩
  · by_contra h4
    have h5 := (b5 u).2 ⟨m, by omega, not_le.1 h4, h1⟩
    have h6 : u ∈ d.eligible.filter (· ∈ e.child.boundary) := List.mem_filter.2 ⟨h2, by simpa using h5.2⟩
    unfold detachedCaller at hf
    rw [hs] at hf
    simp only at hf
    rw [ite_eq_right (fun h => by rw [h] at h6; exact List.not_mem_nil h6)] at hf
    cases hf

end CriticalFK.P2124
