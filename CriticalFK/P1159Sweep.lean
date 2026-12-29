import CriticalFK.P1159Under
import CriticalFK.P1374
import CriticalFK.P562Scales

/-! P1159: pieces of a realized chart along a sequence of samples: callers settle, cutoffs are positive, and the sweep number
i owns the disk at l exactly if one fixed jump step of its caller is in the window of the sweep. The marks may change. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153

/-- The piece of a request in the list of pieces. -/
theorem piece_at {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) :
    (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  simp [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hr]

theorem piece_request {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {q : MosaicPiece x}
    (hq : (finiteMosaicPieces x P h m)[i]? = some q) :
    ∃ r, (mosaicRequests h)[i]? = some r ∧ q = readMosaicPiece x P (mosaicRequests h) m i r := by
  simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at hq
  obtain ⟨r, hr, hq⟩ := hq
  exact ⟨r, hr, by simpa using hq.symm⟩

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}
  {m : ℕ → MosaicMarks}

theorem valid_at (hR : ∀ j, c.Realized (x j) (P j) (m j)) {i : ℕ} {r} (hr : (mosaicRequests c.key.requests)[i]? = some r) (j : ℕ) :
    (readMosaicPiece (x j) (P j) (mosaicRequests c.key.requests) (m j) i r).Valid (P j) (mosaicRequests c.key.requests) (m j) :=
  (hR j).1.2.1 _ (List.mem_of_getElem? (piece_at hr))

theorem positive_of (hR : ∀ j, c.Realized (x j) (P j) (m j)) : P1374.Positive (mosaicRequests c.key.requests) := by
  intro r hr b ε hk
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hr
  obtain ⟨-, -, -, hj⟩ := valid_at hR hn 0
  rw [P562.readMosaicPiece_request] at hj
  rcases hk with rfl | rfl | ⟨t, u, rfl⟩ <;> exact hj.1

theorem caller_at (hR : ∀ j, c.Realized (x j) (P j) (m j)) {i : ℕ} {r} (hr : (mosaicRequests c.key.requests)[i]? = some r) (j : ℕ) :
    ∃ d, mosaicCaller (x j) r.address = some d := by
  have hv := (valid_at hR hr j).2.1
  cases r with
  | bridge b ε | face b ε | chunk b ε t u =>
    simp only [readMosaicPiece, MosaicRequest.address] at hv ⊢
    split at hv
    · simp at hv
    · exact P1311.state_caller hv
  | _ => exact P1311.state_caller hv

/-- Every request has a fixed caller. -/
theorem follow_at (g : P1374.Base (seqData P x t H) ()) (hR : ∀ j, c.Realized (x j) (P j) (m j)) {i : ℕ} {r}
    (hr : (mosaicRequests c.key.requests)[i]? = some r) :
    ∃ a v, t a = .inr v ∧ ∀ᶠ j in atTop, mosaicCaller (x j) r.address = finiteCaller (x j) a :=
  P1374.follow g r.address (.of_forall fun j => caller_at hR hr j)

/-- **The sweep number i and the disk at l.** -/
theorem owned_window (g : P1374.Base (seqData P x t H) ()) (hF : P1483.Full (seqData P x t H) ())
    (hR : ∀ j, c.Realized (x j) (P j) (m j)) (l : S12.Address) (i : ℕ) :
    (∀ᶠ j in atTop, ¬ Owned c (P j) l i (x j, m j)) ∨
      ∃ n s u a v, ∃ (I : ℕ → ℕ) (τ : ℝ≥0) (k : ℕ), (mosaicRequests c.key.requests)[i]? = some (.sweep n s u) ∧ t a = .inr v ∧
        (∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a) ∧ Under (P873.child a k) l ∧
        G (path v) τ ≠ 0 ∧ P1374.At (seqData P x t H) () a v I τ ∧
        (∀ᶠ j in atTop, ∃ e c, (requestTrace (x j) a)[I j]? = some e ∧ finiteCaller (x j) a = some c ∧
          finiteCaller (x j) (P873.child a k) = some (detachedCaller (x j).2.1 c e)) ∧
        ∀ᶠ j in atTop, (Owned c (P j) l i (x j, m j) ↔
          requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n s ≤ I j ∧
            I j < requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n u) := by
  have none_of : (∀ n s u, (mosaicRequests c.key.requests)[i]? ≠ some (.sweep n s u)) → ∀ j, ¬ Owned c (P j) l i (x j, m j) := by
    rintro h j ⟨d, q, -, hq, hs, -⟩
    obtain ⟨r, hr, rfl⟩ := piece_request hq
    rw [P562.readMosaicPiece_request] at hs
    cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at hs
    exact h _ _ _ hr
  by_cases h : ∃ n s u, (mosaicRequests c.key.requests)[i]? = some (.sweep n s u)
  swap
  · push Not at h
    exact Or.inl (.of_forall (none_of h))
  obtain ⟨n, s, u, hr⟩ := h
  obtain ⟨a, v, ha, hf⟩ := follow_at g hR hr
  change ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a at hf
  have hown : ∀ᶠ j in atTop, (Owned c (P j) l i (x j, m j) ↔ ∃ (y : ℕ) (e : _) (d : _),
      requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n s ≤ y ∧
      y < requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n u ∧ (requestTrace (x j) a)[y]? = some e ∧
      finiteCaller (x j) l = some d ∧ range d.disk.dart ⊆ range e.child.dart) := by
    filter_upwards [hf] with j hj
    have hev : (readMosaicPiece (x j) (P j) (mosaicRequests c.key.requests) (m j) i (.sweep n s u)).events =
        ((requestTrace (x j) a).drop (requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n s)).take
          (requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n u -
            requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n s) := by
      rw [← P1374.trace_same hj]; rfl
    constructor
    · rintro ⟨d, q, hd, hq, -, e, he, hs⟩
      cases (piece_at hr).symm.trans hq
      rw [hev] at he
      obtain ⟨y, hy⟩ := List.getElem?_of_mem he
      rw [List.getElem?_take] at hy
      split_ifs at hy with h1
      rw [List.getElem?_drop] at hy
      exact ⟨_, e, d, Nat.le_add_right _ _, by omega, hy, hd, hs⟩
    · rintro ⟨y, e, d, h1, h2, h3, hd, hs⟩
      refine ⟨d, _, hd, piece_at hr, by rw [P562.readMosaicPiece_request]; rfl, e, ?_, hs⟩
      rw [hev]
      refine List.mem_of_getElem? (i := y - requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n s) ?_
      rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1]
      exact h3
  rcases cut_step g hF ha l with ⟨-, h⟩ | ⟨k, I, τ, h1, h2, h3, h4, h5⟩
  · left
    filter_upwards [hown, h] with j h6 h7 h8
    obtain ⟨y, e, d, -, -, q1, q2, q3⟩ := h6.1 h8
    exact h7 y e d q1 q2 q3
  · refine Or.inr ⟨n, s, u, a, v, I, τ, k, hr, ha, hf, h1, h2, h3, h4, ?_⟩
    filter_upwards [hown, h5, hF l] with j h6 ⟨h7, h8⟩ ⟨d, hd, _⟩
    rw [h6]
    constructor
    · rintro ⟨y, e, d, q1, q2, q3, q4, q5⟩
      cases (h8 y e d q3 q4).1 q5
      exact ⟨q1, q2⟩
    · rintro ⟨q1, q2⟩
      exact ⟨I j, _, d, q1, q2, List.getElem?_eq_getElem h7, hd, (h8 _ _ d (List.getElem?_eq_getElem h7) hd).2 rfl⟩

end
end CriticalFK.P1159
#print axioms CriticalFK.P1159.owned_window
