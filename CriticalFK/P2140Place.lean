import CriticalFK.P2143

/-! P2140: the place of an entry in the primary tree, for the whole sequence of maps (this is a part of the proof of `P2143.table_at`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2140
open S08 I01 P1153 P1856 P2046
open P1822 (entryAt)

theorem placed_at (C : Case) (e : ℕ) (s : C.Ω × MosaicMarks)
    (g : P1469.Strong C.c C.x.primary.scale (fun j => C.x.primary.finite j s.1) (C.x.primary.limit s.1).tree s.2)
    (hR : P1471.Rope C.c C.x.primary.scale (fun j => C.x.primary.finite j s.1) (C.x.primary.limit s.1).tree s.2)
    (hcut : Tendsto (fun j => finiteChartCut C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2) atTop (𝓝 (C.L.cut C.c s)))
    (h0 : (C.L.cut C.c s).2.2 (some C.b) e [] ≠ .inl ()) :
    ∃ L q θ, P2143.Placed (C.x.primary.limit s.1).tree ((C.L.cut C.c s).2.2 (some C.b) e) L q θ ∧ ∀ a k, ∀ᶠ j in atTop,
      entryAt C.c C.b e (a ++ [k]) (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 = finiteCaller (C.x.primary.finite j s.1) (L (a ++ [k])) := by
  obtain ⟨N, -, r⟩ := P1772.late_run g hcut
  obtain ⟨M, hM⟩ := hR.line
  have K := hM fun j => (g.track.place _).some
  have key := P2143.placed_of (b := C.b) (i := e) r g.proper (fun hT k => by
      obtain ⟨l, v, f, θ, -, -, -, -, h5⟩ := P1471.term_stand K hT
      obtain ⟨m, hm⟩ := h5 k
      refine ⟨P873.child l m, ?_⟩
      let Q : ℕ → Prop := fun j => ∃ d e', cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e = some d ∧
        (callerChildren (C.x.primary.finite j s.1).2.1 d)[k]? = some e' ∧ finiteCaller (C.x.primary.finite j s.1) (P873.child l m) = some e'
      exact (P1471.shift_ev (Q := Q) N).2 ((P1471.shift_ev (Q := Q) M).1 hm))
    (fun hT => by
      rcases P1471.sweep_stand K hT with h | ⟨l, h⟩
      · let Q : ℕ → Prop := fun j => cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e = none
        exact .inl ((P1471.shift_ev (Q := Q) N).2 ((P1471.shift_ev (Q := Q) M).1 h))
      · let Q : ℕ → Prop := fun j => cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e =
          finiteCaller (C.x.primary.finite j s.1) l
        exact .inr ⟨l, (P1471.shift_ev (Q := Q) N).2 ((P1471.shift_ev (Q := Q) M).1 h)⟩)
  rcases key with h | ⟨L, q, θ, Q, hc⟩
  · refine absurd ?_ h0
    have h1 := P1696.entry_lim r (some C.b) e
    have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ((P1696.along h).mono fun j hj => by
      beta_reduce; rw [hj]; rfl))
    rw [h2]
  · refine ⟨L, q, θ, Q, fun a k => ?_⟩
    let Q' : ℕ → Prop := fun j => entryAt C.c C.b e (a ++ [k]) (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 =
      finiteCaller (C.x.primary.finite j s.1) (L (a ++ [k]))
    exact (P1471.shift_ev (Q := Q') N).1 (hc a k)

end CriticalFK.P2140
