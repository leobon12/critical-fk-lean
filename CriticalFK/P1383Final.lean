import CriticalFK.P1383Main
import CriticalFK.P556Quarter

/-! The two pieces of P703 for maps of random size. L8.2 has the hypotheses of K37 now, so the quarter turn is proved for the
shared input (`P703.Gap4Shared`), and the readings which L8.2 needs come from a recoupling (`P556.free_readers`). -/

theorem CriticalFK.P1383.Gap4Shared_final (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem)
    (h : CriticalFK.I01.C8_4b) (hg : CriticalFK.I01.L8_2_similarity_actual)
    (hc : CriticalFK.I01.FieldCompanionExtension) : CriticalFK.P703.Gap4Shared := fun _ _ _ hx hs hl =>
  (CriticalFK.P556.free_readers t f h hg hc hx hs hl).mono fun _ hω =>
    Filter.Eventually.of_forall fun z i => by rw [hω, hω]

theorem CriticalFK.P1383.Gap2_final (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem)
    (h : CriticalFK.I01.C8_4b) (hg : CriticalFK.I01.L8_2_similarity_actual)
    (hc : CriticalFK.I01.FieldCompanionExtension) : CriticalFK.P703.Gap2 := fun Ω _ x hx hs hl =>
  CriticalFK.P1383.surface_budgets (κ := .free) hx hl (CriticalFK.P1383.plane_budgets h hx hs hl)
    (CriticalFK.P1383.Gap4Shared_final t f h hg hc Ω x hx hs hl)

#print axioms CriticalFK.P1383.Gap4Shared_final
#print axioms CriticalFK.P1383.Gap2_final
