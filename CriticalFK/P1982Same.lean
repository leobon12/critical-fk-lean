import CriticalFK.P1982Pieces

/-! P1982: raw key, layout, nuisance data and places of the marks of the chart under the two tapes. Here c₀ is the prescribed code and c the code of the chart x: they have the same key. -/
noncomputable section
open Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1982
open I01 S03 S08 P656 P873 P865 P1920 P564 P1893
open P1404 (Soft isFresh diskOf rel_mem rel_mem')
open P1302 (callers entered readsTarget setTape childStep targetIndex)
open P1751 (requests npart npMass)
open P1752 (spots spotAt use_spec useI useA useB)
open P965 (IsCut)

section general
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {u : Seeds} (S : Retape c P m x u)

theorem at_congr {k : ℕ} (z : FiniteSample k) {d e : FanCaller (ST1.representative z.1.1)} (h1 : d.poolKey = e.poolKey)
    (h2 : d.originalRim = e.originalRim) (j : ℕ) : d.targetAt z j = e.targetAt z j := by
  unfold FanCaller.targetAt; rw [h1, h2]

include S

/-- Values of the recorded marks. -/
theorem mark_value {b : BirthMark} (hb : b ∈ c.key.marks) : birthMarkValue (setTape x u) b = birthMarkValue x b := by
  obtain ⟨a, ha, hr, h1, h2⟩ := P1598.mark_source S.whole.1 hb
  obtain ⟨d, hd⟩ := caller_some S.whole ha
  obtain ⟨h3, D, e, h4, h5, h6⟩ := P1598.birth_data S.whole.1 ha hd
  obtain ⟨b1, b2⟩ := b
  dsimp only at h1 h2
  subst h1
  have h7 : mosaicCaller (setTape x u) (poolBirth x a) = some (freshCaller x.2.1 D e) := (caller_eq S h3).trans h4
  unfold birthMarkValue
  rw [h4, h7]
  cases b2 with
  | zero => rfl
  | succ j =>
    obtain ⟨j', h8, h9⟩ := h2.resolve_left (by omega)
    obtain rfl : j = j' := by omega
    obtain ⟨a1, a2⟩ := S.aim a hr d hd
    rw [← P1598.index_eq hd] at h8
    obtain ⟨t, g1, g2⟩ := P1595.target_eq _ h8
    obtain ⟨t', g3, g4⟩ := P1595.target_eq (x := (setTape x u).2.1) d (a1.trans h8)
    have g5 : some t' = some t := g4.symm.trans (a2.trans g2)
    have k1 : (freshCaller x.2.1 D e).targetAt x.2.1 j = d.targetAt x.2.1 j := at_congr _ h5.symm h6.symm j
    have k2 : (freshCaller x.2.1 D e).targetAt (setTape x u).2.1 j = d.targetAt (setTape x u).2.1 j := at_congr (setTape x u).2.1 h5.symm h6.symm j
    have k3 : (freshCaller x.2.1 D e).targetAt (setTape x u).2.1 j = (freshCaller x.2.1 D e).targetAt x.2.1 j :=
      k2.trans (g3.trans (g5.trans (g1.symm.trans k1.symm)))
    exact congrArg (fun o : Option ℕ => ((o.map fun t => (freshCaller x.2.1 D e).originalRim.idxOf t : Option ℕ).getD 0 : ℕ)) k3 |> congrArg (Nat.cast (R := ℤ))

omit S in
theorem cut_ok {c : FiniteChartCode} {a : S12.Address} {t : MosaicTime} (h : IsCut c.key.requests a t) : t ≠ .stop ∨ readsTarget c a := by
  cases h with
  | start | before | after => exact .inl (by simp)
  | sweep_first h | sweep_last h => exact .inr ⟨_, h, rfl, by simp, by simp⟩
  | stop h =>
    by_cases ht : t = .stop
    · exact .inr ⟨_, h, rfl, by simp [ht], by simp⟩
    · exact .inl ht
end general

section tape
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)}

theorem place_rel {w v : Tape M} {p : MosaicPiece (tapeAt M t w)} {p' : MosaicPiece (tapeAt M t v)} (h : Rel p p') :
    P1302.place p' = P1302.place p := by
  unfold P1302.place
  rw [h.request]
  cases p.request <;> simp only [h.last, h.outerStop, h.events] <;> rfl

theorem spot_rel {w v : Tape M} {p : MosaicPiece (tapeAt M t w)} {p' : MosaicPiece (tapeAt M t v)} (h : Rel p p') (b : Bool) :
    spotAt p' b = spotAt p b := by
  unfold spotAt
  rw [h.request]
  cases p.request <;> simp only [h.last, h.first, h.outerStop, h.outerStart, place_rel h]

variable {w : Tape M} {u : Seeds} {c c₀ : FiniteChartCode} {P : ℝ} {m : MosaicMarks} (S : Retape c P m (tapeAt M t w) u) (hq : c₀.key = c.key)
include S hq

theorem all_rel' : List.Forall₂ (Rel (u := w) (v := (w.1, u))) (finiteMosaicPieces (tapeAt M t w) P c₀.key.requests m)
    (finiteMosaicPieces (tapeAt M t (w.1, u)) P c₀.key.requests m) := by rw [hq]; exact all_rel S

theorem same_new : Same c₀ P m w (w.1, u) t := by
  refine ⟨all_rel' S hq, fun i => ?_⟩
  unfold birthValue
  split
  · rename_i birth j hq'
    have hm : S12.CoordinateKey.freshMark birth j ∈ c₀.key.schema.first := hq' ▸ List.getElem_mem _
    rcases List.mem_append.1 hm with hm | hm
    · have := (List.mem_filter.1 hm).2
      cases this
    · obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
      cases he
      rw [Encodable.encodek, Option.getD_some]
      exact mark_value S (hq ▸ hb)
  · rfl

theorem layout_new : H22.layout c₀ P m (tapeAt M t (w.1, u)) = H22.layout c₀ P m (tapeAt M t w) :=
  Eq.symm <| P659.forall₂_map_eq (all_rel' S hq)
    (fun p : MosaicPiece (tapeAt M t w) => (if p.request.isJump then p.events.map fun e => (e : PeelEvent (ST1.representative M)).step.side else [], p.first))
    (fun p : MosaicPiece (tapeAt M t (w.1, u)) => (if p.request.isJump then p.events.map fun e => (e : PeelEvent (ST1.representative M)).step.side else [], p.first))
    fun p p' h => by rw [h.request, h.first, h.events]

theorem terminal_new (i : ℕ) : P1751.terminalAt c₀ P m (tapeAt M t (w.1, u)) i = P1751.terminalAt c₀ P m (tapeAt M t w) i := by
  unfold P1751.terminalAt
  rcases P1404.rel_get (all_rel' S hq) i with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
  · rw [show (P1751.piecesOf c₀ P m (tapeAt M t (w.1, u)))[i]? = none from h3, show (P1751.piecesOf c₀ P m (tapeAt M t w))[i]? = none from h2]; rfl
  · rw [show (P1751.piecesOf c₀ P m (tapeAt M t (w.1, u)))[i]? = some p' from h3, show (P1751.piecesOf c₀ P m (tapeAt M t w))[i]? = some p from h2]
    exact congrArg (fun o : Option (EmbeddedDisk (ST1.representative M)) => o.map (·.filling)) h4.terminalCell

theorem npart_new : npart c₀ P m (tapeAt M t (w.1, u)) = npart c₀ P m (tapeAt M t w) := by
  have R := same_new S hq
  unfold P1751.npart
  simp only [word_same R, runs_same R, terminal_new S hq]

theorem npMass_new (n : P1751.NPart c₀) : npMass c₀ P m (tapeAt M t (w.1, u)) n = npMass c₀ P m (tapeAt M t w) n := by
  have R := same_new S hq
  unfold P1751.npMass
  simp only [word_same R, runs_same R, terminal_new S hq]

theorem spots_new : spots c₀ (tapeAt M t (w.1, u)) P m = spots c₀ (tapeAt M t w) P m := by
  funext κ
  have h := (use_spec κ).1
  unfold P1752.spots
  have h1 := P1302.piece_at (x := tapeAt M t w) (P := P) (m := m) h
  have h2 := P1302.piece_at (x := tapeAt M t (w.1, u)) (P := P) (m := m) h
  rcases P1404.rel_get (all_rel' S hq) (useI κ) with ⟨h3, -⟩ | ⟨p, p', h3, h4, h5⟩
  · rw [h3] at h1; cases h1
  · obtain rfl := Option.some.inj (h3.symm.trans h1)
    obtain rfl := Option.some.inj (h4.symm.trans h2)
    exact spot_rel h5 _

end tape
end CriticalFK.P1982
