import CriticalFK.P2154Codes
import CriticalFK.P2154Site
import CriticalFK.P2154Coin

/-! P2154. **Another filling in one nuisance entry gives a map** (`P2119.Gap1`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2154
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep last_le_stop address_caller jump_facts)
open P1598 (rq pc Item birth_data caller_unique pc_mem pc_get pc_request mem_pc restOf termDisk code_rest state_exists start_pointed)
open P1980 (mapF lab)
open P1921 (ent Kin trace_eq kin_fresh kin_detached disk_inj)
open P2119 (Good seen Site)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

variable {s : Site} {F : Filling}

/-- The slice of a bridge or face request. -/
theorem outer_jump {z : PalmSample} {i : ℕ} {r : MosaicRequest} (hj : r.isJump = true) (hc : P1752.isCut r ≠ true) {e}
    (he : (pc c z P m i r).events = [e]) : (pc c z P m i r).outerStart = 0 ∧
      (pc c z P m i r).outerStop = (match e.step with | .face _ v => v | _ => []).length := by
  cases r with
  | bridge a ε | face a ε =>
    simp only [pc, readMosaicPiece] at he ⊢
    split at he
    · cases he
    · rename_i j e₁ _
      obtain rfl : e₁ = e := by simpa using he
      exact ⟨rfl, rfl⟩
  | chunk => exact absurd rfl hc
  | _ => cases hj

theorem outer_same (G : Play c N P m x y s F) {i r} (hi : (rq c)[i]? = some r) : (pc c y P m i r).outerStart = (pc c x P m i r).outerStart ∧
    (pc c y P m i r).outerStop = (pc c x P m i r).outerStop := by
  by_cases hc : P1752.isCut r = true
  · obtain ⟨h1, h2, -⟩ := Game.outer G (Play.keep G) hi hc
    exact ⟨h1, h2⟩
  by_cases hj : r.isJump = true
  · obtain ⟨e, h1, h2, h3, h4, ha⟩ := jump_data G.whole hi hj
    obtain ⟨e', g1, -, -, g2, -⟩ := P1983.jump_of hi hj ((Game.desig G (Play.keep G) _ i).trans (Game.jump_desig G hi hj))
    have g2 : (pc c y P m i r).events = [e'] := g2
    have hs := Play.step_same G ha (by omega) h2 g1
    obtain ⟨p1, p2⟩ := outer_jump hj hc h1
    obtain ⟨q1, q2⟩ := outer_jump hj hc g2
    rw [p1, p2, q1, q2, hs]
    exact ⟨rfl, rfl⟩
  · cases r with
    | bridge | face | chunk => exact absurd rfl hj
    | central => exact absurd rfl hc
    | _ => exact ⟨rfl, rfl⟩

theorem pair_of (G : Play c N P m x y s F) (hcoin : physicalDirection y.2.1 y.2.2 = physicalDirection x.2.1 x.2.2) : P2119.Pair c P m N x y where
  kin := Game.kin G
  runs := Game.runs G
  coin := hcoin
  same := fun _ ha _ ht _ _ he he' => Play.step_same G ha ht he he'
  stop := fun a _ => Play.stop_eq G a
  place := fun i r hi => by
    obtain ⟨h1, h2⟩ := Game.ends G (Play.keep G) hi
    obtain ⟨h3, h4⟩ := outer_same G hi
    exact ⟨h1, h2, h3, h4⟩

theorem full_of (G : Play c N P m x y s F) (H : Fit c P m x s F) (hcoin : physicalDirection y.2.1 y.2.2 = physicalDirection x.2.1 x.2.2) :
    P2119.full c P m N y = P2119.put c s F (P2119.full c P m N x) := by
  refine Prod.ext (Prod.ext (Prod.ext (Game.runs G) ?_) (List.map_congr_left fun a ha => Game.pool_y G ha)) hcoin
  change (callers c).map (P1596.codeAt c y P m) = ((callers c).map (P1596.codeAt c x P m)).modify ((callers c).idxOf s.1) (Option.map (P2119.setDisk F s.2))
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_modify, List.getElem?_map, List.getElem?_map]
  cases hi : (callers c)[i]? with
  | none => rfl
  | some a =>
    have ha := List.mem_of_getElem? hi
    simp only [Option.map_some, Option.map_eq_map]
    rw [Play.code G H ha]
    have hnd : (callers c).Nodup := List.nodup_dedup _
    obtain ⟨hl, hia⟩ := List.getElem?_eq_some_iff.1 hi
    have h1 : (callers c).idxOf s.1 = i ↔ s.1 = a := by
      constructor
      · intro h
        have h2 : (callers c).idxOf s.1 < (callers c).length := h ▸ hl
        rw [← hia]; subst h; exact (List.getElem_idxOf h2).symm
      · rintro h
        rw [h, ← hia]; exact hnd.idxOf_getElem i hl
    by_cases h : s.1 = a
    · rw [ite_eq_left (h1.2 h)]; simp only [h, ite_true]
    · rw [ite_eq_right fun h' => h (h1.1 h')]; simp only [h, ite_false]; exact congrArg some Option.map_id'

/-- **Another filling in one entry gives a map.** -/
theorem Gap1_of : CriticalFK.P2119.Gap1 := by
  intro c _ hs P _ m N x hx i s F h1 h2
  obtain ⟨hr, _, hA, _, hb, hw⟩ := hx
  have W : Good c P m x := P2119.good_iff.2 ⟨hr, hs⟩
  have H := fit_of W h1 h2
  have S := swap_at W H
  obtain ⟨y, k1, k2, k3, k4, k5⟩ := build_coin (print_legal (N := N) W hb S) (print_selects W S) (by
    change centralWindow (P1302.centralRuns x).length (P1302.centralRuns x).sum
    rw [S.len, S.sum]; exact hw) (physicalDirection x.2.1 x.2.2)
  have G : Play c N P m x y s F := ⟨W, hb, hA, S, k4⟩
  refine ⟨y, ⟨k1, Game.aimed G k2, k3, by rw [Game.blue G]; exact hb, by rw [Game.blue G, Game.red G]; exact hw⟩, pair_of G k5, h1, h2, full_of G H k5⟩

end CriticalFK.P2154
#print axioms CriticalFK.P2154.Gap1_of
