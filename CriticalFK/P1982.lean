import CriticalFK.P1893Plan
import CriticalFK.P1971Final
import CriticalFK.P1972
import CriticalFK.P1973
import CriticalFK.P1982Lists
import CriticalFK.P1982Same
import CriticalFK.P1982Iface

/-! P1982: `P1893.Relist` and `P1893.Gap2`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1982
open I01 P1893 P1920 P564
open P1302 (callers readsTarget setTape childStep)
open P965 (IsCut)

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w : Tape M} {u : Seeds} {c c' : FiniteChartCode} {P : ℝ} {m : MosaicMarks}

/-- What reads only the key of a code. -/
theorem same_key (hq : c.key = c'.key) (x : PalmSample) (G : S12.Address → Option (ℕ × List ℕ)) : callers c = callers c' ∧
    (∀ a, readsTarget c a ↔ readsTarget c' a) ∧ (H22.Balanced c P x m ↔ H22.Balanced c' P x m) ∧ (Aimed c x ↔ Aimed c' x) ∧
    (ListsOk c x G ↔ ListsOk c' x G) ∧ H22.pool c x = H22.pool c' x := by
  obtain ⟨K, g, p, tr, r⟩ := c
  obtain ⟨K', g', p', tr', r'⟩ := c'
  obtain rfl : K = K' := hq
  exact ⟨rfl, fun _ => .rfl, .rfl, .rfl, .rfl, rfl⟩

section
variable (S : Retape c' P m (tapeAt M t w) u) (hq : c.key = c'.key) (hx : Draft c P m (tapeAt M t w))
include S hq hx

theorem key_new : chartKey (tapeAt M t (w.1, u)) c.key.requests = c.key := by
  have h : c.key.marks = chartMarkKeys (tapeAt M t w) c.key.requests := hx.2.1
  have h2 : chartMarkKeys (tapeAt M t (w.1, u)) c.key.requests = chartMarkKeys (tapeAt M t w) c.key.requests := by rw [hq]; exact marks_eq S
  rw [chartKey, h2, ← h]

theorem draft_new (hA : Aimed c' (tapeAt M t (w.1, u))) (hI : ∀ q, 0 < u q ∧ u q < 1) : Draft c P m (tapeAt M t (w.1, u)) := by
  obtain ⟨-, -, h3, h4, -⟩ := same_key (P := P) (m := m) hq (tapeAt M t (w.1, u)) fun _ => none
  refine ⟨by rw [hq]; exact admissible_new S, ?_, h3.2 (balanced_new S), hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1, h4.2 hA, hI⟩
  exact (congrArg SlotChartKey.marks (key_new S hq hx)).symm

omit hx in
theorem kind_new : SameKind c P m (tapeAt M t w) P m (tapeAt M t (w.1, u)) := by
  obtain ⟨hc, hr, -⟩ := same_key (P := P) (m := m) hq (tapeAt M t w) fun _ => none
  have hstp : ∀ a t', IsCut c.key.requests a t' → stp c P m (tapeAt M t (w.1, u)) a t' = stp c P m (tapeAt M t w) a t' := by
    intro a t' h
    have := time_eq S ((cut_ok h).imp_right (hr a).1)
    rw [← hq] at this
    exact this
  refine ⟨rfl, congrArg _ (layout_new S hq), fun a ha => birth_eq S (hc ▸ ha), fun a ha t' u' ht hu => ?_, fun b hb g1 g2 i hi => ?_⟩
  · rw [hstp a t' ht, hstp a u' hu]
  · have e1 : childStep (tapeAt M t (w.1, u)) b = childStep (tapeAt M t w) b := child_eq S (hc ▸ hb) g1 g2
    have e2 := designated_eq S b.dropLast i
    rw [← hq] at e2
    have e2 : designatedStep (tapeAt M t (w.1, u)) P (P1751.requests c) m b.dropLast i =
      designatedStep (tapeAt M t w) P (P1751.requests c) m b.dropLast i := e2
    rw [e1, e2]

theorem retaped_of (hA : Aimed c' (tapeAt M t (w.1, u))) (hI : ∀ q, 0 < u q ∧ u q < 1) : Retaped c P m (tapeAt M t w) u := by
  obtain ⟨hc, hr, -⟩ := same_key (P := P) (m := m) hq (tapeAt M t w) fun _ => none
  have e : setTape (tapeAt M t w) u = tapeAt M t (w.1, u) := rfl
  constructor
  case draft => rw [e]; exact draft_new S hq hx hA hI
  case key => rw [e]; exact raw_same (same_new S hq)
  case layout => rw [e]; exact layout_new S hq
  case npart => rw [e]; exact npart_new S hq
  case npMass => intro n; rw [e]; exact npMass_new S hq n
  case spots => rw [e]; exact spots_new S hq
  case kind => rw [e]; exact kind_new S hq
  case caller => exact fun a ha => caller_eq S (hc ▸ ha)
  case reader => exact fun a h => ⟨trace_eq S ((hr a).1 h), state_eq S ((hr a).1 h)⟩

theorem code_new {T : S12.Address → ℕ} (hT : ∀ a, Loose c (tapeAt M t w) a → ∀ d, mosaicCaller (tapeAt M t w) a = some d →
      d.target (tapeAt M t (w.1, u)).2.1 = some (T a)) :
    codeAt c P m (tapeAt M t (w.1, u)) = codeFrom c.key c.groups (ifaceWith c P m (tapeAt M t w) T) := by
  unfold codeAt
  rw [codeFrom_chart, key_new S hq hx]
  exact congrArg (codeFrom c.key c.groups) (funext fun q => iface_new S hq hT q)
end

/-- The chart x is a whole chart for its own code. -/
theorem own_code {x : PalmSample} (hx : Draft c P m x) : ∃ c', c.key = c'.key ∧ H22.Whole c' P m x := by
  have h : c.key.marks = chartMarkKeys x c.key.requests := hx.2.1
  have hk : c.key = (codeAt c P m x).key := by
    change c.key = chartKey x c.key.requests
    rw [chartKey, ← h]
  exact ⟨codeAt c P m x, hk, ⟨hx.1, rfl⟩, (same_key hk x fun _ => none).2.2.1.1 hx.2.2.1⟩

theorem relist_at (hx : Draft c P m (tapeAt M t w)) {G : S12.Address → Option (ℕ × List ℕ)} (hG : ListsOk c (tapeAt M t w) G)
    {T : S12.Address → ℕ} (hT : ∀ a, Loose c (tapeAt M t w) a → ∀ q, G (poolBirth (tapeAt M t w) a) = some q →
      Finds (tapeAt M t w) (poolBirth (tapeAt M t w) a) a q.2 (T a)) :
    ∃ u, Retaped c P m (tapeAt M t w) u ∧ (callers c).map (H22.pool c (tapeAt M t (w.1, u))) = (callers c).map G ∧
      (∀ a, Loose c (tapeAt M t w) a → ∀ d, mosaicCaller (tapeAt M t w) a = some d →
        P965.targetAt (tapeAt M t (w.1, u)) a = d.disk.boundary.idxOf (T a)) ∧
      codeAt c P m (tapeAt M t (w.1, u)) = codeFrom c.key c.groups (ifaceWith c P m (tapeAt M t w) T) := by
  obtain ⟨c', hq, W⟩ := own_code hx
  obtain ⟨hc, -, -, hA, hL, -⟩ := same_key (P := P) (m := m) hq (tapeAt M t w) G
  have L := hL.1 hG
  have S := retape W L
  have hp := (same_key (P := P) (m := m) hq (setTape (tapeAt M t w) (newTape c' (tapeAt M t w) G)) G).2.2.2.2.2
  have htar : ∀ a, Loose c (tapeAt M t w) a → ∀ d, mosaicCaller (tapeAt M t w) a = some d →
      d.target (tapeAt M t (w.1, newTape c' (tapeAt M t w) G)).2.1 = some (T a) :=
    fun a ha d hd => loose_target W L (hc ▸ ha.1) hd (hT a ha)
  refine ⟨newTape c' (tapeAt M t w) G, retaped_of S hq hx (aimed_new W L (hA.1 hx.2.2.2.2.2.2.1)) (inside_new W L hx.2.2.2.2.2.2.2),
    List.map_congr_left fun b hb => ?_, fun a ha d hd => ?_, code_new S hq hx htar⟩
  · exact (congrFun hp b).trans (pool_new W L hx.2.2.2.1 (hc ▸ hb))
  · unfold P965.targetAt
    rw [show mosaicCaller (tapeAt M t (w.1, newTape c' (tapeAt M t w) G)) a = some d from (caller_eq S (hc ▸ ha.1)).trans hd]
    exact congrArg (fun o : Option ℕ => ((d.disk.boundary.idxOf (o.getD d.active) : ℕ) : ℤ)) (htar a ha d hd)

/-- **ANY LISTS WHICH ARE ADMISSIBLE CAN BE WRITTEN ON THE TAPE.** -/
theorem relist : Relist := by
  rintro c - P - m ⟨k, ⟨⟨M, a⟩, w⟩, t⟩ hx G hG T hT
  exact relist_at (M := M) (t := t) (w := (a, w)) hx hG hT

theorem Gap2_of : CriticalFK.P1893.Gap2 := gap2_of P1971.Gap1_of P1972.Gap2_of P1973.Gap3_of relist

end CriticalFK.P1982
#print axioms CriticalFK.P1982.Gap2_of
