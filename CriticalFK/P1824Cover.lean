import CriticalFK.P1824Central
import CriticalFK.P1824Exact
import CriticalFK.P865Full

/-! P1824: if no step of a caller with requests is left out (`NoHole`), every corner of its disk lies in a sweep or in a
terminal; hence every flag has such a corner (`covers_of`). Exact, for one realized chart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1824
open I01 S08 P872 P873 P1374
open P865 (Occurs Adm)
open ST1 (flagInclusion representative triangleCorner)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests}

def InSolid (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests)
    (y : ST1.FlagSphere (representative x.2.1.1.1).1.val) : Prop :=
  ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ Solid r ∧ y ∈ (readMosaicPiece x P q m i r).cell

/-- The disk at n lies in one disk of a sweep or of a terminal. -/
def Inside (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (n : S12.Address) : Prop :=
  ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ Solid r ∧ ∃ D : EmbeddedDisk (representative x.2.1.1.1),
    D.cell ⊆ (readMosaicPiece x P q m i r).cell ∧ nameDarts x n ⊆ range D.dart

/-- The step l of the caller n lies in a sweep, or after a stop, or cuts off a caller with requests. -/
def ServedAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (n : S12.Address) (l : ℕ) : Prop :=
  (∃ (i : ℕ) (u v : MosaicTime), q[i]? = some (.sweep n u v) ∧ requestStep x P q m n u ≤ l ∧ l < requestStep x P q m n v) ∨
  (∃ (i : ℕ) (u : MosaicTime), q[i]? = some (.terminal n u) ∧ requestStep x P q m n u ≤ l) ∨
  ∃ s d e, Occurs q (child n s) ∧ mosaicCaller x (child n s) = some d ∧ (mosaicTrace x n)[l]? = some e ∧ d.disk = e.child

/-- No step of a caller with requests is left out. -/
structure NoHole (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) : Prop where
  blue : Occurs q []
  red : Occurs q [0]
  node : ∀ n, Occurs q n → ∃ c a, mosaicCaller x n = some c ∧ 0 < c.disk.filling.1 ∧ mosaicCaller x n = finiteCaller x a ∧
    (Inside x P m q n ∨ ((∃ (i : ℕ) (u : MosaicTime), q[i]? = some (.terminal n u)) ∧ ∀ l < (mosaicTrace x n).length, ServedAt x P m q n l))

theorem occurs_length {n : S12.Address} (h : Occurs q n) : n.length ≤ q.toFinset.sup fun r => r.address.length := by
  obtain ⟨r, hr, -, hu⟩ := h
  exact hu.length.1.trans (Finset.le_sup (f := fun r : MosaicRequest => r.address.length) (List.mem_toFinset.2 hr))

/-- **Corners of a disk with requests lie in sweeps and terminals.** -/
theorem corner_solid (hV : ∀ i r, q[i]? = some r → (readMosaicPiece x P q m i r).Valid P q m) (H : NoHole x P m q) :
    ∀ (N : ℕ) (n : S12.Address), Occurs q n → (q.toFinset.sup fun r => r.address.length) - n.length ≤ N → ∀ c,
      mosaicCaller x n = some c → ∀ y, Corner _ y → y ∈ c.disk.cell → InSolid x P m q y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hn hN c hc y hyc hy
  obtain ⟨c', a, hc', hpos, ha, h⟩ := H.node n hn
  cases hc.symm.trans hc'
  rcases h with ⟨i, r, hr, hs, D, hD, hsub⟩ | ⟨hter, hserved⟩
  · obtain ⟨d, rfl⟩ := origin_of (exact_mosaic hc) hpos hy hyc
    obtain ⟨d', hd'⟩ := hsub (show c.disk.dart d ∈ nameDarts x n by rw [P865.nameDarts_eq hc]; exact mem_range_self d)
    exact ⟨i, r, hr, hs, hD (by rw [← hd']; exact P1284.origin_mem_cell D d')⟩
  have hex : ∃ T, ∃ (i : ℕ) (u : MosaicTime), q[i]? = some (.terminal n u) ∧ requestStep x P q m n u = T := by
    obtain ⟨i, u, h⟩ := hter; exact ⟨_, i, u, h, rfl⟩
  obtain ⟨i₀, u₀, hi₀, hT⟩ := Nat.find_spec hex
  set T := Nat.find hex with hTd
  have hvalid := hV _ _ hi₀
  have hstT : (mosaicState x n T).isSome := by
    have := hvalid.2.1
    change (mosaicState x n (requestStep x P q m n u₀)).isSome at this
    rwa [hT] at this
  have hlen : T ≤ (mosaicTrace x n).length := state_length hstT
  have key : ∀ d l, l + d = T → ∀ w, mosaicState x n l = some w → y ∈ w.disk.cell → InSolid x P m q y := by
    intro d
    induction d with
    | zero =>
      intro l hl w hw hyw
      obtain rfl : l = T := by omega
      refine ⟨i₀, _, hi₀, trivial, ?_⟩
      change y ∈ ((mosaicState x n (requestStep x P q m n u₀)).map
        (fun z : PeelState (representative x.2.1.1.1) => z.disk.cell)).getD ∅
      rw [hT, hw]; exact hyw
    | succ d ihd =>
      intro l hl w hw hyw
      have hll : l < (mosaicTrace x n).length := by omega
      have he : (mosaicTrace x n)[l]? = some (mosaicTrace x n)[l] := List.getElem?_eq_getElem hll
      set e := (mosaicTrace x n)[l]
      obtain ⟨z, hz, hv, hx, -, hs⟩ := step_data hc he
      cases hw.symm.trans hz
      have hz' : requestState x a l = some w := by rw [← state_same ha]; exact hz
      have he' : (requestTrace x a)[l]? = some e := by rw [← P1374.trace_same ha]; exact he
      rcases hserved l hll with ⟨i, u, v, hr, h1, h2⟩ | ⟨i, u, hr, h1⟩ | ⟨s, d', e', ho, hd', he1, hde⟩
      · rcases P1484.step_cover hx hv hyw with h3 | h3
        · refine ⟨i, _, hr, trivial, ?_⟩
          rw [sweep_eq ha]
          exact ⟨l, e, h1, h2, he', h3.imp id fun h3 => ⟨w, hz', h3⟩⟩
        · exact ihd (l + 1) (by omega) _ hs h3
      · exact absurd (Nat.find_min' hex ⟨i, u, hr, rfl⟩) (by omega)
      · cases he.symm.trans he1
        obtain ⟨d'', a', h3, h4, -⟩ := H.node _ ho
        cases hd'.symm.trans h3
        rw [hde] at h4
        rcases corner_split hx (request_fair hz' he').2.2 hv h4 hyw hyc with h5 | h5
        · have h6 := occurs_length ho
          have h7 : (child n s).length = n.length + 1 := child_length n s
          exact ih _ (by omega) (child n s) ho le_rfl d' hd' y hyc (by rw [hde]; exact h5)
        · exact ihd (l + 1) (by omega) _ hs h5
  exact key T 0 (by omega) _ (P874.requestState_zero hc) hy

theorem solid_corner {y} {t} (hy : y ∈ range (flagInclusion (representative x.2.1.1.1).1.val t)) (hc : Corner _ y) :
    ∃ k : Fin 3, flagInclusion (representative x.2.1.1.1).1.val t (triangleCorner k) = y := by
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨t', b, h⟩ := hc
  exact ⟨if b then 2 else 0, by rw [corner_same h]⟩

theorem slice_centre {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {lo hi : ℕ} {t : ST1.Flag n}
    (h : flagInclusion M.1.val t P874.centre ∈ r.slice lo hi) : t ∈ r.sliceFlags lo hi := by
  obtain ⟨t', ht, p, hp⟩ := mem_iUnion₂.mp h
  obtain rfl := (P874.centre_flag hp.symm).2
  exact ht

/-- **Every flag has a corner in a sweep or in a terminal.** -/
theorem covers_of {c : FiniteChartCode} (hR : c.Realized x P m) (H : NoHole x P m (mosaicRequests c.key.requests)) :
    Covers c x P m := by
  intro t
  have A := P865.adm_of hR.1
  have hV : ∀ i r, (mosaicRequests c.key.requests)[i]? = some r →
      (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).Valid P (mosaicRequests c.key.requests) m := fun i r hr =>
    hR.1.2.1 _ (List.mem_of_getElem? (P1159.piece_at hr))
  suffices h : ∃ y ∈ range (flagInclusion (representative x.2.1.1.1).1.val t), Corner _ y ∧
      InSolid x P m (mosaicRequests c.key.requests) y by
    obtain ⟨y, h1, h2, i, r, hr, hs, h3⟩ := h
    obtain ⟨k, hk⟩ := solid_corner h1 h2
    exact ⟨i, r, hr, hs, k, hk ▸ h3⟩
  obtain ⟨i, r, hr, hmem⟩ := A.cover (P865.centreOf x t)
  by_cases hcen : IsCentral r
  · obtain ⟨u, v, rfl⟩ := hcen
    obtain ⟨c₁, -, h1, -, -⟩ := H.node [] H.blue
    obtain ⟨c₂, -, h2, -, -⟩ := H.node [0] H.red
    obtain ⟨pair, hp⟩ := P865.cut_of h1
    have e1 : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by simp [mosaicCaller, hp]
    have e2 : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by simp [mosaicCaller, hp, descendMosaicCaller]
    obtain ⟨y, h3, h4, h5⟩ := central_corner hp (slice_centre hmem)
    refine ⟨y, h3, h4, ?_⟩
    rcases h5 with h5 | h5
    · exact corner_solid hV H _ [] H.blue le_rfl _ e1 y h4 h5
    · exact corner_solid hV H _ [0] H.red le_rfl _ e2 y h4 h5
  · obtain ⟨d, hd⟩ := P865.caller_of (hV i r hr) hcen
    have hin : (.inl t) ∈ nameDarts x r.address := by
      rcases P865.centre_cases (hV i r hr) hcen hmem with ⟨-, l, -, -, h⟩ | ⟨-, h⟩ | ⟨-, e, -, h⟩
      · exact st_sub hd l (at_sub l h)
      · exact st_sub hd _ h
      · exact st_sub hd _ (at_sub _ h.1)
    rw [P865.nameDarts_eq hd] at hin
    have h1 : flagInclusion (representative x.2.1.1.1).1.val t (triangleCorner (if false then 2 else 0)) ∈ d.disk.cell :=
      dart_cell (exact_mosaic hd).good hin (mem_range_self _)
    exact ⟨_, mem_range_self _, ⟨t, false, rfl⟩, corner_solid hV H _ r.address
      ⟨r, List.mem_of_getElem? hr, hcen, .refl⟩ le_rfl d hd _ ⟨t, false, rfl⟩ h1⟩

end CriticalFK.P1824
#print axioms CriticalFK.P1824.covers_of
