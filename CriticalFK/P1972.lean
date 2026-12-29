import CriticalFK.P1972Chart
import CriticalFK.P1972Join

/-! P1972: `P1920.Gap2`. Two maps whose cuts have the same disks and runs and whose sides carry the same tapes are whole charts
together, with the same `full`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659
open P1302 (callers entered stopStep centralRuns codeOf)

variable {x y : PalmSample} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks}

/-- With an address all addresses in front of it are used. -/
theorem take_used (hx : H22.Whole c P m x) {b : S12.Address} (hb : ∃ r ∈ mosaicRequests c.key.requests, b <+: r.address) (j : ℕ) :
    b.take j ∈ callers c := by
  obtain ⟨r, hr, hb⟩ := hb
  by_cases h : b.take j = []
  · rw [h]; exact P1920.blue_used hx
  · exact P1596.mem_callers.2 ⟨r, hr, P1596.mem_ancestors.2 ⟨(List.take_prefix j b).trans hb, .inl h⟩⟩

theorem caller_front {a : S12.Address} (ha : a ∈ callers c) : ∃ r ∈ mosaicRequests c.key.requests, a <+: r.address := by
  obtain ⟨r, hr, h⟩ := P1596.mem_callers.1 ha
  exact ⟨r, hr, (P1596.mem_ancestors.1 h).1⟩

theorem ring_count {n n' : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated n'} {r : RingPanel M} {r' : RingPanel N}
    (h : r'.length = r.length) (hb : ∀ i i', i'.val = i.val → r'.baseIndex i' = r.baseIndex i) (k : ℕ) :
    ((List.finRange r'.length).filter fun i => r'.baseIndex i = k).length =
      ((List.finRange r.length).filter fun i => r.baseIndex i = k).length := by
  obtain ⟨n, o, f, g, l, s⟩ := r
  obtain ⟨n', o', f', g', l', s'⟩ := r'
  dsimp only at h hb
  subst h
  obtain rfl : f' = f := funext fun i => hb i i rfl
  rfl

section
variable (T : Twin x y) (hx : H22.Whole c P m x)
include T hx

theorem Twin.here {a : S12.Address} (ha : a ∈ callers c) : Here T.W a := by
  obtain ⟨d, hd⟩ := P1920.caller_some hx ha
  have h := T.code a
  rw [hd] at h
  cases he : mosaicCaller y a with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    cases h with
    | some h => exact ⟨d, e, hd, he, h, P1920.size_pos hx ha hd⟩

theorem Twin.reach : Reach T c.key.requests := fun r hr j => T.here hx (take_used hx ⟨r, hr, List.prefix_rfl⟩ j)

theorem Twin.birth' {a : S12.Address} (ha : a ∈ callers c) : poolBirth y a = poolBirth x a :=
  T.birth fun j => T.here hx (take_used hx (caller_front ha) j)

omit hx in
theorem Twin.runs : centralRuns y = centralRuns x := by
  unfold centralRuns
  rw [T.blue]
  exact List.map_congr_left fun k _ => by rw [ring_count T.len T.base]

theorem Twin.stop (a : S12.Address) : stopStep c y P m a = stopStep c x P m a := by
  have key : ∀ {l : List (MosaicPiece x)} {l' : List (MosaicPiece y)}, List.Forall₂ (PcR T.W) l l' →
      (l'.filter fun p => p.request.address = a).map (·.last) = (l.filter fun p => p.request.address = a).map (·.last) := by
    intro l l' h
    induction h with
    | nil => rfl
    | cons h _ ih =>
      rw [List.filter_cons, List.filter_cons, h.request]
      split_ifs
      · rw [List.map_cons, List.map_cons, ih, h.last]
      · exact ih
  unfold P1302.stopStep
  rw [T.entered, key (T.pieces (P := P) (m := m) (T.reach hx))]

theorem Twin.pool {b : S12.Address} (hb : b ∈ callers c) : H22.pool c y b = H22.pool c x b := by
  have h1 : H22.poolLen c y b = H22.poolLen c x b := by
    unfold H22.poolLen
    congr 1
    refine List.filterMap_congr fun a ha => ?_
    rw [T.birth' hx ha, T.index (T.here hx ha)]
  unfold H22.pool
  rw [T.birth' hx hb, h1, T.rim]
  congr 3
  exact List.map_congr_left fun j _ => T.slot (T.here hx hb) j

/-- **The data are the same.** -/
theorem Twin.full : H22.full c P m y = H22.full c P m x := by
  unfold H22.full P1302.chartCode
  rw [T.runs]
  refine Prod.ext (Prod.ext rfl (List.map_congr_left fun a _ => ?_)) (List.map_congr_left fun b hb => T.pool hx hb)
  rw [T.stop hx, T.entered]
  exact T.code_eq _ _ _ _

/-- **The second map is a whole chart.** -/
theorem Twin.whole : H22.Whole c P m y := by
  have H := T.reach hx
  have hl := T.pieces (P := P) (m := m) H
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4, h5, -⟩, ⟨h6, h7⟩, h8, h9⟩ := hx
  have get : ∀ p' ∈ finiteMosaicPieces y P c.key.requests m, ∃ p ∈ finiteMosaicPieces x P c.key.requests m, PcR T.W p p' := by
    intro p' hp'
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp'
    obtain ⟨p, hp, hq⟩ := option_rel_right (forall₂_get hl n) hn
    exact ⟨p, List.mem_of_getElem? hp, hq⟩
  have put : ∀ p ∈ finiteMosaicPieces x P c.key.requests m, ∃ p' ∈ finiteMosaicPieces y P c.key.requests m, PcR T.W p p' := by
    intro p hp
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp
    rcases P1404.rel_get hl n with ⟨g1, -⟩ | ⟨a, b, g1, g2, g3⟩
    · rw [hn] at g1; cases g1
    · obtain rfl := Option.some.inj (hn.symm.trans g1)
      exact ⟨b, List.mem_of_getElem? g2, g3⟩
  suffices h : P1300.SidesBalanced c P y m ∧ P1300.NoGap (finiteMosaicPieces y P c.key.requests m) ∧
      P1751.Closed c P m y ∧ H22.Tight (P1751.piecesOf c P m y) from
    ⟨⟨T.admissible H h1, (T.chart H h1.2.1 _).trans h2⟩, ⟨h.1, h4, h.2.1, h.2.2.1, h.2.2.2, h9⟩, h.2.2.1, h.2.2.2, h9⟩
  refine ⟨?_, ?_, ⟨h6, ?_⟩, ?_⟩
  · intro p' hp' f hf s runs hs
    obtain ⟨p, hp, hq⟩ := get p' hp'
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨e, he, h10⟩ := option_rel_right (forall₂_get hq.events n) hn
    exact h3 p hp e (List.mem_of_getElem? he) s runs (h10.step.symm.trans hs)
  · intro p' hp' h0
    obtain ⟨p, hp, hq⟩ := get p' hp'
    obtain ⟨q, g1, g2, g3, g4⟩ := h5 p hp (hq.first ▸ h0)
    obtain ⟨q', k1, k2⟩ := put q g1
    exact ⟨q', k1, by rw [k2.request, hq.request]; exact g2, by rw [k2.request]; exact g3, by rw [k2.last, hq.first]; exact g4⟩
  · intro p' hp' hj
    obtain ⟨p, hp, hq⟩ := get p' hp'
    rw [hq.request] at hj
    rw [T.entered, hq.request, hq.first]
    exact h7 p hp hj
  · intro p' hp' hj
    obtain ⟨p, hp, hq⟩ := get p' hp'
    rw [hq.request] at hj
    obtain ⟨q, g1, g2, g3⟩ := h8 p hp hj
    obtain ⟨q', k1, k2⟩ := put q g1
    exact ⟨q', k1, by rw [k2.request, hq.request]; exact g2, by rw [k2.last, hq.first]; exact g3⟩
end

/-- **Two maps with the same disks.** -/
theorem Gap2_of : CriticalFK.P1920.Gap2 := by
  intro c _ h0 P _ m x y U hx hbx hby hd hr mx my
  obtain ⟨T⟩ := twin_exists hbx hby hd hr (P1920.disk_pos hx h0 hbx) mx my
  exact ⟨T.whole hx, T.full hx, fun h a ha => T.aimed (T.here hx ha) (h a ha)⟩

end CriticalFK.P1972

#print axioms CriticalFK.P1972.Gap2_of
