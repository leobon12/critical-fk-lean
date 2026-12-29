import CriticalFK.P2119Tree
import CriticalFK.P1972Chart
import CriticalFK.P1972Join

/-! P2119 (after P1972): `P1920.Gap2`. Two maps whose cuts have the same disks and runs and whose sides carry the same tapes are whole charts
together, with the same `full`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2119.Two
open I01 S03 S08 S48 P656 P659
open P1302 (callers entered stopStep centralRuns codeOf)

open P1972
variable {N : ℕ} {x y : PalmSample} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks}

/-- With an address all addresses in front of it are used. -/
theorem take_used (hx : Good c P m x) {b : S12.Address} (hb : ∃ r ∈ mosaicRequests c.key.requests, b <+: r.address) (j : ℕ) :
    b.take j ∈ callers c := by
  obtain ⟨r, hr, hb⟩ := hb
  by_cases h : b.take j = []
  · rw [h]; exact blue_used hx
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
variable (T : Twin x y) (hx : Good c P m x)
include T hx

theorem tw_here {a : S12.Address} (ha : a ∈ callers c) : Here T.W a := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  have h := T.code a
  rw [hd] at h
  cases he : mosaicCaller y a with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    cases h with
    | some h => exact ⟨d, e, hd, he, h, size_pos hx ha hd⟩

theorem tw_reach : Reach T c.key.requests := fun r hr j => (tw_here T) hx (take_used hx ⟨r, hr, List.prefix_rfl⟩ j)

theorem tw_birth' {a : S12.Address} (ha : a ∈ callers c) : poolBirth y a = poolBirth x a :=
  T.birth fun j => (tw_here T) hx (take_used hx (caller_front ha) j)

omit hx in
theorem tw_runs : centralRuns y = centralRuns x := by
  unfold centralRuns
  rw [T.blue]
  exact List.map_congr_left fun k _ => by rw [ring_count T.len T.base]

theorem tw_stop (a : S12.Address) : stopStep c y P m a = stopStep c x P m a := by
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
  rw [T.entered, key (T.pieces (P := P) (m := m) ((tw_reach T) hx))]

theorem tw_pool {b : S12.Address} (hb : b ∈ callers c) : pool c N y b = pool c N x b := by
  have h1 : seen c N y b = seen c N x b := by
    unfold seen
    congr 1
    unfold H22.poolLen
    congr 1
    refine List.filterMap_congr fun a ha => ?_
    rw [(tw_birth' T) hx ha, T.index ((tw_here T) hx ha)]
  unfold pool
  rw [(tw_birth' T) hx hb, h1, T.rim]
  congr 3
  exact List.map_congr_left fun j _ => T.slot ((tw_here T) hx hb) j

/-- **The data are the same.** -/
theorem tw_full : fullN c N P m y = fullN c N P m x := by
  unfold fullN P1302.chartCode
  rw [(tw_runs T)]
  refine Prod.ext (Prod.ext rfl (List.map_congr_left fun a _ => ?_)) (List.map_congr_left fun b hb => (tw_pool T) hx hb)
  rw [(tw_stop T) hx, T.entered]
  exact T.code_eq _ _ _ _

/-- **The second map is good.** -/
theorem tw_whole : Good c P m y := by
  have H := tw_reach T hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := good_iff.1 hx
  exact good_iff.2 ⟨⟨T.admissible H h1, (T.chart H h1.2.1 _).trans h2⟩, h3⟩
end

/-- **Two maps with the same disks.** -/
theorem same_disks {U : Bool → Seeds} (hx : Good c P m x) (hbx : x.2.2.2 = false) (hby : y.2.2.2 = false)
    (hp : ∀ s, 0 < (codeDisk (readCode x) s).1) (hd : ∀ s, codeDisk (readCode y) s = codeDisk (readCode x) s)
    (hr : P1596.wordRuns (readCode y).2.1 = P1596.wordRuns (readCode x).2.1) (mx : P1920.SideMatch x (readCode x) U)
    (my : P1920.SideMatch y (readCode y) U) :
    Good c P m y ∧ fullN c N P m y = fullN c N P m x ∧ (P1920.Aimed c x → P1920.Aimed c y) := by
  obtain ⟨T⟩ := twin_exists hbx hby hd hr hp mx my
  exact ⟨tw_whole T hx, tw_full T hx, fun h a ha => T.aimed (tw_here T hx ha) (h a ha)⟩

end CriticalFK.P2119.Two
