import CriticalFK.P1311Coords
import CriticalFK.P1311Marks
import CriticalFK.P1115
import CriticalFK.P552Accounting

/-! P1311: the coordinate limits of a stable chart, and the row limits at almost every sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S08 I01 P1153

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- Side changes of a sweep. -/
theorem sweep_limit (g : Good p ω) (hm : MarkLimits p (ω, m)) (hl : Legal p ω m h) {n : ℕ} {b t u}
    (hr : (mosaicRequests h)[n]? = some (.sweep b t u)) :
    (∃ y, Tendsto (fun j => ((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n
      (.sweep b t u)).sideChange.1 : ℝ) / p.scale j) atTop (𝓝 y)) ∧
    ∃ y, Tendsto (fun j => ((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n
      (.sweep b t u)).sideChange.2 : ℝ) / p.scale j) atTop (𝓝 y) := by
  have h0 := hl.at hr
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) b = some c :=
    h0.mono fun j hj => state_caller hj.2.1
  obtain ⟨a, v, hv, hf⟩ := follow g b hc
  have hT : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m b t ∧
      ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m b u := h0.mono fun j hj => by
    replace hj := hj.2.2.2
    rw [P562.readMosaicPiece_request] at hj
    exact ⟨hj.1, hj.2.1⟩
  have key : ∀ᶠ j in atTop, ∀ s : Fin 2, ((if s = 0 then
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).sideChange.1 else
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).sideChange.2 : ℤ) : ℝ) =
      (sd (fs (p.finite j ω) a (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b u)) s : ℝ) -
      sd (fs (p.finite j ω) a (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b t)) s := by
    filter_upwards [h0, hf] with j hj h1 s
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hj.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hj.2.2.1
    have hz' : mosaicState (p.finite j ω) b
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b t) = some z := hz
    have hw' : mosaicState (p.finite j ω) b
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b u) = some w := hw
    rw [← state_sides h1 hz', ← state_sides h1 hw']
    simp only [MosaicPiece.sideChange, hz, hw, Option.map_some, Option.getD_some]
    fin_cases s <;> simp [sd]
  have lim : ∀ s : Fin 2, ∃ y, Tendsto (fun j => ((if s = 0 then
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).sideChange.1 else
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).sideChange.2 : ℤ) : ℝ) /
      p.scale j) atTop (𝓝 y) := fun s => by
    obtain ⟨y₁, h1⟩ := time_limit g hm hv hf hl.positive (hT.mono fun _ h => h.1) s
    obtain ⟨y₂, h2⟩ := time_limit g hm hv hf hl.positive (hT.mono fun _ h => h.2) s
    refine ⟨_, (h2.sub h1).congr' ?_⟩
    filter_upwards [key] with j hj
    rw [hj s, sub_div]
  exact ⟨by simpa using lim 0, by simpa using lim 1⟩

/-- Size of a designated bridge. -/
theorem bridge_limit (g : Good p ω) (hl : Legal p ω m h) {n : ℕ} {b ε}
    (hr : (mosaicRequests h)[n]? = some (.bridge b ε)) :
    ∃ y, Tendsto (fun j => (mosaicFirstValue (p.finite j ω) (p.scale j) h m (.bridge n) : ℝ) / p.scale j)
      atTop (𝓝 y) := by
  obtain ⟨a, y, hy⟩ := jump_event g hl hr rfl
  refine ⟨y, tendsto_of_close fun η hη => ?_⟩
  filter_upwards [hy η hη] with j ⟨i, e, h1, _, h3, h4⟩
  have e1 : (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[n]? =
      some (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.bridge b ε)) := by
    simp [finiteMosaicPieces, List.getElem?_zipIdx, hr]
  have e2 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.bridge b ε)).events = [e] := by
    simp [readMosaicPiece, MosaicRequest.address, h1]
  have e3 : mosaicFirstValue (p.finite j ω) (p.scale j) h m (.bridge n) = (stepSize e.step : ℕ) := by
    simp only [mosaicFirstValue, e1, Option.bind_some, e2, List.head?_cons, Option.map_some]
    cases hs : e.step with
    | bridge s k => rfl
    | face s v => rw [hs] at h3; simp [isFace] at h3
  rw [e3, Int.cast_natCast]
  exact h4

/-- The first coordinates of the ordinary requests. -/
theorem first_limit (g : Good p ω) (hm : MarkLimits p (ω, m)) (hl : Legal p ω m h) {key : S12.CoordinateKey}
    (hk : key ∈ (mosaicSchema (mosaicRequests h)).first) (hf : ∀ b i, key ≠ .freshMark b i) :
    ∃ y, Tendsto (fun j => (mosaicFirstValue (p.finite j ω) (p.scale j) h m key : ℝ) / p.scale j) atTop (𝓝 y) := by
  cases key with
  | freshMark b i => exact absurd rfl (hf b i)
  | outer i =>
    rcases ranked h MosaicRequest.isChunk i with h1 | ⟨n, r, h1, h2, h3⟩
    · exact ⟨0, tendsto_const_nhds.congr fun j => by simp [mosaicFirstValue, pieceWithChunk, h1]⟩
    · obtain ⟨⟨y, hy⟩, -⟩ := chunk_limit g hl h1 h2
      exact ⟨y, hy.congr fun j => by simp [mosaicFirstValue, pieceWithChunk, h3]⟩
  | bridge i =>
    obtain ⟨⟨r, n⟩, h1, h2⟩ := List.mem_flatMap.mp hk
    have h3 := List.mem_zipIdx_iff_getElem?.mp h1
    cases r <;> simp [requestCoordinates] at h2
    subst h2
    exact bridge_limit g hl h3
  | sweepLeft i =>
    rcases ranked h MosaicRequest.isSweep i with h1 | ⟨n, r, h1, h2, h3⟩
    · exact ⟨0, tendsto_const_nhds.congr fun j => by simp [mosaicFirstValue, pieceWithSweep, h1]⟩
    · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h2
      obtain ⟨y, hy⟩ := (sweep_limit g hm hl h1).1
      exact ⟨y, hy.congr fun j => by simp [mosaicFirstValue, pieceWithSweep, h3]⟩
  | sweepRight i =>
    rcases ranked h MosaicRequest.isSweep i with h1 | ⟨n, r, h1, h2, h3⟩
    · exact ⟨0, tendsto_const_nhds.congr fun j => by simp [mosaicFirstValue, pieceWithSweep, h1]⟩
    · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h2
      obtain ⟨y, hy⟩ := (sweep_limit g hm hl h1).2
      exact ⟨y, hy.congr fun j => by simp [mosaicFirstValue, pieceWithSweep, h3]⟩

/-- A mark of a stable chart is a mark of one complete birth. -/
theorem mark_limit (g : Good p ω) (hu : SeedRange p ω) (hl : Legal p ω m h) {key : BirthMark}
    (hk : ∀ᶠ j in atTop, key ∈ chartMarkKeys (p.finite j ω) h) :
    ∃ y, Tendsto (fun j => (birthMarkValue (p.finite j ω) key : ℝ) / p.scale j) atTop (𝓝 y) := by
  obtain ⟨b, i⟩ := key
  refine birth_limit g hu i ?_
  filter_upwards [hk, hl] with j h1 h2
  obtain ⟨r, hr, h3⟩ := List.mem_flatMap.mp (List.mem_dedup.mp h1)
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hr
  have h4 := (h2 _ (piece_mem hn)).2.1
  have hc : ∃ c, mosaicCaller (p.finite j ω) r.address = some c := by
    cases r with
    | bridge a ε | face a ε | chunk a ε t u =>
      by_contra h0
      have h5 : mosaicCaller (p.finite j ω) a = none := by
        by_contra h6; exact h0 (Option.ne_none_iff_exists'.mp h6)
      simp [readMosaicPiece, MosaicRequest.address, mosaicJump, mosaicJumpIndices, mosaicTrace, h5] at h4
    | _ => exact state_caller h4
  obtain ⟨c, hc⟩ := hc
  have h5 : (b, i) ∈ callerMarkKeys (p.finite j ω) r.address := by
    split at h3
    · simp at h3
    · simp at h3
    · exact h3
  have h6 : b = poolBirth (p.finite j ω) r.address := by
    simp only [callerMarkKeys, List.mem_cons, Prod.mk.injEq, Option.mem_toList, Option.map_eq_some_iff] at h5
    rcases h5 with h5 | ⟨k, -, h5, -⟩
    · exact h5.1
    · exact h5.symm
  exact h6 ▸ birth_fresh hc

/-- **All first coordinates of a stable chart converge.** -/
theorem coordinate_limit (g : Good p ω) (hu : SeedRange p ω) (hm : MarkLimits p (ω, m)) {c : FiniteChartCode}
    (hc : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (i : Fin c.key.schema.first.length) :
    Tendsto (fun j => ((chartCoordinates c.key (p.finite j ω) (p.scale j) m).Y i : ℝ) / p.scale j) atTop
      (𝓝 (limitCoordinate p c (ω, m) i)) := by
  have hl : Legal p ω m c.key.requests := hc.mono fun j hj => hj.1.2.1
  have hk : ∀ᶠ j in atTop, c.key.marks = chartMarkKeys (p.finite j ω) c.key.requests := hc.mono fun j hj =>
    (congrArg (fun d : FiniteChartCode => d.key.marks) hj.2).symm
  suffices H : ∃ y, Tendsto (fun j => ((chartCoordinates c.key (p.finite j ω) (p.scale j) m).Y i : ℝ) / p.scale j)
      atTop (𝓝 y) by
    obtain ⟨y, hy⟩ := H
    have e : limitCoordinate p c (ω, m) i = y := by
      refine Tendsto.liminf_eq (hy.congr fun j => ?_)
      simp [macroCoordinates, i.isLt]
    rwa [e]
  have hmem : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem _
  simp only [chartCoordinates]
  generalize c.key.schema.first[i] = key at hmem ⊢
  rcases List.mem_append.mp hmem with h1 | h1
  · obtain ⟨h2, h3⟩ := List.mem_filter.mp h1
    have h4 : ∀ b i, key ≠ .freshMark b i := by rintro b i rfl; simp at h3
    obtain ⟨y, hy⟩ := first_limit g hm hl h2 h4
    refine ⟨y, hy.congr fun j => ?_⟩
    cases key <;> first | rfl | exact absurd rfl (h4 _ _)
  · obtain ⟨⟨b, k⟩, h2, rfl⟩ := List.mem_map.mp h1
    obtain ⟨y, hy⟩ := mark_limit g hu hl (hk.mono fun j hj => hj ▸ h2)
    exact ⟨y, hy.congr fun j => by simp⟩

/-- **The discrepancies of a stable chart vanish.** -/
theorem discrepancy_limit (g : Good p ω) {c : FiniteChartCode}
    (hc : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (i : Fin c.key.schema.chunks) :
    Tendsto (fun j => ((chartCoordinates c.key (p.finite j ω) (p.scale j) m).e i : ℝ) / p.scale j) atTop (𝓝 0) := by
  have hl : Legal p ω m c.key.requests := hc.mono fun j hj => hj.1.2.1
  rcases ranked c.key.requests MosaicRequest.isChunk i with h1 | ⟨n, r, h1, h2, h3⟩
  · refine tendsto_const_nhds.congr fun j => ?_
    simp [chartCoordinates, mosaicCoordinates, mosaicInner, mosaicOuter, pieceWithChunk, h1]
  · refine (chunk_limit g hl h1 h2).2.congr fun j => ?_
    simp [chartCoordinates, mosaicCoordinates, mosaicInner, mosaicOuter, pieceWithChunk, h3]

end CriticalFK.P1311
