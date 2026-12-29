import CriticalFK.P878Rows

/-! P878: separation of groups, columns and entries of the compiled matrix. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P878
open I01

/-- Finite completeness puts pieces of different blocks into disjoint buffers. -/
theorem group_assignment {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {B : ℕ}
    {buffers : S12.PrivateBuffers B ST1.Sphere} {j : ℕ} {ω : Ω} {h : ℕ} {m : MosaicMarks}
    {b i : ℕ} (hi : i ∈ (retentionGroups p buffers j ω h m)[b]?.getD []) :
    ∃ hb : b < B, (finiteRetention p buffers j ω h m).assignment i = some ⟨b, hb⟩ := by
  unfold retentionGroups at hi
  rw [List.getElem?_map] at hi
  by_cases hb : b < B
  · refine ⟨hb, ?_⟩
    rw [List.getElem?_eq_getElem (by simpa using hb)] at hi
    simp only [Option.map_some, Option.getD_some, List.getElem_finRange, List.mem_filter,
      decide_eq_true_eq] at hi
    exact hi.2
  · rw [List.getElem?_eq_none (by simpa using hb)] at hi
    simp at hi

theorem apart_of {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {B : ℕ}
    {buffers : S12.PrivateBuffers B ST1.Sphere} (hs : buffers.Separated) {j : ℕ}
    {c : FiniteChartCode} {z : Ω × MosaicMarks}
    (hc : (finiteRetention p buffers j z.1 c.key.requests z.2).Complete buffers)
    (hg : retentionGroups p buffers j z.1 c.key.requests z.2 = c.groups) :
    Apart c (p.finite j z.1) (p.scale j) z.2 ∧
      ∀ b b' i : ℕ, i ∈ c.groups[b]?.getD [] → i ∈ c.groups[b']?.getD [] → b = b' := by
  constructor
  · intro b b' i i' q q' hi hi' hq hq' ⟨a, ha, ha'⟩
    rw [← hg] at hi hi'
    obtain ⟨hb, h₁⟩ := group_assignment hi
    obtain ⟨hb', h₂⟩ := group_assignment hi'
    by_contra hne
    have hd := hs.2 ⟨b, hb⟩ ⟨b', hb'⟩ (fun h => hne (congrArg Fin.val h))
    have key : ∀ {i : ℕ} {q : MosaicPiece (p.finite j z.1)} {b : Fin B},
        mosaicPieceAt (p.finite j z.1) (p.scale j) c.key.requests z.2 i = some q →
        (finiteRetention p buffers j z.1 c.key.requests z.2).assignment i = some b →
        a ∈ q.cell ∪ q.star → p.placement z.1 j a ∈ buffers.buffer b := by
      intro i q b hq hb ha
      apply hc.2 i b hb
      change _ ∈ retainedCell p j z.1 c.key.requests z.2 i ∪
        retainedStar p j z.1 c.key.requests z.2 i
      simp only [retainedCell, retainedStar, hq, Option.map_some, Option.getD_some]
      rcases ha with ha | ha
      · exact .inl ⟨a, ha, rfl⟩
      · exact .inr ⟨a, ha, rfl⟩
    exact Set.disjoint_left.mp hd (key hq h₁ ha) (key hq' h₂ ha')
  · intro b b' i hi hi'
    rw [← hg] at hi hi'
    obtain ⟨hb, h₁⟩ := group_assignment hi
    obtain ⟨hb', h₂⟩ := group_assignment hi'
    exact congrArg Fin.val (Option.some.inj (h₁.symm.trans h₂))

/-- The compiled matrix has the prescribed columns at all large sizes. -/
theorem compiled_columns {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {B : ℕ}
    {buffers : S12.PrivateBuffers B ST1.Sphere} {c : FiniteChartCode} {bound : ℕ}
    {z : Ω × MosaicMarks} (hz : Supported p buffers c bound z)
    (h2 : ∀ (φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ)
        (ψ : IntVec c.key.schema.chunks →ₗ[ℤ] ℤ) (k : ℤ),
        (∀ᶠ j in atTop,
          let y := chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2
          φ y.Y + ψ y.e + k = 0) → φ = 0)
    (h3 : ∀ (b : Fin c.blocks) (i : Fin (c.dim b)),
      c.rows[b][i].isRetainedCoordinate = false → RowHistory p c z c.rows[b][i]) :
    ∀ᶠ j in atTop, ColumnsAt c (p.finite j z.1) (p.scale j) z.2 (compiledProgram c).compile.M := by
  simp only [ColumnsAt, eventually_all]
  intro b i
  by_cases hr : c.rows[b][i].isRetainedCoordinate = true
  · refine .of_forall fun j => ?_
    have hk := P553.retained_key_mem c hz.1 b _ (List.getElem_mem i.isLt) hr
    obtain ⟨l, hl, he⟩ := List.mem_iff_getElem.mp hk
    have hc := P553.retained_compiled c hz.1 b i hr ⟨l, hl⟩ he
    have hv : ∀ κ, ((LinearMap.proj i).comp ((LinearMap.proj b).comp
        (compiledProgram c).compile.M)) (keyVec c κ) =
          if κ = P553.retainedKey c.rows[b][i] then 1 else 0 := by
      intro κ
      change (compiledRow c c.rows[b][i]).compile.first (keyVec c κ) = _
      rw [hc]
      change (if c.key.schema.first[l] = κ then (1 : ℤ) else 0) = _
      rw [he]
      simp only [eq_comm]
      rfl
    generalize c.rows[b][i] = q at hr hv
    cases q <;> simp only [SlotRowQuery.isRetainedCoordinate, Bool.false_eq_true] at hr <;>
      exact hv
  · obtain ⟨φ, ψ, k, hh⟩ := h3 b i (by simpa using hr)
    have he : φ = (LinearMap.proj i).comp ((LinearMap.proj b).comp
        (compiledProgram c).compile.M) := by
      rw [← sub_eq_zero]
      refine h2 _ (ψ - (compiledRow c c.rows[b][i]).compile.discrepancy)
        (k - (compiledRow c c.rows[b][i]).compile.constant) ?_
      filter_upwards [hh, hz.2.1] with j hj hx
      have h1 := compiledProgram_exact c hz.1 _ _ _ hx.2 b i
      have h2 := Option.some.inj (hj.1.symm.trans h1)
      change _ = (compiledRow c c.rows[b][i]).eval _ _ at h2
      rw [← S12.compile_eval] at h2
      simp only [S12.IntegerRow.eval] at h2
      change (φ _ - (compiledRow c c.rows[b][i]).compile.first _) + (ψ _ - _) + _ = 0
      linarith
    filter_upwards [hh] with j hj
    exact he ▸ hj.2

theorem entry_bound {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m)
    {N : IntVec c.key.schema.first.length →ₗ[ℤ] ((b : Fin c.blocks) → IntVec (c.dim b))}
    (hN : ColumnsAt c x P m N) {i : ℕ} {p : MosaicPiece x}
    (hp : mosaicPieceAt x P c.key.requests m i = some p) (hs : p.request.isSweep = true)
    (b : Fin c.blocks) :
    N (leftVec c i) b ∈ intBox (c.dim b) 1 ∧ N (rightVec c i) b ∈ intBox (c.dim b) 1 := by
  have key : ∀ l : Fin (c.dim b), |N (leftVec c i) b l| ≤ 1 ∧ |N (rightVec c i) b l| ≤ 1 := by
    intro l
    have hm : c.rows[b][l] ∈ c.rows[b] := List.getElem_mem l.isLt
    have hr := hN b l
    have hl : N (leftVec c i) b l =
      ((LinearMap.proj l).comp ((LinearMap.proj b).comp N)) (leftVec c i) := rfl
    have hr' : N (rightVec c i) b l =
      ((LinearMap.proj l).comp ((LinearMap.proj b).comp N)) (rightVec c i) := rfl
    rw [hl, hr']
    clear hl hr'
    generalize ((LinearMap.proj l).comp ((LinearMap.proj b).comp N) :
      IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) = φ at hr ⊢
    generalize c.rows[b][l] = q at hm hr
    have hif : ∀ (A : Prop) [Decidable A] (τ : ℤ), (τ = 1 ∨ τ = -1) →
        |if A then τ else 0| ≤ 1 := by
      intro A _ τ hτ
      by_cases hA : A
      · rcases hτ with rfl | rfl <;> simp [hA]
      · simp [hA]
    have hret : ∀ κ' : S12.CoordinateKey,
        (∀ κ, φ (keyVec c κ) = if κ = κ' then 1 else 0) →
        |φ (leftVec c i)| ≤ 1 ∧ |φ (rightVec c i)| ≤ 1 := by
      intro κ' h
      unfold leftVec rightVec
      rw [h, h]
      exact ⟨hif _ 1 (.inl rfl), hif _ 1 (.inl rfl)⟩
    cases q with
    | outer j => exact hret _ hr
    | left j => exact hret _ hr
    | right j => exact hret _ hr
    | terminal t =>
      obtain ⟨q, hq⟩ := terminal_piece hx b hm
      have := (hr q hq).1 i p hp hs
      rw [this.1, this.2]
      exact ⟨hif _ 1 (.inl rfl), hif _ 1 (.inl rfl)⟩
    | transport s t rev r =>
      obtain ⟨τ, hτ, n, _, h, _⟩ := hr
      rw [(h i p hp hs).1, (h i p hp hs).2]
      exact ⟨hif _ τ hτ, hif _ (-τ) (by omega)⟩
    | threshold s t rev r =>
      obtain ⟨τ, hτ, n, _, h, _⟩ := hr
      rw [(h i p hp hs).1, (h i p hp hs).2]
      exact ⟨hif _ τ hτ, hif _ (-τ) (by omega)⟩
  exact ⟨fun l => abs_le.mp (key l).1, fun l => abs_le.mp (key l).2⟩

end CriticalFK.P878
