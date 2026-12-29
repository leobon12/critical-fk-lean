import CriticalFK.P2051Count
import CriticalFK.P2051Rows
import CriticalFK.P1159Main

/-! P2051: from the finite facts to the statement for one case. `twins_of`: two certified scenes with the same data are `Twins`. `window_of`: the typical
properties of the actual scene, each with its small mass, give the window. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2051
open I01 P1856

/-- What holds in one scene which fits and has no doubled piece, besides `Facts`. -/
structure Held (S : Scene) : Prop where
  /-- A flag belongs to one piece. -/
  apart : ∀ a c t, S.flag a = some t → S.flag c = some t → a.1 = c.1
  /-- Near a set which the block covers every flag is in the block. -/
  seen : ∀ Z, S.Covers Z → ∀ t, (S.tile t ∩ pt '' Z).Nonempty → ∃ a, S.flag a = some t
  /-- A label which a piece WITH A TRIANGLE uses up stands on an output port. -/
  openSlot : ∀ Z, S.Covers Z → ∀ k y n t, Slot S k y n (label S t) → (∃ c u, c.1 = k ∧ S.flag c = some u) → (S.tile t ∩ pt '' Z).Nonempty →
    ∃ a y' p, S.flag a = some t ∧ Open S a y' p
  /-- The rim of a terminal disk, counted from the active slot: first the left side, then the target, then the right side backwards. -/
  rim : ∀ k y n v a t, Slot S k y n v → request S k = some (.terminal a t) → ∃ pc D, S.piece k = some pc ∧
    pc.terminalDisk = some D ∧ ((v,n) ∈ port S k false 0 ∨ ∃ m, (v,m) ∈ port S k false 1 ∧ n + m = D.1)

/-- Rings, slices and bridges with the same number were found on the same side. -/
def Sided (S S' : Scene) : Prop := ∀ k p p', S.piece k = some p → S'.piece k = some p' → (FoundRight p ↔ FoundRight p')

section
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ}

theorem cover_of (hF : S.Fit) (hP : Plain S) (H : Held S) (hN : S.code.dim S.block ≤ N) : Cover S N where
  seen := H.seen
  openSlot := H.openSlot
  onLine := fun k y n v q p hs hv => on_line hs hv fun a t h => H.rim k y n v a t hs h
  signs := fun _ _ _ _ _ h => line_sign h
  lines := fun k y => (lines_le hF hP k y).trans (by exact_mod_cast hN)

theorem dim_eq (h : S.data = S'.data) : S.code.dim S.block = S'.code.dim S'.block := by
  have := congrArg List.length (rows_of (same_type h))
  rwa [List.length_map, List.length_map] at this

theorem twins_of {Λ : List Entry} {d : Data} (h : S.Certified η Z Λ d) (h' : S'.Certified η Z Λ d) (hP : Plain S) (hP' : Plain S')
    (F : Facts S N) (F' : Facts S' N) (H : Held S) (H' : Held S') (hN : S.code.dim S.block ≤ N) (R : ∀ k, LocalRigid S S' N k) : Twins S S' η Z N := by
  have hd : S.data = S'.data := h.data.trans h'.data.symm
  have some_iff (a : Spot) : (S.flag a).isSome = (S'.flag a).isSome := by
    simpa using congrArg Option.isSome ((R a.1).shape a.2.1 a.2.2)
  have key {T T' : Scene} (hT : Held T) (hs : ∀ a, (T.flag a).isSome = (T'.flag a).isSome) {a c : Spot} (hac : a.1 ≠ c.1)
      (he : T.flag a = T.flag c) : T'.flag a = T'.flag c := by
    cases e : T.flag a with
    | some t => exact absurd (hT.apart a c t e (he ▸ e)) hac
    | none =>
      have h1 := hs a
      have h2 := hs c
      rw [← he] at h2
      rw [e] at h1 h2
      have k1 : T'.flag a = none := Option.isNone_iff_eq_none.1 (by simpa using h1.symm)
      have k2 : T'.flag c = none := Option.isNone_iff_eq_none.1 (by simpa using h2.symm)
      rw [k1, k2]
  have C : Cross S S' := ⟨fun a c hac => ⟨key H some_iff hac, key H' (fun a => (some_iff a).symm) hac⟩,
    line_iff h.fit h'.fit hP hP' hd⟩
  refine ⟨F, F', cover_of h.fit hP H hN, cover_of h'.fit hP' H' (dim_eq hd ▸ hN), R, C, h.fine, h.covers,
    ⟨h'.fine, h'.covers, fun a y p => ((R a.1).rim a.2.1 a.2.2 y p).symm, C.line, ?_⟩⟩
  rintro ⟨i, n, b⟩ t u ht hu hn x hx x' hx'
  obtain ⟨e, he, h1, h2⟩ : ∃ e ∈ Λ, e.1 = (i,n) ∧ (e.2.2.2 : ℝ) ≤ η := by
    rcases hn with hn | hn
    · exact h.located.2 i n trivial ⟨b, by rwa [Scene.Near, spot_eq ht]⟩
    · exact h'.located.2 i n trivial ⟨b, by rwa [Scene.Near, spot_eq hu]⟩
  have h3 := h.located.1 e he b
  have h4 := h'.located.1 e he b
  rw [h1] at h3 h4
  have h5 := Metric.mem_ball.1 (h3 (by rwa [spot_eq ht]))
  have h6 := Metric.mem_ball.1 (h4 (by rwa [spot_eq hu]))
  linarith [dist_triangle_right x x' (rationalCenter e.2)]
end

/-- Points near Z₁ lie in Z. -/
theorem margin {Z₁ Z : Set ℂ} (h : Inside Z₁ Z) : ∃ r : ℝ, 0 < r ∧ ∀ x : ST1.Sphere, ∀ z ∈ pt '' Z₁, dist x z ≤ r → x ∈ pt '' Z := by
  have h1 : IsCompact (pt '' Z₁ : Set ST1.Sphere) := h.1.image OnePoint.continuous_coe
  have h2 : IsOpen (pt '' interior Z : Set ST1.Sphere) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
  obtain ⟨r, hr, h3⟩ := h1.exists_cthickening_subset_open h2 (image_mono h.2.2)
  exact ⟨r, hr, fun x z hz hx => image_mono interior_subset (h3 (Metric.mem_cthickening_of_dist_le x z r _ hz hx))⟩

theorem scale_tendsto (C : Case) : Tendsto C.x.primary.scale atTop atTop := (P1159.labels_ring C.blocks.1).1

/-- The window for scenes without doubled pieces, all rings on the same side. -/
def PlainWindow (C : Case) : Prop := ∀ Z₁ Z : Set ℂ, Inside Z₁ Z → ∀ ε : ℝ, 0 < ε →
  C.Forces Z fun S S' => Plain S → Plain S' → Sided S S' → S.Few S' ε Z₁

/-- **The window for one case**, from the finite facts and the typical properties. -/
theorem window_of (C : Case)
    (g2 : ∃ N : ℕ → ℕ, ∀ S S' : Scene, S.Fit → S'.Fit → S.data = S'.data → Plain S → Plain S' → Sided S S' → ∀ k, LocalRigid S S' (N S.data.1) k)
    (g3 : ∃ N : ℕ → ℕ, ∀ S : Scene, S.Fit → Plain S → Facts S (N S.data.1) ∧ Held S)
    (g4 : ∀ Z, IsCompact Z → ∀ ε : ℝ, 0 < ε → ∀ bound θ, θ ≠ 0 → ∃ δ : ℝ, 0 < δ ∧ Likely C Z bound θ (LargeRims Z ε δ))
    (g5 : ∀ Z, IsCompact Z → ∀ δ β : ℝ, 0 < δ → 0 < β → ∀ bound θ, θ ≠ 0 → ∃ κ : ℝ, 0 < κ ∧ Likely C Z bound θ (NearOnLoop Z δ β κ))
    (g6 : ∀ Z, IsCompact Z → ∀ ε : ℝ, 0 < ε → ∀ bound θ, θ ≠ 0 → ∃ β : ℝ, 0 < β ∧ Likely C Z bound θ (LinesApart Z ε β))
    (g7 : ∀ Z, IsCompact Z → ∀ κ : ℝ, 0 < κ → ∀ bound θ, θ ≠ 0 → ∃ ρ : ℝ, 0 < ρ ∧ Likely C Z bound θ (PortMesh Z κ ρ))
    (g8 : ∀ Z, IsCompact Z → ∀ ε ρ : ℝ, 0 < ε → 0 < ρ → ∀ bound θ, θ ≠ 0 → Likely C Z bound θ (ShortTrees Z ε ρ)) : PlainWindow C := by
  obtain ⟨N₁, g2⟩ := g2
  obtain ⟨N₂, g3⟩ := g3
  intro Z₁ Z hZ ε hε bound θ hθ
  let ν := P1856.localNumber ⟨C.c,C.b⟩
  obtain ⟨N, hN1, hNa, hNb, hNd⟩ : ∃ N : ℕ, 1 ≤ N ∧ N₁ ν ≤ N ∧ N₂ ν ≤ N ∧ C.c.dim C.b ≤ N :=
    ⟨1 + N₁ ν + N₂ ν + C.c.dim C.b, by omega, by omega, by omega, by omega⟩
  obtain ⟨r₀, hr₀, hr⟩ := margin hZ
  have hθ' : θ / 5 ≠ 0 := (ENNReal.div_pos hθ (by norm_num)).ne'
  let K : ℝ := 2 * N * (2 + 2 * N * (2 * N * (N * N + N)))
  have hK : 0 ≤ K := by positivity
  let ε₁ : ℝ := ε / (2 * (K + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have hKε : K * ε₁ ≤ ε / 2 := by
    have : (K + 1) * ε₁ = ε / 2 := by simp only [ε₁]; field_simp
    nlinarith
  obtain ⟨δ, hδ, l1⟩ := g4 Z hZ.2.1 ε₁ hε₁ bound _ hθ'
  obtain ⟨β, hβ, l2⟩ := g6 Z hZ.2.1 ε₁ hε₁ bound _ hθ'
  obtain ⟨κ₁, hκ₁, l3⟩ := g5 Z hZ.2.1 δ β hδ hβ bound _ hθ'
  let m := min κ₁ r₀
  have hm : 0 < m := lt_min hκ₁ hr₀
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  let κ := m / (8 * N)
  have hκ : 0 < κ := by positivity
  have hκN : N * κ = m / 8 := by simp only [κ]; field_simp
  let η := m / (100 * N)
  have hη : 0 < η := by positivity
  have hηN : N * η = m / 100 := by simp only [η]; field_simp
  have hη1 : η ≤ m / 100 := by nlinarith
  obtain ⟨ρ, hρ, l4⟩ := g7 Z hZ.2.1 κ hκ bound _ hθ'
  have l5 := g8 Z hZ.2.1 ε₁ ρ hε₁ hρ bound _ hθ'
  refine ⟨η, hη, ?_⟩
  have hbig : ∀ᶠ j in atTop, (N + N * N : ℝ) ≤ ε / 2 * C.x.primary.scale j :=
    ((scale_tendsto C).const_mul_atTop (half_pos hε)).eventually_ge_atTop _
  filter_upwards [l1, l2, l3, l4, l5, hbig] with j b1 b2 b3 b4 b5 hj
  have hsub : {s | s ∈ C.Protects Z ∧ ∃ (Λ : List Entry) (S' : Scene), (C.scene j s).Certified η Z Λ (C.scene j s).data ∧
      S'.Certified η Z Λ (C.scene j s).data ∧ ¬ (Plain (C.scene j s) → Plain S' → Sided (C.scene j s) S' → (C.scene j s).Few S' ε Z₁)} ⊆
      {s | s ∈ C.Protects Z ∧ ¬ LargeRims Z ε₁ δ (C.scene j s)} ∪ {s | s ∈ C.Protects Z ∧ ¬ LinesApart Z ε₁ β (C.scene j s)} ∪
      {s | s ∈ C.Protects Z ∧ ¬ NearOnLoop Z δ β κ₁ (C.scene j s)} ∪ {s | s ∈ C.Protects Z ∧ ¬ PortMesh Z κ ρ (C.scene j s)} ∪
      {s | s ∈ C.Protects Z ∧ ¬ ShortTrees Z ε₁ ρ (C.scene j s)} := by
    rintro s ⟨hs, Λ, S', h, h', hn⟩
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, hs, true_and, not_or, not_not] at hc
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
    refine hn fun p1 p2 p3 => ?_
    set S := C.scene j s with hS
    have hd : S.data = S'.data := h'.data.symm
    have e1 : S.data.1 = ν := rfl
    have e2 : S'.data.1 = ν := (congrArg Prod.fst h'.data).trans rfl
    obtain ⟨F, H⟩ := g3 S h.fit p1
    obtain ⟨F', H'⟩ := g3 S' h'.fit p2
    rw [e1] at F
    rw [e2] at F'
    have T : Twins S S' η Z N := twins_of h h' p1 p2 (F.mono hNb) (F'.mono hNb) H H' hNd fun k => by
      have := g2 S S' h.fit h'.fit hd p1 p2 p3 k
      rw [e1] at this
      exact this.mono hNa
    have hb : 2 * N * (κ + 10 * η) + 20 * η ≤ m / 4 + 2 * m / 10 + 2 * m / 10 := by nlinarith
    refine few T hN1 (R := 7 * m / 10) (r₀ := r₀) (κ₁ := κ₁) hη.le hκ.le (by positivity) hr ?_ (by linarith) ?_ c1 c3 c2 c4 c5 ?_
    · have : m ≤ r₀ := min_le_right _ _
      linarith
    · have : m ≤ κ₁ := min_le_left _ _
      linarith
    · have hP : 0 ≤ S.real.scale := by
        have : (0:ℝ) ≤ N + N * N := by positivity
        have h1 : 0 ≤ ε / 2 * C.x.primary.scale j := this.trans hj
        exact nonneg_of_mul_nonneg_right h1 (half_pos hε)
      have e3 : ((N : ℝ≥0∞) + N * N) = ENNReal.ofReal (N + N * N) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      have e4 : 2 * (N : ℝ≥0∞) * ((2 + 2 * N * (2 * N * (N * N + N))) * ENNReal.ofReal (ε₁ * S.real.scale)) = ENNReal.ofReal (K * (ε₁ * S.real.scale)) := by
        rw [ENNReal.ofReal_mul hK, ← mul_assoc]
        congr 1
        have : K = ((2 * N * (2 + 2 * N * (2 * N * (N * N + N))) : ℕ) : ℝ) := by push_cast; rfl
        rw [this, ENNReal.ofReal_natCast]; push_cast; rfl
      rw [e3, e4, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hj' : (N + N * N : ℝ) ≤ ε / 2 * S.real.scale := hj
      nlinarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h5 : θ / 5 + θ / 5 + θ / 5 + θ / 5 + θ / 5 = θ := by
    rw [show θ / 5 + θ / 5 + θ / 5 + θ / 5 + θ / 5 = θ / 5 * 5 by ring]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  rw [← h5]
  refine add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans ?_) b3)) b4)) b5
  exact add_le_add b1 b2

end CriticalFK.P2051
