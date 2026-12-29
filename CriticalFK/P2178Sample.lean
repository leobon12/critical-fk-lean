import CriticalFK.P2178Window

/-! P2178: what is used of one good sample ω (four statements, `Steps`, `Smooth`, `Plenty`, `Rings`), and what follows: the parts of the sides of a caller, of its new sides and of its whole rim are the closures of the named places (`old_part`, `new_part`, `round_part`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2178
open I01 P1548 P2153
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt)
open P1823 (Stop)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The placed closed disk of the finite caller at a. -/
def cellAt (y : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (a : S12.Address) : Set ST1.Sphere :=
  gaugePlacement .marks y ω j '' ((finiteCaller (y.primary.finite j ω) a).map (·.disk.cell)).getD ∅

/-- The slot which a child swallows is a slot of this child, at the depth which the input says; and the slots of the whole rim are those of the two sides at time 0. -/
structure Steps (g : Rule) (y : RawSurfaceData Ω) (ω : Ω) : Prop where
  eat : ∀ a s f p, nodeAt (surfaceInput y ω) a = some p → Stop y.primary ω a p 1 f s → ∀ k c i T e q k' c', Eaten (surfaceInput y ω) a s k c i T e → nodeAt (surfaceInput y ω) (kid a i) = some q →
    OnSide q (g.at k q e) k' c' → ∀ n, Goes y n c → ∃ n', Goes y n' c' ∧ ∀ᶠ j in atTop, ∃ ℓ, SlotAt y ω j a (f j) k (n j) ℓ ∧ SlotAt y ω j (kid a i) 0 k' (n' j) ℓ ∧
      (trace y ω j ℓ).Nonempty ∧ trace y ω j ℓ ⊆ cellAt y ω j (kid a i)
  turn : ∀ a p x k c, nodeAt (surfaceInput y ω) a = some p → 0 < x → x < perimOf p → OnSide p x k c → ∀ n, Goes y n x → ∃ n', Goes y n' c ∧
    ∀ᶠ j in atTop, ∃ ℓ, RimAt y ω j a (n j) ℓ ∧ SlotAt y ω j a 0 k (n' j) ℓ

/-- Close slots have close edges, on the sides at every time before the end and on the whole rim. -/
structure Smooth (y : RawSurfaceData Ω) (ω : Ω) : Prop where
  side : ∀ a p (s : ℝ≥0), ∀ f : ℕ → ℕ, nodeAt (surfaceInput y ω) a = some p → (s : ℝ≥0∞) < lifeOf p → Tendsto (fun j => (f j : ℝ) / F05.peelingTime (y.primary.scale j)) atTop (𝓝 (s : ℝ)) →
    ∀ k, Even y ω fun j => SlotAt y ω j a (f j) k
  round : ∀ a, Even y ω fun j => RimAt y ω j a

/-- Depths with a name are dense. It speaks of the input only. -/
structure Plenty (g g' : Rule) (v : SurfaceInput) : Prop where
  side : ∀ a p (s : ℝ≥0), nodeAt v a = some p → (s : ℝ≥0∞) < lifeOf p → ∀ k φ ψ, 0 ≤ φ → φ < ψ → ψ ≤ sideOf p k s → ∃ c, φ < c ∧ c < ψ ∧ Deep g v a s k c
  new : ∀ a p (s t : ℝ≥0), nodeAt v a = some p → s < t → (t : ℝ≥0∞) < lifeOf p → ∀ k E L L', Spent p k s t E L L' → ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ ≤ L' →
    ∃ c, φ < c ∧ c < ψ ∧ ∃ i e q k' c', Rises v a s t k E c i e ∧ nodeAt v (kid a i) = some q ∧ OnSide q (g'.at k q e) k' c' ∧ Deep g v (kid a i) 0 k' c'
  round : ∀ a p, nodeAt v a = some p → ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ ≤ perimOf p → ∃ x, φ < x ∧ x < ψ ∧ ∃ k c, OnSide p x k c ∧ Deep g v a 0 k c

/-- A new slot lies near the slot of the inner side of its ring which stands opposite. -/
def Opposite (g' : Rule) (y : RawSurfaceData Ω) (ω : Ω) : Prop :=
  ∀ a p (s t : ℝ≥0), ∀ h : ℕ → ℕ, nodeAt (surfaceInput y ω) a = some p → s < t → (t : ℝ≥0∞) < lifeOf p → Stop y.primary ω a p 0 h t → ∀ k E, Tendsto (sideOf p k) (𝓝[<] t) (𝓝 E) →
    ∀ c i e q k' c', Rises (surfaceInput y ω) a s t k E c i e → nodeAt (surfaceInput y ω) (kid a i) = some q → OnSide q (g'.at k q e) k' c' → ∀ n, Goes y n c → ∃ n', Goes y n' c' ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ ℓ ℓ', SlotAt y ω j a (h j) k (n j) ℓ ∧ (trace y ω j ℓ).Nonempty ∧ SlotAt y ω j (kid a i) 0 k' (n' j) ℓ' ∧ ∀ w ∈ trace y ω j ℓ, ∀ w' ∈ trace y ω j ℓ', dist w w' < ε

/-- Everything which is used of one sample. -/
structure Sound (g g' : Rule) (y : RawSurfaceData Ω) (ω : Ω) : Prop where
  fit : P1860.Fit y ω
  steps : Steps g y ω
  smooth : Smooth y ω
  plenty : Plenty g g' (surfaceInput y ω)
  opposite : Opposite g' y ω

variable {g g' : Rule} {y : RawSurfaceData Ω} {ω : Ω}

theorem slot_one {j : ℕ} {a : S12.Address} {N : ℕ} {k : Fin 2} {n ℓ ℓ' : ℕ} (h : SlotAt y ω j a N k n ℓ) (h' : SlotAt y ω j a N k n ℓ') : ℓ = ℓ' := by
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨z', h1', h2'⟩ := h'
  cases Option.some.inj (h1.symm.trans h1')
  exact (Prod.mk.inj (Option.some.inj (h2.symm.trans h2'))).1

theorem Sound.scale (S : Sound g g' y ω) : Tendsto y.primary.scale atTop atTop := S.fit.sam.fine.base.scale

theorem stop_zero (_ : P1860.Fit y ω) (a : S12.Address) (p : S12.PrimaryNode) : Stop y.primary ω a p 1 (fun _ => 0) 0 :=
  ⟨by simp, fun h => absurd (P1153.G_zero _) h⟩

/-- **A slot with a chain lies in all its cells.** -/
theorem follow (S : Sound g g' y ω) (l : List ℕ) : ∀ {a : S12.Address} {s : ℝ≥0} {f : ℕ → ℕ} {p : S12.PrimaryNode} (_ : nodeAt (surfaceInput y ω) a = some p) (_ : Stop y.primary ω a p 1 f s) {k : Fin 2} {c : ℝ} {i : ℕ}
    (_ : Falls g (surfaceInput y ω) (i :: l) a s k c) {n : ℕ → ℕ} (_ : Goes y n c),
    ∀ᶠ j in atTop, ∃ ℓ, SlotAt y ω j a (f j) k (n j) ℓ ∧ (trace y ω j ℓ).Nonempty ∧ trace y ω j ℓ ⊆ cellAt y ω j ((i :: l).foldl kid a) := by
  induction l with
  | nil =>
    rintro a s f p hp hf k c i ⟨T, e, q, k', c', h1, h2, h3, -⟩ n hn
    obtain ⟨n', -, h⟩ := S.steps.eat a s f p hp hf k c i T e q k' c' h1 h2 h3 n hn
    exact h.mono fun j ⟨ℓ, a1, a2, a3, a4⟩ => ⟨ℓ, a1, a3, a4⟩
  | cons i₁ l ih =>
    rintro a s f p hp hf k c i ⟨T, e, q, k', c', h1, h2, h3, h4⟩ n hn
    obtain ⟨n', hn', h⟩ := S.steps.eat a s f p hp hf k c i T e q k' c' h1 h2 h3 n hn
    filter_upwards [h, ih h2 (stop_zero S.fit _ q) h4 hn'] with j ⟨ℓ, a1, a2, a3, a4⟩ ⟨ℓ', b1, b2, b3⟩
    cases slot_one a2 b1
    exact ⟨ℓ, a1, a3, b3⟩

/-! ### The places are points -/

theorem foldl_length (l : List ℕ) : ∀ a : S12.Address, (l.foldl kid a).length = a.length + l.length := by
  induction l with
  | nil => intro a; rfl
  | cons i l ih =>
    intro a
    rw [List.foldl_cons, ih, List.length_cons]
    have : (kid a i).length = a.length + 1 := by unfold kid P598.below'; split_ifs with h <;> simp [h]
    omega

theorem core_cell (S : P1860.Fit y ω) (a : S12.Address) : P1587.rawCore (surfaceInput y ω) a ⊆ closure ((y.primary.limit ω).cell a) := by
  intro z hz
  rw [← P2078.cell_limit S a] at hz
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, ⟨w, hw, hd⟩, hc⟩ := ((limit_mem hz (half_pos hε)).and_eventually (S.cells a _ (half_pos hε))).exists
  obtain ⟨u, hu, hd'⟩ := hc w hw
  exact ⟨u, hu, by linarith [dist_triangle z w u]⟩

/-- Cells far down are small. -/
theorem small (S : P1860.Fit y ω) {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ a : S12.Address, N ≤ a.length → ∀ w ∈ core .marks (surfaceInput y ω) a, ∀ w' ∈ core .marks (surfaceInput y ω) a, dist w w' < ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (P2078.Φ y ω).continuous) ε hε
  obtain ⟨A, hA⟩ := S.mesh (δ / 2) (half_pos hδ)
  obtain ⟨N, hN⟩ := (A.finite_toSet.image List.length).bddAbove
  refine ⟨N + 1, fun a ha => ?_⟩
  have hn : a ∉ A := fun h => by have := hN (mem_image_of_mem _ h); omega
  rw [P2078.core_chart]
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
  refine hu ?_
  have h1 : ∀ q ∈ (y.primary.limit ω).cell a, ∀ q' ∈ closure ((y.primary.limit ω).cell a), dist q q' ≤ δ / 2 := fun q hq =>
    closure_minimal (fun q' hq' => (hA a ⟨hn, P1160.present_all S.sam.fine.good a⟩ q hq q' hq').le) (isClosed_le (continuous_const.dist continuous_id) continuous_const)
  have h2 : ∀ q ∈ closure ((y.primary.limit ω).cell a), dist q w' ≤ δ / 2 :=
    closure_minimal (fun q hq => h1 q hq w' (core_cell S a hw')) (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  linarith [h2 w (core_cell S a hw)]

/-- The finite cells come near to the core. -/
theorem cell_core (S : P1860.Fit y ω) (a : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ w ∈ cellAt y ω j a, ∃ z ∈ core .marks (surfaceInput y ω) a, dist w z < ε := by
  by_contra hn
  have hn := not_eventually.1 hn
  push Not at hn
  -- a sequence of points of the cells which stay away has a limit point in the core
  have h1 : ∀ N : ℕ, ∃ j ≥ N, ∃ w ∈ cellAt y ω j a, ∀ z ∈ core .marks (surfaceInput y ω) a, ε ≤ dist w z := fun N => by
    obtain ⟨j, hj, h⟩ := frequently_atTop.1 hn N
    exact ⟨j, hj, h⟩
  choose J hJ w hw hd using h1
  obtain ⟨z, -, φ, hφ, hz⟩ := isCompact_univ.tendsto_subseq (x := w) fun _ => mem_univ _
  have hc : z ∈ core .marks (surfaceInput y ω) a := by
    rw [← P2078.core_limit S a]
    refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun η hη => ?_
    obtain ⟨m, h2, h3⟩ := ((Metric.tendsto_nhds.1 hz η hη).and (eventually_ge_atTop k)).exists
    exact ⟨w (φ m), mem_iUnion₂.2 ⟨J (φ m), h3.trans ((hφ.id_le m).trans (hJ _)), hw _⟩, by rwa [dist_comm]⟩
  obtain ⟨m, h2⟩ := (Metric.tendsto_nhds.1 hz ε hε).exists
  exact absurd h2 (not_lt.2 (hd _ z hc))

/-- **The edges tend to the place.** -/
theorem near_loc (S : Sound g g' y ω) {a : S12.Address} {s : ℝ≥0} {f : ℕ → ℕ} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput y ω) a = some p) (hf : Stop y.primary ω a p 1 f s) {k : Fin 2} {c : ℝ}
    (hd : Deep g (surfaceInput y ω) a s k c) {z : ST1.Sphere} (hz : z ∈ Loc g (surfaceInput y ω) a s k c) {n : ℕ → ℕ} (hn : Goes y n c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ ℓ, SlotAt y ω j a (f j) k (n j) ℓ ∧ (trace y ω j ℓ).Nonempty ∧ ∀ w ∈ trace y ω j ℓ, dist w z < ε := by
  obtain ⟨N, hN⟩ := small S.fit (half_pos hε)
  obtain ⟨l, h1, h2⟩ := hd (N + 1)
  cases l with
  | nil => simp at h1
  | cons i l =>
    filter_upwards [follow S l hp hf h2 hn, cell_core S.fit ((i :: l).foldl kid a) (half_pos hε)] with j ⟨ℓ, a1, a2, a3⟩ h3
    refine ⟨ℓ, a1, a2, fun w hw => ?_⟩
    obtain ⟨u, hu, hd⟩ := h3 w (a3 hw)
    have := hN _ (by rw [foldl_length]; omega) u hu z (hz i l h2)
    linarith [dist_triangle w u z]

/-- **There is a place.** -/
theorem loc_some (S : Sound g g' y ω) {a : S12.Address} {s : ℝ≥0} {f : ℕ → ℕ} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput y ω) a = some p) (hf : Stop y.primary ω a p 1 f s) {k : Fin 2} {c : ℝ} (hc : 0 ≤ c)
    (_ : Deep g (surfaceInput y ω) a s k c) : (Loc g (surfaceInput y ω) a s k c).Nonempty := by
  have hn := goes_floor S.scale hc
  set n : ℕ → ℕ := fun j => ⌊c * y.primary.scale j⌋₊
  -- one point of each edge
  let w : ℕ → ST1.Sphere := fun j => if h : ∃ ℓ u, SlotAt y ω j a (f j) k (n j) ℓ ∧ u ∈ trace y ω j ℓ then h.choose_spec.choose else Classical.arbitrary _
  have hw : ∀ i l, Falls g (surfaceInput y ω) (i :: l) a s k c → ∀ᶠ j in atTop, w j ∈ cellAt y ω j ((i :: l).foldl kid a) := fun i l hl => by
    filter_upwards [follow S l hp hf hl hn] with j ⟨ℓ, a1, ⟨u, hu⟩, a3⟩
    have h : ∃ ℓ u, SlotAt y ω j a (f j) k (n j) ℓ ∧ u ∈ trace y ω j ℓ := ⟨ℓ, u, a1, hu⟩
    have e : w j = h.choose_spec.choose := dite_eq_left h
    rw [e]
    have := h.choose_spec.choose_spec
    exact a3 (slot_one a1 this.1 ▸ this.2)
  obtain ⟨z, -, φ, hφ, hz⟩ := isCompact_univ.tendsto_subseq (x := w) fun _ => mem_univ _
  refine ⟨z, fun i l hl => ?_⟩
  rw [← P2078.core_limit S.fit]
  refine mem_iInter.2 fun m => Metric.mem_closure_iff.2 fun η hη => ?_
  obtain ⟨r, h2, h3, h4⟩ := ((Metric.tendsto_nhds.1 hz η hη).and ((eventually_ge_atTop m).and (hφ.tendsto_atTop.eventually (hw i l hl)))).exists
  exact ⟨w (φ r), mem_iUnion₂.2 ⟨φ r, h3.trans (hφ.id_le r), h4⟩, by rwa [dist_comm]⟩

/-! ### Parts of interfaces -/

/-- The old side of a at the time s, down to a depth L. -/
theorem old_part (S : Sound g g' y ω) {a : S12.Address} {s : ℝ≥0} {f : ℕ → ℕ} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput y ω) a = some p) (hs : (s : ℝ≥0∞) < lifeOf p) (hf : Stop y.primary ω a p 1 f s) {k : Fin 2}
    {F : ℕ → List (ℕ × ℕ)} {L : ℝ} (hF : Shown y F (fun j => SlotAt y ω j a (f j) k) L) (hL : L ≤ sideOf p k s) {φ ψ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ < L) :
    Show y ω F φ ψ = closure {z | ∃ c, φ < c ∧ c < ψ ∧ Deep g (surfaceInput y ω) a s k c ∧ z ∈ Loc g (surfaceInput y ω) a s k c} := by
  refine part_eq S.scale hF (S.smooth.side a p s f hp hs hf.1 k) (P := fun c => {z | Deep g (surfaceInput y ω) a s k c ∧ z ∈ Loc g (surfaceInput y ω) a s k c}) ⟨fun u w a1 a2 a3 => ?_, fun c _ _ z hz n hn ε hε => ?_⟩ h0 h1 h2
  · obtain ⟨c, c1, c2, c3⟩ := S.plenty.side a p s hp hs k u w a1 a2 (a3.trans hL)
    obtain ⟨z, hz⟩ := loc_some S hp hf (a1.trans c1.le) c3
    exact ⟨c, ⟨z, c3, hz⟩, c1, c2⟩
  · exact near_loc S hp hf hz.1 hz.2 hn hε

/-- The depth on a side is not negative. -/
theorem on_pos {p : S12.PrimaryNode} {x c : ℝ} {k : Fin 2} (hp : 0 ≤ perimOf p) (h : OnSide p x k c) : 0 ≤ c := by
  obtain ⟨h0, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := h
  · exact h0.le
  · have := mul_le_mul_of_nonneg_right (Int.fract_lt_one (x / perimOf p - sourceOf p)).le hp
    linarith

/-- The new side of a at the end of [s,t). -/
theorem new_part (S : Sound g g' y ω) {a : S12.Address} {s t : ℝ≥0} {h : ℕ → ℕ} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput y ω) a = some p) (hst : s < t) (ht : (t : ℝ≥0∞) < lifeOf p) (hf : Stop y.primary ω a p 0 h t) {k : Fin 2}
    {F : ℕ → List (ℕ × ℕ)} {E L L' : ℝ} (hE : Spent p k s t E L L') (hF : Shown y F (fun j => SlotAt y ω j a (h j) k) L') {φ ψ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ < L') :
    Show y ω F φ ψ = closure {z | ∃ c, φ < c ∧ c < ψ ∧ Fresh g g' (surfaceInput y ω) a s t k E c z} := by
  refine part_eq S.scale hF (S.smooth.side a p t h hp ht hf.1 k) (P := fun c => {z | Fresh g g' (surfaceInput y ω) a s t k E c z}) ⟨fun u w a1 a2 a3 => ?_, fun c _ _ z hz n hn ε hε => ?_⟩ h0 h1 h2
  · obtain ⟨c, c1, c2, i, e, q, k', c', c3, c4, c5, c6⟩ := S.plenty.new a p s t hp hst ht k E L L' hE u w a1 a2 a3
    have hq : 0 ≤ perimOf q := by
      obtain ⟨_, q', _, _, b1, b2, _⟩ := id c3
      cases Option.some.inj (c4.symm.trans b1)
      obtain ⟨_, c₀, _, d1, d2, _⟩ := b2
      cases Option.some.inj (c4.symm.trans d1)
      exact d2.le
    obtain ⟨z, hz⟩ := loc_some S c4 (stop_zero S.fit _ q) (on_pos hq c5) c6
    exact ⟨c, ⟨z, i, e, q, k', c', c3, c4, c5, c6, hz⟩, c1, c2⟩
  · obtain ⟨i, e, q, k', c', c3, c4, c5, c6, hz⟩ := hz
    obtain ⟨n', hn', H⟩ := S.opposite a p s t h hp hst ht hf k E hE.1 c i e q k' c' c3 c4 c5 n hn
    filter_upwards [H _ (half_pos hε), near_loc S c4 (stop_zero S.fit _ q) c6 hz hn' (half_pos hε)] with j ⟨ℓ, ℓ', a1, a2, a3, a4⟩ ⟨ℓ₁, b1, ⟨u, hu⟩, b3⟩
    cases slot_one a3 b1
    exact ⟨ℓ, a1, a2, fun w hw => by linarith [a4 w hw u hu, b3 u hu, dist_triangle w u z]⟩

/-- The whole rim of a, from its root. -/
theorem round_part (S : Sound g g' y ω) {a : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput y ω) a = some p) {F : ℕ → List (ℕ × ℕ)}
    (hF : Shown y F (fun j => RimAt y ω j a) (perimOf p)) {φ ψ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ < perimOf p) :
    Show y ω F φ ψ = closure {z | ∃ x, φ < x ∧ x < ψ ∧ Named g (surfaceInput y ω) a x z} := by
  have hpos : 0 ≤ perimOf p := (h0.trans h1.le).trans h2.le
  refine part_eq S.scale hF (S.smooth.round a) (P := fun x => {z | Named g (surfaceInput y ω) a x z}) ⟨fun u w a1 a2 a3 => ?_, fun x x0 x1 z hz n hn ε hε => ?_⟩ h0 h1 h2
  · obtain ⟨x, c1, c2, k, c, c3, c4⟩ := S.plenty.round a p hp u w a1 a2 a3
    obtain ⟨z, hz⟩ := loc_some S hp (stop_zero S.fit _ p) (on_pos hpos c3) c4
    exact ⟨x, ⟨z, p, k, c, hp, c3, c4, hz⟩, c1, c2⟩
  · obtain ⟨p', k, c, c1, c2, c3, hz⟩ := hz
    cases Option.some.inj (hp.symm.trans c1)
    obtain ⟨n', hn', H⟩ := S.steps.turn a p x k c hp x0 x1 c2 n hn
    filter_upwards [H, near_loc S hp (stop_zero S.fit _ p) c3 hz hn' hε] with j ⟨ℓ, a1, a2⟩ ⟨ℓ₁, b1, b2, b3⟩
    cases slot_one a2 b1
    exact ⟨ℓ, a1, b2, b3⟩

end CriticalFK.P2178
