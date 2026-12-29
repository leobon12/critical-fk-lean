import CriticalFK.P2203Ring
import CriticalFK.P2203Side
import CriticalFK.P2200Pass
import CriticalFK.P2201Ring
import CriticalFK.P1684Use

/-! P2203, part 4: **what is used of one interface** (`Stands`): its labels are on the rim of what is left of one caller a, it runs along the sides of rings which are open to `roof a`, it has a length, and no interval of taken positions reaches beyond this length.
`sweep_stands`, `rest_stands`, `ring_stands`, `central_stands`; interfaces without length have no interval of taken positions (`Dead`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2203
open I01 S08 S03 P1514 P1548 P2153 P2179 P2253
open P965 (innerBefore)
open P865 (isRing)
open P2036 (nd)
open P598 (kid)
open P1995 (TreeName Picks)
open P1481 (FaceLike)
open P2177 (Site)

/-! ### Lists of positions -/

/-- An interval of taken positions ends before L. -/
def Cap (P : ℕ → ℝ) (F : ℕ → List (ℕ × ℕ)) (L : ℝ) : Prop := ∀ α β, 0 ≤ α → α < β → P2025.Covers P F α β → β ≤ L
/-- No interval of positions is taken. -/
def Dead (P : ℕ → ℝ) (F : ℕ → List (ℕ × ℕ)) : Prop := ∀ α β, 0 ≤ α → α < β → ¬ P2025.Covers P F α β

variable {P : ℕ → ℝ} {F : ℕ → List (ℕ × ℕ)} {L : ℝ}

theorem cap_of (hP : Tendsto P atTop atTop) {M : ℕ → ℕ} (hM : Tendsto (fun j => (M j : ℝ) / P j) atTop (𝓝 L)) (h : ∀ᶠ j in atTop, ∀ a ∈ F j, a.2 ≤ M j) : Cap P F L := by
  intro α β h0 h1 hc
  by_contra hn
  have hm : max α L < β := max_lt h1 (not_le.1 hn)
  have m1 := le_max_left α L
  have m2 := le_max_right α L
  set μ := max α L
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := ((hc (μ + (β - μ) / 3) (μ + 2 * (β - μ) / 3) (by linarith) (by linarith) (by linarith)).and (h.and ((hM.eventually_lt_const (show L < μ + (β - μ) / 3 by linarith)).and
    ((hP.eventually_gt_atTop 0).and (hP.eventually_ge_atTop (3 / (β - μ))))))).exists
  have hp : 0 ≤ (μ + (β - μ) / 3) * P j := mul_nonneg (by linarith) j4.le
  have k1 := Nat.le_ceil ((μ + (β - μ) / 3) * P j)
  have k2 := Nat.ceil_lt_add_one hp
  rw [div_le_iff₀ (by linarith)] at j5
  obtain ⟨a, a1, a2⟩ := j1 ⌈(μ + (β - μ) / 3) * P j⌉₊ k1 (by nlinarith)
  have k3 := j2 a a1
  rw [a2] at k3
  rw [div_lt_iff₀ j4] at j3
  have k4 : (⌈(μ + (β - μ) / 3) * P j⌉₊ : ℝ) ≤ M j := by exact_mod_cast k3
  linarith

/-- All positions are 0: nothing is taken. -/
theorem dead_zero (hP : Tendsto P atTop atTop) (h : ∀ᶠ j in atTop, ∀ a ∈ F j, a.2 = 0) : Dead P F := fun α β h0 h1 hc =>
  absurd (cap_of (M := fun _ => 0) hP (by simp) (h.mono fun j hj a ha => (hj a ha).le) α β h0 h1 hc) (not_le.2 (h0.trans_lt h1))

/-- An interval of taken positions is not longer than the interface. -/
theorem long_of (hP : Tendsto P atTop atTop) (hL : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L)) {α β : ℝ} (h0 : 0 ≤ α) (h1 : α < β) (hc : P2025.Covers P F α β) : β - α ≤ L := by
  by_contra hn
  have hn := not_le.1 hn
  obtain ⟨d, d0, d1⟩ : ∃ d : ℝ, 0 < d ∧ 4 * d < β - α ∧ L + 4 * d < β - α := by
    obtain ⟨d, h2, h3⟩ := exists_between (show 0 < min (β - α) (β - α - L) / 4 by have := lt_min (sub_pos.2 h1) (sub_pos.2 hn); linarith)
    have := min_le_left (β - α) (β - α - L)
    have := min_le_right (β - α) (β - α - L)
    exact ⟨d, h2, by linarith, by linarith⟩
  obtain ⟨j, k1, k2, k3, k4⟩ := ((hc (α + d) (β - d) (by linarith) (by linarith) (by linarith)).and ((hL.eventually_lt_const (show L < L + d by linarith)).and ((hP.eventually_gt_atTop 0).and (hP.eventually_ge_atTop (1 / d))))).exists
  rw [div_lt_iff₀ k3] at k2
  rw [div_le_iff₀ d0] at k4
  have sub : Finset.Icc ⌈(α + d) * P j⌉₊ ⌊(β - d) * P j⌋₊ ⊆ ((F j).map Prod.snd).toFinset := by
    intro n hn
    obtain ⟨m1, m2⟩ := Finset.mem_Icc.1 hn
    have hup : 0 < (α + d) * P j := mul_pos (by linarith) k3
    rw [List.mem_toFinset, List.mem_map]
    exact k1 n (Nat.ceil_le.1 m1) ((Nat.le_floor_iff (mul_nonneg (by linarith) k3.le)).1 m2)
  have card := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Nat.card_Icc, List.length_map] at card
  have card' : (⌊(β - d) * P j⌋₊ : ℝ) + 1 ≤ (F j).length + ⌈(α + d) * P j⌉₊ := by exact_mod_cast (by omega : ⌊(β - d) * P j⌋₊ + 1 ≤ (F j).length + ⌈(α + d) * P j⌉₊)
  have f1 := Nat.lt_floor_add_one ((β - d) * P j)
  have f2 := Nat.ceil_lt_add_one (show 0 ≤ (α + d) * P j from mul_nonneg (by linarith) k3.le)
  have f3 : (L + 4 * d) * P j < (β - α) * P j := mul_lt_mul_of_pos_right d1.2 k3
  nlinarith

theorem dead_quiet (hP : Tendsto P atTop atTop) (hL : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 0)) : Dead P F := fun _ _ h0 h1 hc =>
  absurd (long_of hP hL h0 h1 hc) (not_le.2 (sub_pos.2 h1))

/-- If the positions up to l are taken and no more, l is at most the length. -/
theorem cap_long (hP : Tendsto P atTop atTop) (hL : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L)) {l : ℝ} (h : ∀ α β, 0 ≤ α → α < β → (P2025.Covers P F α β ↔ β ≤ l)) : Cap P F L := by
  intro α β h0 h1 hc
  have h2 := (h α β h0 h1).1 hc
  have h3 : 0 < l := (h0.trans_lt h1).trans_le h2
  have := long_of hP hL le_rfl h3 ((h 0 l le_rfl h3).2 le_rfl)
  linarith

theorem snd_lt {l : List ℕ} {a : ℕ × ℕ} (h : a ∈ l.zipIdx) : a.2 ≤ l.zipIdx.length := by
  have := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h)).1
  rw [List.length_zipIdx]; exact this.le

/-! ### One interface -/

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {c : FiniteChartCode}

structure Stands (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (a : S12.Address) : Prop where
  on : ∀ᶠ j in atTop, ∀ e ∈ b.face y q j, On (y.primary.finite j b.ω) a e.1
  runs : Runs y b q (roof (surfaceInput y b.ω) a)
  reach : ∃ L, b.Reach y q L ∧ Cap y.primary.scale (b.face y q) L

/-- One good sample, and a chart which holds from some size on. -/
structure Ctx (y : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) (c : FiniteChartCode) : Prop where
  site : Site y ω u
  calm : P2250.Calm y ω
  typ : ∀ A, P1644.NodeTyp (P1160.val (y.primary.limit ω) A)
  real : ∀ᶠ j in atTop, c.Realized (y.primary.finite j ω) (y.primary.scale j) u

theorem Ctx.legal (C : Ctx y ω u c) : P1311.Legal y.primary ω u c.key.requests := C.real.mono fun _ hj => hj.1.2.1
theorem Ctx.sep (C : Ctx y ω u c) : ∀ᶠ j in atTop, (finiteMosaicPieces (y.primary.finite j ω) (y.primary.scale j) c.key.requests u).Pairwise MosaicPiece.Separate := C.real.mono fun _ hj => hj.1.2.2.1
theorem Ctx.scale (C : Ctx y ω u c) : Tendsto y.primary.scale atTop atTop := C.site.mark.base.scale

theorem Ctx.name (C : Ctx y ω u c) {i : ℕ} {q : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some q) : ∃ a, TreeName (surfaceInput y ω) q.address a := by
  obtain ⟨a,-,h⟩ := (P2066.request_names C.site.fit C.legal hi).1 q.address.length
  rw [List.take_length] at h
  exact ⟨a,h⟩

/-! ### Labels -/

section finite
variable {x : PalmSample} {a A : S12.Address} {v k m : ℕ}

theorem state_valid (N : Nice x 0 a) {i : ℕ} {z} (hz : requestState x a i = some z) : z.Valid := by
  obtain ⟨n, c, h1, h2, h0, -⟩ := N
  rw [← P873.state_same (names h1 h2)] at hz
  exact P1647.valid_state h1 h0 hz

theorem fresh_on (N : Nice x 0 a) {i : ℕ} {z} (hz : requestState x a i = some z) {E : List ℕ} (h : (v, m) ∈ ((z.freshSides E)[k]?).getD []) : On x a v :=
  ⟨i, z, hz, P1684.side_mem (state_valid N hz) (P1684.fresh_get h).2.1⟩

theorem rim_mem (N : Nice x 0 a) {d} (h : finiteCaller x a = some d) (hv : v ∈ d.disk.boundary) : On x a v := by
  obtain ⟨z, h1, h2⟩ := rim_on N h
  exact ⟨0, z, h1, h2 ▸ hv⟩

/-- Labels of inner bases are slots of the disk inside. -/
theorem inner_label {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {rev : Bool} {K l : ℕ} {f : ℕ → ℕ} {C : List ℕ} (H : P1646.Ring r rev K l f fun s => C[(l - s) % l]?.getD 0) (hC : C.length = l) (h0 : 0 < K) {lo hi : ℕ} (h2 : hi ≤ K)
    (h : (v, m) ∈ r.interface lo hi false) : v ∈ C := by
  have h3 := List.mem_map_of_mem (f := Prod.fst) h
  rw [H.inner lo hi] at h3
  have hl : innerBefore r hi ≤ l := (P1648.inner_mono r h2).trans (H.before_all h0).le
  have key : ∀ s, 0 < l → C[(l - s) % l]?.getD 0 ∈ C := fun s hs => by
    have : (l - s) % l < C.length := by rw [hC]; exact Nat.mod_lt _ hs
    rw [List.getElem?_eq_getElem this, Option.getD_some]
    exact List.getElem_mem this
  split_ifs at h3 <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h3 <;> rw [List.mem_range'_1] at hs <;> exact key s (by omega)

end finite
end CriticalFK.P2203
