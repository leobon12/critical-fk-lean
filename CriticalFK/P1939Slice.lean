import CriticalFK.P1939Rim
import CriticalFK.P1939Pair

/-! P1939 (`P1885.Gap8`): a slice of the rim of a fresh caller between two cuts, read forwards or backwards. The second label is an end only if the slice starts at the end of the rim, the last but
one only if it goes to the other end (`arc_use`). So the lemma holds for the two sides of a slice of the central ring (`central_case`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1939
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P1338 P1680 P1885 P1935
open P1649 (On IsA IsT Bd Rim Alive)
open P1884 (Smp Op)
open P1801 (Work prts IsEnd)
open P866 (rim)
open P873 (child)
open P865 (firstAt firstAt_eq isRing Under Occurs)
open P1514 (lastAt lastAt_eq Named birthStep)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n b : S12.Address} {i u : ℕ} {r : MosaicRequest}

/-- Rim places, read forwards or backwards. -/
def turn (B : List ℕ) (f : Bool) (r : ℕ) : ℕ := if f then r else (B.length - r) % B.length

theorem rim_of {x : PalmSample} {q y : ℕ} (hd : ∃ d, mosaicCaller x n = some d) (h : (rim x n)[q]? = some y) : Rim x n q y := by
  obtain ⟨d, hd⟩ := hd
  exact ⟨d, hd, by rwa [P1804.rim_eq hd] at h⟩

theorem len_rim {x : PalmSample} (hd : ∃ d, mosaicCaller x n = some d) : rimLen x n = (rim x n).length := by
  obtain ⟨d, hd⟩ := hd
  simp [P965.rimLen, hd, P1804.rim_eq hd]

/-- **The ends of a slice of the rim of a fresh caller.** -/
theorem arc_use (Z : Site p ω m c) (hn : Here p ω n) (hfr : Fresh p ω n) (hu : Under n b) {o h : ℕ → ℕ}
    (Eo : Edge p ω c.key.requests m n fun j => o j) (Eh : Edge p ω c.key.requests m n fun j => h j) (f : Bool) :
    ∀ᶠ j in atTop, ∀ S, S = (arc (rim (p.finite j ω) n) (turn (rim (p.finite j ω) n) f) (o j) (h j)).zipIdx → h j ≤ (rim (p.finite j ω) n).length → o j + 3 ≤ h j →
      ∀ y, CEnd c (p.finite j ω) (p.scale j) m b y → ((y, 1) ∈ S → Ty c (p.finite j ω) (p.scale j) m y (!f)) ∧ ((y, h j - o j - 1 - 1) ∈ S → Ty c (p.finite j ω) (p.scale j) m y f) := by
  have G := Z.good
  cases f with
  | true =>
    filter_upwards [edge_use Z hn hfr hu Eo 1, edge_use Z hn hfr hu Eh (-2), hn] with j k1 k2 hd S hS h1 h2 y hy
    have hN := len_rim hd
    have get : ∀ {d}, (y, d) ∈ S → o j + d < h j ∧ Rim (p.finite j ω) n (o j + d) y := fun h3 => by
      rw [hS] at h3
      obtain ⟨h4, h5⟩ := P1804.arc_entry h3 (fun r _ h => by simp only [turn, ite_true]; omega)
      exact ⟨h4, rim_of hd (by simpa [turn] using h5)⟩
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · obtain ⟨h4, h5⟩ := get h3
      rcases k1 y _ hy h5 (by push_cast; rfl) with ⟨-, h6⟩ | ⟨h6, -⟩
      · exact h6
      · omega
    · obtain ⟨h4, h5⟩ := get h3
      rcases k2 y _ hy h5 (by omega) with ⟨h6, -⟩ | ⟨-, h6⟩
      · omega
      · exact h6
  | false =>
    filter_upwards [edge_use Z hn hfr hu (Eo.flip G hn) (-1), edge_use Z hn hfr hu (Eh.flip G hn) 2, hn] with j k1 k2 hd S hS h1 h2 y hy
    have hN := len_rim hd
    have get : ∀ {d}, (y, d) ∈ S → 1 ≤ d → o j + d < h j ∧ Rim (p.finite j ω) n ((rim (p.finite j ω) n).length - (o j + d)) y := fun h3 hd1 => by
      rw [hS] at h3
      obtain ⟨h4, h5⟩ := P1804.arc_entry h3 (fun r _ h => by simp only [turn, Bool.false_eq_true, ite_false]; exact Nat.mod_lt _ (by omega))
      simp only [turn, Bool.false_eq_true, ite_false] at h5
      rw [Nat.mod_eq_of_lt (by omega)] at h5
      exact ⟨h4, rim_of hd h5⟩
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · obtain ⟨h4, h5⟩ := get h3 le_rfl
      rcases k1 y _ hy h5 (by omega) with ⟨h6, -⟩ | ⟨-, h6⟩
      · omega
      · exact h6
    · obtain ⟨h4, h5⟩ := get h3 (by omega)
      rcases k2 y _ hy h5 (by omega) with ⟨-, h6⟩ | ⟨h6, -⟩
      · exact h6
      · omega

/-- Two cuts at different parts of the rim are far from each other. -/
theorem cut_far {h : ℕ} (G : Good p ω h m) {l θ θ' : ℝ} (hl : 0 < l) {o q : ℕ → ℕ} (C : InCut p ω h m n l (fun j => o j) θ) (C' : InCut p ω h m n l (fun j => q j) θ') (hθ : θ < θ') (N : ℕ) :
    ∀ᶠ j in atTop, o j + N ≤ q j := by
  have h1 := tendsto_intCast_atTop_iff.1 (top_of G.line.ready.base.scale (y := fun j => (q j : ℤ) - o j) (c := l * θ' - l * θ) (by nlinarith)
    ((C'.lim.sub C.lim).congr fun j => by push_cast; ring))
  exact (h1.eventually_ge_atTop (N : ℤ)).mono fun j hj => by omega

/-- For all ends of all consumers. -/
theorem ends_ev {Q : S12.Address → ℕ → ℕ → Prop} (H : ∀ b, ∀ᶠ j in atTop, ∀ y, CEnd c (p.finite j ω) (p.scale j) m b y → Q b j y) :
    ∀ᶠ j in atTop, ∀ b y, CEnd c (p.finite j ω) (p.scale j) m b y → Q b j y := by
  have h := all_reqs (c := c) (Q := fun _ r j => ∀ y, CEnd c (p.finite j ω) (p.scale j) m r.address y → Q r.address j y) fun i r _ => H _
  filter_upwards [h] with j hj b y hy
  obtain ⟨i, r, k, l, h1, rfl, h2⟩ := id hy
  exact hj i r h1 y hy

theorem cend_occ (Z : Site p ω m c) : ∀ᶠ j in atTop, ∀ b y, CEnd c (p.finite j ω) (p.scale j) m b y →
    Occurs (P865.reqs c) b ∧ Liv c (p.finite j ω) (p.scale j) m b y := by
  refine ends_ev fun b => ?_
  by_cases hB : Occurs (P865.reqs c) b
  · filter_upwards [alive_ev Z hB, Z.real, place_ev Z] with j h1 h2 h3 y hy
    exact ⟨hB, plc_liv h1 (h3 h2 _ _ hy)⟩
  · filter_upwards [Z.real, place_ev Z] with j h2 h3 y hy
    exact (hB (plc_occ (h3 h2 _ _ hy))).elim

/-- The callers which have a slot of a root rim are below this root. -/
theorem under_of_root (Z : Site p ω m c) {ρ ρ' : S12.Address} (h : (ρ = [] ∧ ρ' = [0]) ∨ (ρ = [0] ∧ ρ' = [])) : ∀ᶠ j in atTop, ∀ b y, CEnd c (p.finite j ω) (p.scale j) m b y →
    y ∈ rim (p.finite j ω) ρ → Under ρ b := by
  filter_upwards [cend_occ Z, Z.real] with j h1 h2 b y hy hr
  obtain ⟨hB, hL⟩ := h1 b y hy
  obtain ⟨⟨d, hd⟩, hl⟩ := P1933.liv_lies Z.steady (Z.smp h2) hL
  have h3 : Under ρ b ∨ Under ρ' b := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact P865.under_root b
    · exact (P865.under_root b).symm
  refine h3.resolve_right fun h4 => P1933.lies_disj (P1933.rim_caller (x := (Z.smp h2).x) hr).2 (P1933.lies_up h4 hd hl) ?_
  have h5 := P1804.roots_disjoint hd
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h5, h5.symm]

/-- What is to be shown. -/
def Goal8 (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) (s : BoundaryPort) (j : ℕ) : Prop :=
  Pair c (p.finite j ω) (p.scale j) m s (SEnd c (p.finite j ω) (p.scale j) m) (IsEnd c (p.finite j ω) (p.scale j) m) ∧
  Pair c (p.finite j ω) (p.scale j) m s (IsEnd c (p.finite j ω) (p.scale j) m) (SEnd c (p.finite j ω) (p.scale j) m)

/-- **A slice on the rim of a root.** -/
theorem root_case (Z : Site p ω m c) {ρ ρ' : S12.Address} (hρ : (ρ = [] ∧ ρ' = [0]) ∨ (ρ = [0] ∧ ρ' = [])) (hn : Here p ω ρ) (hfr : Fresh p ω ρ) {k : ℕ} (hs : (i, true, k) ∈ prts c)
    {l θ θ' : ℝ} (hl : 0 < l) (hlim : Tendsto (fun j => (rimLen (p.finite j ω) ρ : ℝ) / p.scale j) atTop (𝓝 l)) {o h : ℕ → ℕ}
    (C : InCut p ω c.key.requests m ρ l (fun j => o j) θ) (C' : InCut p ω c.key.requests m ρ l (fun j => h j) θ') (hθ : θ < θ')
    (H : ∀ᶠ j in atTop, h j ≤ (rim (p.finite j ω) ρ).length ∧
      chartInterface (p.finite j ω) (p.scale j) c.key.requests m (i, true, k) = (arc (rim (p.finite j ω) ρ) (turn (rim (p.finite j ω) ρ) (decide (k = 0))) (o j) (h j)).zipIdx) :
    ∀ᶠ j in atTop, Goal8 p ω m c (i, true, k) j := by
  have G := Z.good
  have E := ends_ev (c := c) (m := m) (p := p) (ω := ω) (Q := fun b j y => ∀ S, S = (arc (rim (p.finite j ω) ρ) (turn (rim (p.finite j ω) ρ) (decide (k = 0))) (o j) (h j)).zipIdx → h j ≤ (rim (p.finite j ω) ρ).length →
      o j + 3 ≤ h j → Under ρ b → ((y, 1) ∈ S → Ty c (p.finite j ω) (p.scale j) m y (!decide (k = 0))) ∧
        ((y, h j - o j - 1 - 1) ∈ S → Ty c (p.finite j ω) (p.scale j) m y (decide (k = 0)))) fun b => by
    by_cases hu : Under ρ b
    · exact (arc_use Z hn hfr hu (edge_of G hl hlim C) (edge_of G hl hlim C') (decide (k = 0))).mono fun j hj y hy S h1 h2 h3 _ => hj S h1 h2 h3 y hy
    · exact .of_forall fun j y _ S _ _ _ h => (hu h).elim
  filter_upwards [H, E, cut_far G hl C C' hθ 3, Z.real, under_of_root Z hρ] with j ⟨h1, h2⟩ h3 h4 hr h5
  let A := Z.smp hr
  have hI : A.I (i, true, k) = _ := h2
  have mem : ∀ {y d}, (y, d) ∈ A.I (i, true, k) → y ∈ rim (p.finite j ω) ρ := fun hy => by
    rw [hI] at hy
    obtain ⟨-, h7⟩ := P1804.arc_entry hy (fun r _ h => by unfold turn; split_ifs <;> [omega; exact Nat.mod_lt _ (by omega)])
    exact List.mem_of_getElem? h7
  have hlen : (arc (rim (p.finite j ω) ρ) (turn (rim (p.finite j ω) ρ) (decide (k = 0))) (o j) (h j)).length = h j - o j := by simp [arc]
  have S : Span A (i, true, k) 0 (h j - o j - 1) := fun d => by
    have := zip_span hI (by omega) d
    rwa [hlen] at this
  refine pair_of Z.normal Z.joint S hs rfl (by omega) (fun y b hy hb => ?_) (fun y b hy hb => ?_)
  · exact (h3 b y hb _ hI h1 h4 (h5 b y hb (mem hy))).1 hy
  · exact (h3 b y hb _ hI h1 h4 (h5 b y hb (mem hy))).2 hy

end CriticalFK.P1939
#print axioms CriticalFK.P1939.root_case
