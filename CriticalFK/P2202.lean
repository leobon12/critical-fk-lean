import CriticalFK.P2202Lists
import CriticalFK.P2202Sample
import CriticalFK.P2025Plan
import CriticalFK.K19

/-! P2202: **`P2025.Gap4`**, the interfaces consumed by the terminals of twin blocks convert, if the rims of the entries convert. Terminal number ι of the block of x and of the block of y are pieces with one number in the blocks
(`terminals_twin`); the mode of the entry says in both whether the disk is untouched (`TwinNames`); the sides of the frames are parts of the rims (`left_part`, `right_part`), and their lengths convert (`TwinTrees`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2202
open I01 S08 P656 P701 P1622 P1624 P1998 P2025

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {o : Ω} {o' : Ω'} {t : ℝ} {z a : ℂ} {F G F' G' : ℕ → List (ℕ × ℕ)}

theorem Covers.congr {P : ℕ → ℝ} {α β : ℝ} (h : ∀ᶠ j in atTop, F j = G j) (hC : Covers P F α β) : Covers P G α β := fun α' β' a1 a2 a3 => by
  filter_upwards [h, hC α' β' a1 a2 a3] with j e h' using e ▸ h'

theorem trace_congr {α β : ℝ} (h : ∀ᶠ j in atTop, F j = G j) : trace x o F α β = trace x o G α β :=
  Subset.antisymm (iInter_mono fun _ => upper_mono (h.mono fun j e => by rw [e])) (iInter_mono fun _ => upper_mono (h.mono fun j e => by rw [e]))

/-- Only late sizes count. -/
theorem Converts.congr (h : ∀ᶠ j in atTop, F j = G j) (h' : ∀ᶠ j in atTop, F' j = G' j) (hG : Converts x y t z a o o' G G') : Converts x y t z a o o' F F' := by
  have i := h.mono fun _ e => e.symm
  have i' := h'.mono fun _ e => e.symm
  intro α β h0 h1
  obtain ⟨k1, k2⟩ := hG α β h0 h1
  refine ⟨⟨fun q => Covers.congr i' (k1.1 (Covers.congr h q)), fun q => Covers.congr i (k1.2 (Covers.congr h' q))⟩, fun q α' β' a1 a2 a3 => ?_⟩
  rw [trace_congr h, trace_congr h']
  exact k2 (Covers.congr h q) α' β' a1 a2 a3

/-- Empty interfaces. -/
theorem converts_nil (ht : 0 < t) (hP : Tendsto x.primary.scale atTop atTop) (hP' : Tendsto y.primary.scale atTop atTop) (h : ∀ᶠ j in atTop, F j = []) (h' : ∀ᶠ j in atTop, F' j = []) : Converts x y t z a o o' F F' := by
  have no : ∀ {P : ℕ → ℝ} {F : ℕ → List (ℕ × ℕ)} {α β : ℝ}, Tendsto P atTop atTop → (∀ᶠ j in atTop, F j = []) → 0 ≤ α → α < β → ¬ Covers P F α β := by
    intro P F α β hP h h0 h1 hC
    obtain ⟨α', b1, b2⟩ := exists_between h1
    obtain ⟨β', b3, b4⟩ := exists_between b2
    obtain ⟨j, d1, ⟨m, d2, d3⟩, d4⟩ := ((hC α' β' b1 b3.le b4).and ((window_int hP (h0.trans b1.le) b3).and h)).exists
    obtain ⟨b, e1, -⟩ := d1 m d2 d3
    rw [d4] at e1; cases e1
  intro α β h0 h1
  have n1 := no hP h h0 h1
  have n2 := no hP' h' (show 0 ≤ α / t by positivity) (show α / t < β / t by gcongr)
  exact ⟨⟨fun q => absurd q n1, fun q => absurd q n2⟩, fun q => absurd q n1⟩

/-- **Both sides of the frames.** -/
theorem sides_convert {f f' : ℕ → SlotFrame} {l r : ℝ} (ht : 0 < t) (hP : Tendsto x.primary.scale atTop atTop) (hP' : Tendsto y.primary.scale atTop atTop) (hG : Converts x y t z a o o' G G')
    (g : ∀ᶠ j in atTop, G j = (frameRim (f j)).zipIdx) (g' : ∀ᶠ j in atTop, G' j = (frameRim (f' j)).zipIdx)
    (hl : Tendsto (fun j => ((f j).left.length : ℝ) / x.primary.scale j) atTop (𝓝 l)) (hl' : Tendsto (fun j => ((f' j).left.length : ℝ) / y.primary.scale j) atTop (𝓝 (l / t)))
    (hr : Tendsto (fun j => ((f j).right.length : ℝ) / x.primary.scale j) atTop (𝓝 r)) (hr' : Tendsto (fun j => ((f' j).right.length : ℝ) / y.primary.scale j) atTop (𝓝 (r / t))) :
    ((∀ᶠ j in atTop, F j = ((f j).active :: (f j).left.reverse ++ [(f j).target]).zipIdx) → (∀ᶠ j in atTop, F' j = ((f' j).active :: (f' j).left.reverse ++ [(f' j).target]).zipIdx) → Converts x y t z a o o' F F') ∧
    ((∀ᶠ j in atTop, F j = sideLabels (f j) .right) → (∀ᶠ j in atTop, F' j = sideLabels (f' j) .right) → Converts x y t z a o o' F F') := by
  constructor
  · intro h h'
    refine part_converts (rev := false) (v := 0) ht hP hP' hG (left_part hP g h hl) (left_part hP' g' h' hl') (by simp) (by simp) (by simp [P2025.lower]) hl hl' ?_ ?_
    · filter_upwards [h] with j e b hb using (left_mem.1 (e ▸ hb)).2
    · filter_upwards [h'] with j e b hb using (left_mem.1 (e ▸ hb)).2
  · intro h h'
    have whole : ∀ {P : ℕ → ℝ} {f : ℕ → SlotFrame} {l r : ℝ}, Tendsto P atTop atTop → Tendsto (fun j => ((f j).left.length : ℝ) / P j) atTop (𝓝 l) → Tendsto (fun j => ((f j).right.length : ℝ) / P j) atTop (𝓝 r) →
        Tendsto (fun j => ((((f j).left.length + (f j).right.length + 2 : ℕ) : ℤ) : ℝ) / P j) atTop (𝓝 (l + r)) := by
      intro P f l r hP hl hr
      have := (hl.add hr).add (tendsto_const_nhds.div_atTop hP : Tendsto (fun j => (2 : ℝ) / P j) atTop (𝓝 0))
      rw [add_zero] at this
      refine this.congr fun j => ?_
      push_cast; ring
    have pos : 0 ≤ l := ge_of_tendsto hl (by filter_upwards [hP.eventually_ge_atTop 0] with j hj using by positivity)
    refine part_converts (rev := true) (v := l + r) ht hP hP' hG (right_part hP g h hr) (right_part hP' g' h' hr') (whole hP hl hr) (by rw [add_div]; exact whole hP' hl' hr') (by simpa [P2025.lower] using pos) hr hr' ?_ ?_
    · filter_upwards [h] with j e b hb using (right_le (e ▸ hb)).trans (Nat.le_succ _)
    · filter_upwards [h'] with j e b hb using (right_le (e ▸ hb)).trans (Nat.le_succ _)
end

/-- The path at the root of an entry converts. -/
theorem root_convert {t : ℝ} (ht : 0 < t) (T : S12.PrimaryInput) (k : Fin 2) : nodePath (convertTree t T []) 0 k = nodePath (T []) 0 k / t := by
  unfold convertTree
  cases T [] with
  | inl u =>
    have : nodePath (.inl u) 0 = 0 := by
      change stepWordPath 0 [] 0 = 0
      ext k; fin_cases k <;> simp [stepWordPath, GMCTilings.stepPath] <;> split_ifs <;> simp [GMCTilings.stepFun]
    change nodePath (.inl u) 0 k = _
    rw [this]; simp
  | inr v =>
    change convertPath t v.2.2.2.2.2.2.1 0 k = v.2.2.2.2.2.2.1 0 k / t
    rw [P597.convertPath_apply t ht, mul_zero]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

/-- **Two good samples.** -/
theorem terminals_convert {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {z a : ℂ} {e e' : LocalChartType}
    {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)} (ht : 0 < t) (hc : e.1.Separable) (hs : SameLocal e e') (hn : TwinNames L N e e' q) (hT : TwinTrees x y L N t e e' q)
    (A : Shape x L e.1 e.2 q.1) (A' : Shape y N e'.1 e'.2 q.2) (hE : EntryRims x y L N t z a e e' q) : TerminalRims x y L N t z a e e' q := by
  obtain ⟨hP, a1, a2, a3⟩ := A
  obtain ⟨hP', -, a2', a3'⟩ := A'
  intro n i i' hi hi' hk l hl
  obtain ⟨ι, hι⟩ := List.getElem?_of_mem (layout_of_terminal (a1 i (List.mem_of_getElem? hi) hk))
  -- the terminal with this number in the other block
  have h1 := congrArg (fun l => l[ι]?) (terminals_twin hs a2 a2')
  simp only [List.getElem?_map, hι, Option.map_some] at h1
  obtain ⟨i'', hι', h2⟩ := Option.map_eq_some_iff.1 h1.symm
  have h3 : (groupOf e).idxOf i = n := K19.place_unique hc (List.getElem?_idxOf (List.mem_of_getElem? hi)) hi
  have h4 := List.getElem?_idxOf (a2' _ (P1118.layout_terminal (List.mem_of_getElem? hι')))
  have h5 : i'' = i' := by
    rw [show (e'.1.groups.getD e'.2.val []).idxOf i'' = n from h2.trans h3] at h4
    exact Option.some.inj (h4.symm.trans hi')
  subst h5
  have hm : ((entryData e'.1 e'.2 (N.cut e'.1 q.2)).2.1 ι).1 = ((entryData e.1 e.2 (L.cut e.1 q.1)).2.1 ι).1 := by
    have h6 : (entryData e'.1 e'.2 (N.cut e'.1 q.2)).2.1 = (entryData e.1 e.2 (L.cut e.1 q.1)).2.1 := hn.1
    rw [h6]
  have cases2 : l = 0 ∨ l = 1 := by omega
  rcases a3 ι i hι with ⟨m1, b1, b2⟩ | ⟨m1, f, g, b1, b2, b3, b4⟩ <;> rcases a3' ι i'' hι' with ⟨m2, c1, c2⟩ | ⟨m2, f', g', c1, c2, c3, c4⟩
  · rcases cases2 with rfl | rfl
    · exact Converts.congr b1 c1 (hE ι)
    · exact converts_nil ht hP hP' b2 c2
  · rw [hm, m1] at m2; cases m2
  · rw [hm, m1] at m2; cases m2
  · rw [hT ι, root_convert ht] at c3 c4
    have S := fun F F' => sides_convert (F := F) (F' := F') ht hP hP' (hE ι) g g' b3 c3 b4 c4
    rcases cases2 with rfl | rfl
    · exact (S _ _).1 b1 c1
    · exact (S _ _).2 b2 c2

/-- **`P2025.Gap4`**, from the two named steps of the plan. -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2025.Gap4 := by
  have b := shape_ae h1 h3
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A _ μ q hμ hq m1 m2 hf
  filter_upwards [along b hx hq.fst m1, along b hy hq.snd m2] with i a1 a2 e e' hp hn hT hS hC hE
  obtain ⟨⟨hc, hR, -⟩, ⟨hc', hR', -⟩, hl, hg, hg', -⟩ := id hp
  exact terminals_convert ht hc hl hn hT (a1 e.1 hc hR hg.1 e.2) (a2 e'.1 hc' hR' hg'.1 e'.2) hE

end CriticalFK.P2202
#print axioms CriticalFK.P2202.Gap4_of
