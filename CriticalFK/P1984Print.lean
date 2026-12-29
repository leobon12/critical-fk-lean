import CriticalFK.P1984Trim
import CriticalFK.P1984Leaps
import CriticalFK.P1980Views

/-! P1984: the blueprint read off a chart x, with other runs, other steps of the sweeps and other terminal disks (`Swap`), and the facts on x
which make it legal. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item)
open P1980 (mapF lab)
open P1921 (ent)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

/-- The step counts in the search of a name with this kind and this size. -/
def Counts (s : F14.Step) (f : Bool) (θ : ℝ) : Prop := match s with
  | .bridge _ j => !f ∧ θ < j
  | .face _ runs => f ∧ θ < max runs.length runs.sum

/-- Other data for the chart x: runs R of the central ring, steps I, rests Z. -/
structure Swap (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (R : List ℕ) (I : S12.Address → ℕ → Item) (Z : S12.Address → Filling) : Prop where
  len : R.length = palmBlue x
  sum : R.sum = palmRed x
  step : ∀ a ∈ callers c, ∀ t < stopStep c x P m a, ∀ e, (mosaicTrace x a)[t]? = some e → Alike e.step (I a t).1 ∧
    (t ∈ entered c x a → (I a t).1.child = e.step.child) ∧ (I a t).2.1 = (I a t).1.child
  rest : ∀ a ∈ callers c, (∀ d, mosaicCaller x a = some d → stopStep c x P m a = 0 → (Z a).1 = d.disk.filling.1) ∧
    ∀ z, 0 < stopStep c x P m a → mosaicState x a (stopStep c x P m a) = some z → (Z a).1 = z.frame.perimeter
  name : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∀ f κ r, P1923.childName b = some (f, κ, r) → 0 < κ → ∀ t < stopStep c x P m b.dropLast, ∀ e,
    (mosaicTrace x b.dropLast)[t]? = some e → (Counts (I b.dropLast t).1 f (κ * palmBlue x) ↔ Counts e.step f (κ * palmBlue x))

def print (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (R : List ℕ) (I : S12.Address → ℕ → Item) (Z : S12.Address → Filling) : Blueprint where
  runs := R
  born := fun b => (childStep x b).getD 0
  sheet := fun a => {
    source := ((mosaicCaller x a).map (·.sourceIndex)).getD 0
    list := if poolBirth x a = a then (List.range (H22.poolLen c x a)).map (ent x a) else []
    steps := (List.range (stopStep c x P m a)).map fun t => ((I a t).1, if t ∈ entered (trim c x) x a then ⟨0, pointDisk⟩ else (I a t).2)
    rest := Z a }

def views (x : PalmSample) : Views where
  view := fun a => ((mosaicCaller x a).map fun d => d.disk.boundary.map (lab d)).getD []
  birth := poolBirth x
  target := fun a => ((mosaicCaller x a).map fun d => d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)).getD 0
  frame := fun a t => ((mosaicCaller x a).bind fun d => (mosaicState x a t).map fun z => mapF (lab d) z.frame).getD ⟨0, 0, [], []⟩

theorem view_eq {d} (hd : mosaicCaller x a = some d) : (views x).view a = d.disk.boundary.map (lab d) := by simp [views, hd]
theorem target_eq {d} (hd : mosaicCaller x a = some d) : (views x).target a = d.disk.boundary.idxOf ((d.target x.2.1).getD d.active) := by simp [views, hd]
theorem frame_eq {d} (hd : mosaicCaller x a = some d) {t z} (hz : mosaicState x a t = some z) : (views x).frame a t = mapF (lab d) z.frame := by
  simp [views, hd, hz]
theorem view_length {d} (hd : mosaicCaller x a = some d) : ((views x).view a).length = d.disk.filling.1 := by
  rw [view_eq hd, List.length_map, P656.boundary_length]

theorem Alike.survivor {s s' : F14.Step} (h : Alike s s') (w : SlotFrame) : survivor w s' = survivor w s := by
  rcases h with ⟨σ, j, rfl, rfl⟩ | ⟨σ, r, r', rfl, rfl, h⟩
  · rfl
  · simp only [P1893.survivor, h]
theorem Alike.lengthStep {s s' : F14.Step} (h : Alike s s') (w : SideLengths) : lengthStep w s' = lengthStep w s := by
  rcases h with ⟨σ, j, rfl, rfl⟩ | ⟨σ, r, r', rfl, rfl, h⟩
  · rfl
  · simp only [S08.lengthStep, h]

/-- The label shows whether a slot is allowed. -/
theorem lab_pos {n : ℕ+} {M : ST1.Decorated n} (d : FanCaller M) (t : ℕ) : lab d t ≠ 0 ↔ t ∈ d.eligible := by
  unfold P1980.lab; split_ifs with h <;> simp [h]

theorem fresh_view {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = true) (hp : 0 < d.disk.filling.1) :
    (views x).view a = rimView d.disk.filling.1 d.sourceIndex := by
  rw [view_eq hd]
  obtain ⟨D, b, rfl⟩ := P1920.fresh_form hd hf
  have hv := P1647.mosaic_valid hd
  have h := P1980.rim_view (l := D.boundary) (P656.boundary_nodup D hv.1) (s := (freshCaller x.2.1 D b).sourceIndex)
    (by rw [P656.boundary_length]; exact hv.2.2.resolve_right (Nat.pos_iff_ne_zero.1 hp))
  rw [P656.boundary_length] at h
  exact h

theorem old_source (G : P1921.St c P m x) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = false) : d.sourceIndex = 0 := by
  rcases P1921.kind G ha hd with ⟨D, b, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, h, -⟩
  · cases hf
  · rw [h]

theorem birth_birth (G : P1921.St c P m x) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) : poolBirth x (poolBirth x a) = poolBirth x a := by
  obtain ⟨h1, D, e, h2, -⟩ := P1598.birth_data G.real ha hd
  exact P1921.birth_self G h1 h2

theorem target_some {d : FanCaller (ST1.representative x.2.1.1.1)} (h : 0 < d.originalRim.length) (j : ℕ) : ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.originalRim := by
  unfold FanCaller.targetAt
  rw [P961.cyclicSlot_pos h]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hlt := Nat.mod_lt ⌊targetSeed x.2.1.2 d.poolKey j * d.originalRim.length⌋₊ h
  exact ⟨_, List.getElem?_eq_getElem hlt, List.getElem_mem _⟩

theorem rim_pos {d} (hd : mosaicCaller x a = some d) (G : P1921.St c P m x) (ha : a ∈ callers c)  (W : H22.Whole c P m x) : 0 < d.originalRim.length := by
  obtain ⟨h1, D, e, h2, -, h3⟩ := P1598.birth_data G.real ha hd
  rw [h3]
  change 0 < (D.boundary.rotate _).length
  rw [List.length_rotate, P656.boundary_length]
  exact P1920.size_pos W h1 h2

/-- An entry is a slot of the rim. -/
theorem ent_lt (W : H22.Whole c P m x) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (j : ℕ) :
    ent x (poolBirth x a) j < d.originalRim.length ∧ ∃ t, d.targetAt x.2.1 j = some t ∧ d.originalRim[ent x (poolBirth x a) j]? = some t := by
  have G := P1921.st_of W
  obtain ⟨t, h1, h2⟩ := target_some (rim_pos hd G ha W) j
  have h3 := P1921.ent_eq G ha hd j
  rw [h1] at h3
  have h3 : ent x (poolBirth x a) j = d.originalRim.idxOf t := h3
  have h4 := List.idxOf_lt_length_iff.2 h2
  rw [h3]
  exact ⟨h4, t, h1, by rw [List.getElem?_eq_getElem h4, List.getElem_idxOf]⟩

end CriticalFK.P1984
