import CriticalFK.P2046Scene

/-! P2046: the pieces of the plan as conditions on the readings of a raw block and on one entry, and the theorem at one sample:
if the table is shown in the limit, then for large sizes every triangle of the disk gets a ball from the rule, and every ball of the rule is right. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856

/-- `fill` reads the raw filling of the disk number e from the raw block, `pos` the places of the triangles of this disk in the block: ((i,n),n') says that
the side number n of the piece i is the side number n' of the disk. Said with `Scene.flag` and `InDisk` alone, whatever order of the sides these use. -/
def ReadsSlots (fill : Data → ℕ → Option S08.Filling) (pos : Data → ℕ → Slots) : Prop :=
  ∀ S : Scene, S.Fit → S.real.sample.2.2.2 = false → ∀ e, fill S.data e = (diskOf S e).map (·.filling) ∧ ∀ D, diskOf S e = some D →
    (∀ i n t, InDisk e S i n → S.flag (i,n,false) = some t → ∃ n', ((i,n),n') ∈ pos S.data e ∧ D.sides[n']? = some (.inl t)) ∧
    ∀ q ∈ pos S.data e, ∀ t, S.flag (q.1.1,q.1.2,false) = some t → D.sides[q.2]? = some (.inl t)

/-- The second half of a triangle. -/
theorem flag_half (S : Scene) (i n : ℕ) (b : Bool) : S.flag (i,n,b) = (S.flag (i,n,false)).map fun t => if b then S03.seam S.map t else t := by
  unfold Scene.flag
  dsimp only
  rw [Option.map_map]
  refine congrArg (fun f => Option.map f _) (funext fun t => ?_)
  simp

/-- For large sizes the entry number e of the block has the property Q. -/
def Late (C : Case) (e : ℕ) (s : C.Ω × MosaicMarks) (Q : ∀ S : Scene, FanCaller S.map → Prop) : Prop :=
  ∀ᶠ j in atTop, ∀ d, entryOf (C.scene j s) e = some d → Q (C.scene j s) d

/-- The cap of the disk with the labels of the entry gives the same balls as the map itself. -/
def Copies (S : Scene) (d : FanCaller S.map) : Prop :=
  0 < d.disk.filling.1 → ∀ J, joinedDisk d.disk.filling.2 = some J → ∀ h α B,
    (CapGives J (localizedDiskSeeds S.real.sample.2.1 d.disk J) (callerMode S.real.sample.2.1 d) h (J.interior.dart α) B ↔
      Gives S.real.sample.2.1 h d (d.disk.dart α) B)

/-- The cap gives the same balls with the approximate labels of the guide. -/
def Follows (h : Table) (g : Guide) (S : Scene) (d : FanCaller S.map) : Prop :=
  0 < d.disk.filling.1 → ∀ J, joinedDisk d.disk.filling.2 = some J → ∀ s B,
    (CapGives J (localizedDiskSeeds S.real.sample.2.1 d.disk J) (modeOf g) h s B ↔
      CapGives J (localizedDiskSeeds S.real.sample.2.1 d.disk J) (callerMode S.real.sample.2.1 d) h s B)

/-- Every triangle side of the disk gets a ball. -/
def Covered (h : Table) (S : Scene) (d : FanCaller S.map) : Prop :=
  0 < d.disk.filling.1 ∧ ∀ α t, d.disk.dart α = .inl t → ∃ B, Gives S.real.sample.2.1 h d (.inl t) B

/-- Every given ball holds the triangle, if its radius is doubled. -/
def Right (h : Table) (S : Scene) (d : FanCaller S.map) : Prop :=
  ∀ t B, Gives S.real.sample.2.1 h d (.inl t) B →
    S.tile t ∪ S.tile (S03.seam S.map t) ⊆ Metric.closedBall (rationalCenter B) (2 * B.2.2)

section One
variable {fill : Data → ℕ → Option S08.Filling} {pos : Data → ℕ → Slots}

/-- A place of a raw block whose tiles lie in the closed ball of half the radius. -/
def Holds (S : Scene) (q : Entry) : Prop := 0 < q.2.2.2 ∧ ∀ b, S.spot (q.1.1,q.1.2,b) ⊆ Metric.closedBall (rationalCenter q.2) (q.2.2.2 / 2)

/-- What the raw block shows. -/
abbrev rawOf (S : Scene) (U : BlockSeeds) : Data × BlockSeeds := (S.data,U)

/-- **One size, a table.** -/
theorem one_table (hR : ReadsSlots fill pos) {S : Scene} (hF : S.Fit) (hb : S.real.sample.2.2.2 = false) {e : ℕ} {h : Table} {g : Guide}
    {U : BlockSeeds} (hU : U e = tapeOf S e) (hpos : ∀ B ∈ ballsOf h, 0 < B.2.2)
    (hd : ∀ d, entryOf S e = some d → Copies S d ∧ Follows h g S d ∧ Covered h S d ∧ Right h S d) :
    CompleteAt fill e (some (h,g)) (rawOf S U) ∧ ∀ q ∈ ruleOf (fill S.data e) (pos S.data e) (U e) (some (h,g)), Holds S q := by
  obtain ⟨h1, h2⟩ := hR S hF hb e
  cases hD : diskOf S e with
  | none =>
    rw [hD] at h1
    refine ⟨?_, fun q hq => ?_⟩
    · unfold CompleteAt; simp only [h1, Option.map_none]
    · rw [h1] at hq; simp [ruleOf] at hq
  | some D =>
    rw [hD] at h1
    obtain ⟨d, hd'⟩ := entry_of_disk hD hF.2
    obtain ⟨a1, a2, ⟨a3, a4⟩, a5⟩ := hd d hd'
    obtain ⟨hg, hDd⟩ := disk_of_entry hb hF.2 hd'
    obtain rfl : D = d.disk := Option.some.inj (hD.symm.trans hDd)
    obtain ⟨h3, h4⟩ := h2 _ hD
    obtain ⟨J, hJ, hJE⟩ := P1342.joined_exists _ a3 d.disk.filling.2
    have hUe : U e = localizedDiskSeeds S.real.sample.2.1 d.disk J := hU.trans (seeds_of_disk hD hJ)
    have hcap := P659.cap_located (D := d.disk.filling) (J := J) hJE
    have key : ∀ α B, CapGives J (U e) (modeOf g) h (J.interior.dart α) B ↔ Gives S.real.sample.2.1 h d (d.disk.dart α) B := fun α B => by
      rw [hUe]; exact (a2 a3 J hJ _ B).trans (a1 a3 J hJ h α B)
    have h5 : fill S.data e = some d.disk.filling := h1
    refine ⟨?_, fun q hq => ?_⟩
    · unfold CompleteAt
      simp only [h5]
      refine ⟨a3, fun n J' hJ' t ht => ?_⟩
      obtain rfl := Option.some.inj (hJ.symm.trans hJ')
      obtain ⟨α, hα, ht'⟩ := (side_place (D := d.disk) (E := J.interior) rfl).1 ht
      obtain ⟨u, hu⟩ := (hg.2.cross α).1 ((hcap.cross α).2 ⟨t, ht'⟩)
      obtain ⟨B, hB⟩ := a4 α u hu
      have hB' := (key α B).2 (hu ▸ hB)
      exact ⟨B, at_mem hB.choose_spec, J, hJ, _, ht, ht' ▸ hB'⟩
    · obtain ⟨F, hFe, n', hq1, B, hB, ⟨J', hJ', s, hs, hgB⟩, hq2⟩ := rule_mem.1 hq
      obtain rfl : d.disk.filling = F := Option.some.inj (h5.symm.trans hFe)
      obtain rfl := Option.some.inj (hJ.symm.trans hJ')
      have hr : (0 : ℝ) < B.2.2 := by exact_mod_cast hpos B hB
      refine ⟨by rw [hq2]; change (0:ℚ) < 4 * B.2.2; linarith [hpos B hB], fun b => ?_⟩
      unfold Scene.spot
      cases hf : S.flag (q.1.1,q.1.2,b) with
      | none => simp
      | some u =>
        rw [flag_half] at hf
        obtain ⟨t, ht, hu⟩ := Option.map_eq_some_iff.1 hf
        have h6 := h4 _ hq1 t ht
        obtain ⟨α, hα, h7⟩ := (side_place (D := d.disk) (E := d.disk) rfl).1 h6
        obtain ⟨α', hα', h8⟩ := (side_place (D := d.disk) (E := J.interior) rfl).1 hs
        obtain rfl := Option.some.inj (hα.symm.trans hα')
        have h9 : Gives S.real.sample.2.1 h d (.inl t) B := h7 ▸ (key α B).1 (h8 ▸ hgB)
        have hr' : (2 * B.2.2 : ℝ) = (q.2.2.2 : ℝ) / 2 := by rw [hq2]; simp only [grow]; push_cast; ring
        have hc' : rationalCenter q.2 = rationalCenter B := by rw [hq2]; rfl
        rw [← hr', hc', Option.map_some, Option.getD_some]
        refine subset_trans ?_ (a5 t B h9)
        cases b
        · simp only [Bool.false_eq_true, ite_false] at hu; subst hu; exact subset_union_left
        · simp only [ite_true] at hu; subst hu; exact subset_union_right

/-- **One size, no entry.** -/
theorem one_none (hR : ReadsSlots fill pos) {S : Scene} (hF : S.Fit) (hb : S.real.sample.2.2.2 = false) {e : ℕ} {U : BlockSeeds}
    (hd : entryOf S e = none) : CompleteAt fill e none (rawOf S U) := by
  obtain ⟨h1, -⟩ := hR S hF hb e
  cases hD : diskOf S e with
  | none => rw [hD] at h1; unfold CompleteAt; simp only [h1, Option.map_none]
  | some D =>
    obtain ⟨d, hd'⟩ := entry_of_disk hD hF.2
    exact absurd (hd.symm.trans hd') (by simp)

/-- **The places found by the rule.** -/
theorem located_of (hR : ReadsSlots fill pos) {S : Scene} (hF : S.Fit) (hb : S.real.sample.2.2.2 = false) {e : ℕ} {t : Hint}
    {U : BlockSeeds} {η : ℝ} (hη : ∀ h g, t = some (h,g) → ∀ B ∈ ballsOf h, (4 * B.2.2 : ℝ) ≤ η)
    (h1 : CompleteAt fill e t (rawOf S U)) (h2 : ∀ q ∈ ruleOf (fill S.data e) (pos S.data e) (U e) t, Holds S q) (Z : Set ℂ) :
    S.Located η Z (InDisk e S) (ruleOf (fill S.data e) (pos S.data e) (U e) t) := by
  refine ⟨fun q hq b => ((h2 q hq).2 b).trans (Metric.closedBall_subset_ball ?_), fun i n hQ hN => ?_⟩
  · have : (0 : ℝ) < q.2.2.2 := by exact_mod_cast (h2 q hq).1
    linarith
  have hD' : ∃ D, diskOf S e = some D := by obtain ⟨D, hD, -⟩ := hQ; exact ⟨D, hD⟩
  obtain ⟨D, hD'⟩ := hD'
  obtain ⟨b, hN⟩ := hN
  have hs : ∃ u, S.flag (i,n,b) = some u := by
    cases hf : S.flag (i,n,b) with
    | some u => exact ⟨u, rfl⟩
    | none => simp [Scene.Near, Scene.spot, hf] at hN
  obtain ⟨u, hu⟩ := hs
  rw [flag_half] at hu
  obtain ⟨t', ht, -⟩ := Option.map_eq_some_iff.1 hu
  obtain ⟨h3, h4⟩ := hR S hF hb e
  obtain ⟨n', hn, hn'⟩ := (h4 D hD').1 i n t' hQ ht
  have hfill : fill S.data e = some D.filling := by rw [h3, hD']; rfl
  rcases t with _ | ⟨h, g⟩
  · unfold CompleteAt at h1; simp only [hfill] at h1
  unfold CompleteAt at h1
  simp only [hfill] at h1
  obtain ⟨hper, h1⟩ := h1
  obtain ⟨J, hJ, hJE⟩ := P1342.joined_exists _ hper D.filling.2
  have hcap := P659.cap_located (D := D.filling) (J := J) hJE
  obtain ⟨d, hd'⟩ := entry_of_disk hD' hF.2
  obtain ⟨hg, hDd⟩ := disk_of_entry hb hF.2 hd'
  obtain rfl : D = d.disk := Option.some.inj (hD'.symm.trans hDd)
  obtain ⟨β, hβ, h7⟩ := (side_place (D := d.disk) (E := d.disk) rfl).1 hn'
  obtain ⟨v, hv⟩ := (hcap.cross β).1 ((hg.2.cross β).2 ⟨t', h7⟩)
  obtain ⟨B, hB, hB'⟩ := h1 n' J hJ v ((side_place (D := d.disk) (E := J.interior) rfl).2 ⟨β, hβ, hv⟩)
  refine ⟨((i,n),grow B), rule_mem.2 ⟨_, hfill, n', hn, B, hB, hB', rfl⟩, rfl, ?_⟩
  have := hη h g rfl B hB
  simp only [grow]; push_cast; exact this

end One

end CriticalFK.P2046
