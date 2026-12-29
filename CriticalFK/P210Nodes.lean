import CriticalFK.P210Tree
import CriticalFK.P210Chart

/-! P210 (Lemma 6.5): the charts of the nodes of the tree, and the pieces of the half-plane they
cover. At each depth the pieces are disjoint, and they miss a set of dimension at most `3/2`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3

/-- The sure properties of a chord which are used. -/
def Fit (c : Curve) : Prop := Good c ∧ (∀ A, IsComp (H \ c.finiteTrace) A → ∃ p : Pocket, p.ofChord c ∧ A = points p.dom) ∧
  dimH (H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + 4 / 8)

theorem ae_fit {τ : Ty} (h : τ.live) : ∀ᵐ c ∂clw τ, Fit c := by
  rw [clw_live h]
  filter_upwards [ae_legal_chord Ty.ordinary_four τ.word_legal, N4_5I.C3 4 τ.word Ty.ordinary_four τ.word_ready τ.word_legal,
    N4_7Meas.conj1 4 Ty.ordinary_four τ.word τ.word_ready] with c h1 h2 h3 using ⟨h1, h2, h3⟩

/-- The step from a node to a child. -/
def sch (τ : Ty) (c : Curve) (m : ℕ) : SphereMap := if τ.live then (poc c m).chart ∘ exchange else id

theorem sch_cht {τ : Ty} {c : Curve} (hc : τ.live → Good c) {m : ℕ} (h : val τ c m) : Cht (sch τ c m) := by
  unfold sch val at *
  split_ifs at * with hl
  · exact (Cht.pocket (poc_of (hc hl) h.1)).comp .exch
  · exact .id

theorem chd_pul {τ : Ty} {c : Curve} (hc : τ.live → Good c) {m : ℕ} (h : val τ c m) (F ν : HField) : chd τ m c F ν = pul (sch τ c m) F := by
  unfold chd
  rw [ite_eq_left h]
  unfold sch val at *
  split_ifs at * with hl
  · rw [kid_eq (hc hl) h.1, turn_pocket (poc_of (hc hl) h.1)]
  · exact (pul_id F).symm

theorem pocket_disjoint {c : Curve} (hc : Good c) {n m : ℕ} (hn : markFirst n c) (hm : markFirst m c) (h : n ≠ m) :
    Disjoint (points (poc c n).dom) (points (poc c m).dom) := by
  refine disjoint_left.2 fun z h1 h2 => h (first_inj hc hn hm ?_)
  obtain ⟨a, -, ha⟩ := (poc_of hc hn.1).2.2.2.1
  obtain ⟨b, -, hb⟩ := (poc_of hc hm.1).2.2.2.1
  refine SetLike.coe_injective (?_ : points (poc c n).dom = points (poc c m).dom)
  rw [ha] at h1 ⊢; rw [hb] at h2 ⊢
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

theorem pocket_cover {c : Curve} (hc : Fit c) : ⋃ m, ⋃ (_ : markFirst m c), points (poc c m).dom = H \ c.finiteTrace := by
  refine Subset.antisymm (iUnion₂_subset fun m hm => N9_8.dom_subset (poc_of hc.1 hm.1)) fun z hz => ?_
  obtain ⟨p, hp, hA⟩ := hc.2.1 _ ⟨z, hz, rfl⟩
  obtain ⟨n, hn, he⟩ := marked_rep hc.1 ⟨p.dom, p, hp, rfl⟩
  have h1 := (all_rep_info (c := c) ⟨p.dom, p, hp, rfl⟩).2
  rw [he] at h1
  refine mem_iUnion₂.2 ⟨n, hn, ?_⟩
  show z ∈ points (incident c (rationalMark n)).dom
  rw [h1]
  show z ∈ points p.dom
  rw [← hA]; exact mem_connectedComponentIn hz

/-- The children of a node cover its half-plane off the curve. -/
theorem children_cover {τ : Ty} {c : Curve} (hc : τ.live → Fit c) :
    ⋃ m, ⋃ (_ : val τ c m), reg (sch τ c m) = H \ (if τ.live then c.finiteTrace else ∅) := by
  unfold val sch
  by_cases hl : τ.live
  · simp only [hl, ite_true]
    rw [← pocket_cover (hc hl)]
    refine iUnion_congr fun m => iUnion_congr fun hm => Cht.reg_pocket (poc_of (hc hl).1 hm.1)
  · simp only [hl, ite_false, sdiff_empty]
    rw [iUnion_iUnion_eq_left]
    exact image_id' H

theorem children_disjoint {τ : Ty} {c : Curve} (hc : τ.live → Fit c) {n m : ℕ} (hn : val τ c n) (hm : val τ c m) (h : n ≠ m) :
    Disjoint (reg (sch τ c n)) (reg (sch τ c m)) := by
  unfold val sch at *
  split_ifs at * with hl
  · rw [Cht.reg_pocket (poc_of (hc hl).1 hn.1), Cht.reg_pocket (poc_of (hc hl).1 hm.1)]
    exact pocket_disjoint (hc hl).1 hn hm h
  · exact absurd (hn.trans hm.symm) h

/-- The chart of a node. -/
def cht (z : Cvs) : (n : ℕ) → Idx n → SphereMap
  | 0, _ => id
  | n + 1, i => cht z n i.1 ∘ sch (ty n i.1) (z n i.1) i.2

/-- The address is one of a real node. -/
def ok (z : Cvs) : (n : ℕ) → Idx n → Prop
  | 0, _ => True
  | n + 1, i => ok z n i.1 ∧ val (ty n i.1) (z n i.1) i.2

def Fine (z : Cvs) (n : ℕ) : Prop := ∀ j < n, ∀ i, (ty j i).live → Fit (z j i)

theorem Fine.mono {z : Cvs} {n m : ℕ} (h : Fine z n) (hm : m ≤ n) : Fine z m := fun j hj => h j (hj.trans_le hm)

variable {z : Cvs}

theorem sch_ok {n : ℕ} (h : Fine z (n + 1)) {i : Idx (n + 1)} (hi : ok z (n + 1) i) : Cht (sch (ty n i.1) (z n i.1) i.2) :=
  sch_cht (fun hl => (h n (by omega) _ hl).1) hi.2

theorem cht_ok : ∀ {n : ℕ}, Fine z n → ∀ {i : Idx n}, ok z n i → Cht (cht z n i)
  | 0, _, _, _ => .id
  | n + 1, h, i, hi => (cht_ok (h.mono (by omega)) hi.1).comp (sch_ok h hi)

/-- The piece of a node. -/
def pc (z : Cvs) (n : ℕ) (i : Idx n) : Set ℂ := reg (cht z n i)

theorem pc_succ {n : ℕ} (h : Fine z (n + 1)) {i : Idx (n + 1)} (hi : ok z (n + 1) i) :
    pc z (n + 1) i = localCoord (cht z n i.1) '' reg (sch (ty n i.1) (z n i.1) i.2) := Cht.reg_comp (sch_ok h hi)

theorem pc_sub {n : ℕ} (h : Fine z (n + 1)) {i : Idx (n + 1)} (hi : ok z (n + 1) i) : pc z (n + 1) i ⊆ pc z n i.1 := by
  rw [pc_succ h hi]; exact image_mono (sch_ok h hi).reg_sub

theorem pc_disjoint : ∀ {n : ℕ}, Fine z n → ∀ {i j : Idx n}, ok z n i → ok z n j → i ≠ j → Disjoint (pc z n i) (pc z n j)
  | 0, _, _, _, _, _, h => absurd (Subsingleton.elim (α := Unit) _ _) h
  | n + 1, h, (i, a), (j, b), hi, hj, hij => by
    by_cases e : i = j
    · subst e
      have hab : a ≠ b := fun h => hij (by rw [h])
      rw [pc_succ h hi, pc_succ h hj]
      rw [disjoint_iff_inter_eq_empty, ← (cht_ok (h.mono (by omega)) hi.1).coord_inj.image_inter (sch_ok h hi).reg_sub (sch_ok h hj).reg_sub,
        disjoint_iff_inter_eq_empty.1 (children_disjoint (h n (by omega) i) hi.2 hj.2 hab), image_empty]
    · exact (pc_disjoint (h.mono (by omega)) hi.1 hj.1 e).mono (pc_sub h hi) (pc_sub h hj)

/-- The part covered at depth `n`. -/
def out (z : Cvs) (n : ℕ) : Set ℂ := ⋃ i, ⋃ (_ : ok z n i), pc z n i

theorem isOpen_out {n : ℕ} (h : Fine z n) : IsOpen (out z n) := isOpen_iUnion fun _ => isOpen_iUnion fun hi => (cht_ok h hi).isOpen_reg

theorem out_sub {n : ℕ} (h : Fine z n) : out z n ⊆ H := iUnion₂_subset fun _ hi => (cht_ok h hi).reg_sub

/-- The open curve of a node, in the plane. -/
def arc (z : Cvs) (n : ℕ) (i : Idx n) : Set ℂ := localCoord (cht z n i) '' (H ∩ if (ty n i).live then (z n i).finiteTrace else ∅)

theorem pc_split {n : ℕ} (h : Fine z (n + 1)) {i : Idx n} (hi : ok z n i) :
    pc z n i \ arc z n i = ⋃ m, ⋃ (_ : val (ty n i) (z n i) m), pc z (n + 1) (i, m) := by
  have hF := cht_ok (h.mono (by omega)) hi
  have h1 := children_cover (h n (by omega) i)
  have h2 : pc z n i \ arc z n i = localCoord (cht z n i) '' (H \ if (ty n i).live then (z n i).finiteTrace else ∅) := by
    unfold pc reg arc
    rw [← hF.coord_inj.image_sdiff_subset inter_subset_left, sdiff_self_inter]
  rw [h2, ← h1, image_iUnion₂]
  refine iUnion_congr fun m => iUnion_congr fun hm => (pc_succ (i := (i, m)) h ⟨hi, hm⟩).symm

theorem out_succ {n : ℕ} (h : Fine z (n + 1)) : out z (n + 1) = out z n \ ⋃ i, ⋃ (_ : ok z n i), arc z n i := by
  have h0 : ∀ i, ok z n i → arc z n i ⊆ pc z n i := fun i _ => image_mono inter_subset_left
  ext w
  constructor
  · intro hw
    obtain ⟨⟨i, m⟩, hi, hwi⟩ := mem_iUnion₂.1 hw
    have h1 : w ∈ pc z n i \ arc z n i := by rw [pc_split h hi.1]; exact mem_iUnion₂.2 ⟨m, hi.2, hwi⟩
    refine ⟨mem_iUnion₂.2 ⟨i, hi.1, h1.1⟩, fun h2 => ?_⟩
    obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 h2
    by_cases e : i = j
    · subst e; exact h1.2 hwj
    · exact disjoint_left.1 (pc_disjoint (h.mono (by omega)) hi.1 hj e) h1.1 (h0 j hj hwj)
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 h1
    have h3 : w ∈ pc z n i \ arc z n i := ⟨hwi, fun h4 => h2 (mem_iUnion₂.2 ⟨i, hi, h4⟩)⟩
    rw [pc_split h hi] at h3
    obtain ⟨m, hm, hw⟩ := mem_iUnion₂.1 h3
    exact mem_iUnion₂.2 ⟨(i, m), ⟨hi, hm⟩, hw⟩

theorem arc_dim {n : ℕ} (h : Fine z (n + 1)) {i : Idx n} (hi : ok z n i) : dimH (arc z n i) ≤ ENNReal.ofReal (1 + 4 / 8) := by
  have hF := cht_ok (h.mono (by omega)) hi
  refine (DifferentiableOn.dimH_image_le (𝕜 := ℂ) (fun w hw => ((hF.hol w hw.1).differentiableAt (hWin.isOpen.mem_nhds hw.1)).differentiableWithinAt)).trans ?_
  by_cases hl : (ty n i).live
  · rw [ite_eq_left hl]; exact (h n (by omega) i hl).2.2
  · rw [ite_eq_right hl, inter_empty, dimH_empty]; exact bot_le

theorem out_dim : ∀ {n : ℕ}, Fine z n → dimH (H \ out z n) ≤ ENNReal.ofReal (1 + 4 / 8)
  | 0, _ => by
    have : out z 0 = H := by
      show ⋃ i : Unit, ⋃ (_ : True), reg id = H
      simp only [iUnion_const]; exact image_id' H
    rw [this, sdiff_self]; simp
  | n + 1, h => by
    have h1 : H \ out z (n + 1) ⊆ (H \ out z n) ∪ ⋃ i, ⋃ (_ : ok z n i), arc z n i := by
      rw [out_succ h]
      rintro w ⟨h1, h2⟩
      by_cases h3 : w ∈ out z n
      · exact Or.inr (by_contra fun h4 => h2 ⟨h3, h4⟩)
      · exact Or.inl ⟨h1, h3⟩
    refine (dimH_mono h1).trans ?_
    rw [dimH_union]
    refine max_le (out_dim (h.mono (by omega))) ?_
    rw [dimH_iUnion]
    refine iSup_le fun i => ?_
    rw [dimH_iUnion]
    exact iSup_le fun hi => arc_dim h hi

/-- The field of a node is the root field read in its chart. -/
theorem fd_pul {ω : Smp} : ∀ {n : ℕ}, Fine (cv ω) n → ∀ {i : Idx n}, ok (cv ω) n i → fd ω n i = pul (cht (cv ω) n i) (ω 0 ())
  | 0, _, _, _ => (pul_id _).symm
  | n + 1, h, i, hi => by
    show chd (ty n i.1) i.2 (cv ω n i.1) (fd ω n i.1) _ = pul (cht (cv ω) n i.1 ∘ _) _
    rw [chd_pul (fun hl => (h n (by omega) _ hl).1) hi.2, fd_pul (h.mono (by omega)) hi.1,
      pul_comp (cht_ok (h.mono (by omega)) hi.1) (sch_ok h hi)]

instance (n : ℕ) : IsProbabilityMeasure (smp.map (past n)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_past n).aemeasurable).2 inferInstance

theorem fd_laws (n : ℕ) : smp.map (fun ω => fd ω n) = lev n := by
  have h2 := congrArg (Measure.map Prod.snd) (tree_law n)
  rw [Measure.map_map measurable_snd ((measurable_past n).prodMk (measurable_fd n)), Measure.map_snd_prod, measure_univ, one_smul] at h2
  exact h2

theorem fd_law (n : ℕ) (i : Idx n) : smp.map (fun ω => fd ω n i) = (ty n i).law := by
  have h := Measure.map_map (μ := smp) (measurable_pi_apply i) (measurable_fd n)
  rw [fd_laws] at h
  exact h.symm.trans (Measure.infinitePi_map_eval _ i)

theorem cv_law (n : ℕ) (i : Idx n) : smp.map (fun ω => cv ω n i) = clw (ty n i) := by
  have h := Measure.map_map (μ := smp) (measurable_cur (ty n i)) ((measurable_pi_apply i).comp (measurable_fd n))
  rw [clw, ← fd_law]; exact h.symm

theorem ae_fine : ∀ᵐ ω ∂smp, ∀ n, Fine (cv ω) n := by
  have h : ∀ n i, (ty n i).live → ∀ᵐ ω ∂smp, Fit (cv ω n i) := fun n i hl => by
    refine ae_of_ae_map ((measurable_pi_apply i).comp (measurable_cv n)).aemeasurable ?_
    show ∀ᵐ c ∂smp.map (fun ω => cv ω n i), Fit c
    rw [cv_law]; exact ae_fit hl
  have h' : ∀ᵐ ω ∂smp, ∀ n i, (ty n i).live → Fit (cv ω n i) := ae_all_iff.2 fun n => ae_all_iff.2 fun i => by
    by_cases hl : (ty n i).live
    · filter_upwards [h n i hl] with ω hω _ using hω
    · exact ae_of_all _ fun _ h => absurd h hl
  filter_upwards [h'] with ω hω n j _ i hl using hω j i hl

end CriticalFK.P210
