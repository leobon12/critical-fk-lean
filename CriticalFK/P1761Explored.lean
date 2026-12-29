import CriticalFK.P1761Defs
import CriticalFK.P1586Content
import CriticalFK.K14Colour
import CriticalFK.P705Paint
import CriticalFK.P589Profiles
import CriticalFK.S15DefsGerms

/-! P1761: what lies strictly below a positive disk around z, what lies outside of it, and the clause `Explored` which ties the
tree of an input to its sphere: given both fields and the outside, the inside is drawn by a kernel which reads the fields near z only.
The node of the disk itself belongs to neither part. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 P1432 P1586

/-- Both fields of the input in the chart `marks`, drawn as in `surfaceLaw`. -/
def painted (Λ : Measure SurfaceInput) : Measure FieldInput :=
  Λ ⊗ₘ (P705.paintedKernel .marks).comap (fun v : SurfaceInput => v.2.1.1) (by fun_prop)

abbrev Code := ℕ → Bool

/-- A positive disk around z inside U (`P1432.DiskAround`). -/
abbrev DiskAt (z : ℂ) (U : Window) (v : SurfaceInput) (a : S12.Address) : Prop := DiskAround {z} U v a

/-- Nodes and places strictly below a, with their own birth numbers. -/
def inside (a : S12.Address) (v : SurfaceInput) : Content :=
  (Function.update (P598.treeBelow a v.1) [] (.inl ()),
    Function.update (fun e => coreCode v (P598.below' a e)) [] fun _ => false)

/-- Tree and places off the addresses which begin with a, with the whole embedded sphere. -/
def cutAt (a : S12.Address) (v : SurfaceInput) : SurfaceInput :=
  (fun b => if a <+: b then .inl () else v.1 b,v.2.1,fun b => if a <+: b then fun _ => false else v.2.2 b)

/-- The disks around z in U which are not strictly below a. -/
def bits (z : ℂ) (U : Window) (a : S12.Address) (v : SurfaceInput) : S12.Address → Bool :=
  fun b => if a <+: b ∧ b ≠ a then false else decide (DiskAt z U v b)

abbrev Outer := (SurfaceInput × (S12.Address → Bool)) × (P701.Fields × Code)

/-- Everything which is seen outside of the disk a, both fields on the whole plane, and the place of the disk. -/
def outer (z : ℂ) (U : Window) (a : S12.Address) (s : FieldInput) : Outer :=
  ((cutAt a s.1,bits z U a s.1),(inputFields .marks s,coreCode s.1 a))

/-- The fields in U and the place of the disk. -/
def near (U : Window) (o : Outer) : S15.LocalPair U × Code := (S16.localFields U o.2.1,o.2.2)

theorem near_measurable (U : Window) : Measurable (near U) :=
  ((P589.localFields_measurable U).comp (by fun_prop)).prodMk (by fun_prop)

/-- **The tree is an exploration of its sphere.** Given both fields and all that is outside, the inside of a positive disk around z in U
is drawn by a kernel which reads the fields in U and the place of the disk; it is one kernel for all addresses. -/
def Explored (Λ : Measure SurfaceInput) : Prop :=
  ∀ (z : ℂ) (U : Window), ∃ κ : Kernel (S15.LocalPair U × Code) Content, IsMarkovKernel κ ∧ ∀ a : S12.Address,
    ((painted Λ).restrict {s | DiskAt z U s.1 a}).map (fun s => (outer z U a s,inside a s.1)) =
      ((painted Λ).restrict {s | DiskAt z U s.1 a}).map (outer z U a) ⊗ₘ κ.comap (near U) (near_measurable U)

/-- The view of Λ in the chart `marks` has no set of positive mass which is null for an explored surface, whose fields show the colours of the disks
(`P1586.ColourOf`, K45: a shared disk has the same colour in both inputs). -/
def FromExplored (Λ : Measure SurfaceInput) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : RawSurfaceData Ω), IsSurface .free x ∧ Explored (inputLaw x) ∧
    P1586.ColourOf (fieldInputLaw .marks x) ∧ Λ.map (viewOf .marks) ≪ (inputLaw x).map (viewOf .marks)

/-- The repaired text of `P556.GermZeroOne`: one hypothesis more, `FromExplored (inputLaw x)`. -/
def GermZeroOne_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → FromExplored (inputLaw x) →
    ∀ᵐ z ∂(volume : Measure ℂ), ZeroOneAt (inputLaw x) z

/-- An outermost disk around z in U. -/
def IsTop (z : ℂ) (U : Window) (v : SurfaceInput) (a : S12.Address) : Prop :=
  DiskAt z U v a ∧ ∀ b, b <+: a → b ≠ a → ¬DiskAt z U v b

/-! ### Measurability -/

theorem disk_meas (z : ℂ) (U : Window) (a : S12.Address) : MeasurableSet {v : SurfaceInput | DiskAt z U v a} :=
  disk_measurable isCompact_singleton U a

theorem inside_measurable (a : S12.Address) : Measurable (inside a) := by
  have h := content_measurable a
  refine Measurable.prodMk (measurable_pi_iff.2 fun b => ?_) (measurable_pi_iff.2 fun b => ?_)
  · by_cases hb : b = []
    · subst hb; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hb]
      exact (measurable_pi_apply b).comp h.fst
  · by_cases hb : b = []
    · subst hb; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hb]
      exact (measurable_pi_apply b).comp h.snd

theorem cutAt_measurable (a : S12.Address) : Measurable (cutAt a) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun b => ?_) (Measurable.prodMk (by fun_prop) (measurable_pi_iff.2 fun b => ?_))
  · by_cases hb : a <+: b
    · simp only [ite_eq_left hb]; exact measurable_const
    · simp only [ite_eq_right hb]; fun_prop
  · by_cases hb : a <+: b
    · simp only [ite_eq_left hb]; exact measurable_const
    · simp only [ite_eq_right hb]; fun_prop

theorem bits_measurable (z : ℂ) (U : Window) (a : S12.Address) : Measurable (bits z U a) := by
  refine measurable_pi_iff.2 fun b => ?_
  unfold bits
  by_cases hb : a <+: b ∧ b ≠ a
  · simp only [ite_eq_left hb]; exact measurable_const
  · simp only [ite_eq_right hb]
    refine measurable_to_bool ?_
    convert disk_meas z U b using 1
    ext v; simp

theorem fields_measurable : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _

theorem outer_measurable (z : ℂ) (U : Window) (a : S12.Address) : Measurable (outer z U a) :=
  (((cutAt_measurable a).comp measurable_fst).prodMk ((bits_measurable z U a).comp measurable_fst)).prodMk
    (fields_measurable.prodMk ((measurable_pi_apply a).comp (coreCode_measurable.comp measurable_fst)))

/-! ### Equal insides share a disk -/

theorem below_ne {a : S12.Address} (ha : a ≠ []) (b : S12.Address) : P598.below' a b = a ++ b := by
  simp [P598.below', ha]

theorem buffer_ball {z : ℂ} {C : Set ST1.Sphere} (h : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ({z} : Set ℂ), pt '' Metric.closedBall y δ ⊆ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.closedBall z ρ, pt '' Metric.closedBall y δ ⊆ C := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ / 2, by positivity, δ / 2, by positivity, fun y hy => Subset.trans (image_mono ?_) (h z rfl)⟩
  exact Metric.closedBall_subset_closedBall' (by have := Metric.mem_closedBall.1 hy; linarith)

theorem node_of_tree {a b : S12.Address} (ha : a ≠ []) {v : SurfaceInput} {p : S12.PrimaryNode} (h : P598.nodeAt v (a ++ b) = some p) :
    P598.treeBelow a v.1 b = .inr (Encodable.encode b,p.2) := by
  unfold P598.treeBelow
  rw [below_ne ha]
  unfold P598.nodeAt at h
  cases h1 : v.1 (a ++ b) with
  | inl u => rw [h1] at h; cases h
  | inr q => rw [h1] at h; cases h; rfl

theorem tree_node {a b : S12.Address} (ha : a ≠ []) {v : SurfaceInput} {p : S12.PrimaryNode}
    (h : P598.treeBelow a v.1 b = .inr p) : ∃ q, P598.nodeAt v (a ++ b) = some q ∧ q.2 = p.2 := by
  unfold P598.treeBelow at h
  rw [below_ne ha] at h
  unfold P598.nodeAt
  cases h1 : v.1 (a ++ b) with
  | inl u => rw [h1] at h; cases h
  | inr q => rw [h1] at h; cases h; exact ⟨q, rfl, rfl⟩

theorem sign_of_tree (v : SurfaceInput) (a e : S12.Address) : P598.posAt v (P598.below' a e) =
    (P598.treeBelow a v.1 e).elim (fun _ => false) fun p => p.2.1 := by
  unfold P598.posAt P598.nodeAt P598.treeBelow
  cases v.1 (P598.below' a e) <;> rfl

/-- **Equal insides**, and the same colour of a and c: a disk strictly below a is shared. -/
theorem shares_of_inside {z : ℂ} {U : Window} {v w : SurfaceInput} {a c b : S12.Address} (ha : a ≠ []) (hc : c ≠ [])
    (hb : b ≠ []) (hd : DiskAt z U v (a ++ b)) (h : inside a v = inside c w)
    (hcol : P598.blueAt v a = P598.blueAt w c) : Shares z v w := by
  have ht : ∀ e, e ≠ [] → P598.treeBelow a v.1 e = P598.treeBelow c w.1 e := fun e he => by
    have := congrFun (congrArg Prod.fst h) e
    simpa only [inside, Function.update_of_ne he] using this
  have hk : ∀ e, e ≠ [] → coreCode v (a ++ e) = coreCode w (c ++ e) := fun e he => by
    have := congrFun (congrArg Prod.snd h) e
    simpa only [inside, Function.update_of_ne he, below_ne ha, below_ne hc] using this
  obtain ⟨-, -, p, hp, h1, h2, h3, h4, h5⟩ := hd
  obtain ⟨q, hq, hqp⟩ := tree_node hc ((ht b hb).symm.trans (node_of_tree ha hp))
  have hqp' : q.2 = p.2 := hqp
  have hcore := core_eq_of_code (hk b hb)
  obtain ⟨ρ, hρ, h6⟩ := buffer_ball h5
  have hU : P598.core .marks v (a ++ b) ⊆ pt '' ((⊤ : Window) : Set ℂ) := h4.trans (image_mono (subset_univ _))
  have hlen {a : S12.Address} (ha : a ≠ []) : a ++ b ≠ [] ∧ a ++ b ≠ [0] := by
    refine ⟨by simp [ha], fun e => ?_⟩
    have := congrArg List.length e
    have h7 := List.length_pos_iff.2 ha
    have h8 := List.length_pos_iff.2 hb
    simp only [List.length_append, List.length_singleton] at this
    omega
  refine ⟨ρ, hρ, shared_of_content (a := a ++ b) (b := c ++ b) ⟨(hlen ha).1, (hlen ha).2, p, hp, h1, h2, h3, hU, h6⟩
    ⟨(hlen hc).1, (hlen hc).2, q, hq, by rw [hqp']; exact h1, ?_, ?_, by rw [← hcore]; exact hU, by rw [← hcore]; exact h6⟩ ?_ ?_⟩
  · simpa only [P598.perimOf, P598.sideOf, hqp'] using h2
  · simpa only [P598.sourceOf, hqp'] using h3
  rotate_left
  · have hs : ∀ e, e ≠ [] → P598.posAt v (a ++ e) = P598.posAt w (c ++ e) := fun e he => by
      rw [← below_ne ha, ← below_ne hc, sign_of_tree, sign_of_tree, ht e he]
    exact P598.blueAt_below ha hc hcol hs b
  · have e1 (e : S12.Address) : b ++ e ≠ [] := by simp [hb]
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · have h7 := ht (b ++ e) (e1 e)
      change P598.treeBelow (a ++ b) v.1 e = P598.treeBelow (c ++ b) w.1 e
      unfold P598.treeBelow at h7 ⊢
      rw [below_ne ha, below_ne hc] at h7
      rw [below_ne (hlen ha).1, below_ne (hlen hc).1, List.append_assoc, List.append_assoc]
      cases h8 : v.1 (a ++ (b ++ e)) with
      | inl u =>
        cases h9 : w.1 (c ++ (b ++ e)) with
        | inl u' => rfl
        | inr r => rw [h8, h9] at h7; cases h7
      | inr r =>
        cases h9 : w.1 (c ++ (b ++ e)) with
        | inl u' => rw [h8, h9] at h7; cases h7
        | inr r' =>
          rw [h8, h9] at h7
          have h10 : (Sum.inr (Encodable.encode (b ++ e),r.2) : Unit ⊕ S12.PrimaryNode) =
              Sum.inr (Encodable.encode (b ++ e),r'.2) := h7
          have : r.2 = r'.2 := (Prod.mk.inj (Sum.inr.inj h10)).2
          simp only [Sum.map_inr, this]
    · change coreCode v (P598.below' (a ++ b) e) = coreCode w (P598.below' (c ++ b) e)
      rw [below_ne (hlen ha).1, below_ne (hlen hc).1, List.append_assoc, List.append_assoc]
      exact hk _ (e1 e)

end CriticalFK.P1761
#print axioms CriticalFK.P1761.shares_of_inside
#print axioms CriticalFK.P1761.outer_measurable
