import CriticalFK.P1486Cone
import CriticalFK.P266Sphere
import CriticalFK.P1491Defs
import IGBlueprint.Lib.N11_4RbaTop

/-! P2009: Janiszewski's theorem in the disk of a joined sphere: two points which are joined in the disk off every small closed part of a compact set
`S`, are joined off `S`, if every point of `S` has a small relatively open and closed neighbourhood in `S` (`joined_off`); and such
neighbourhoods exist when the connected parts of `S` are small (`small_part`). -/
noncomputable section
open Set Function Topology
open scoped Classical
namespace CriticalFK.P2009
open ST1 S03 I01 P490 P1742 P1486

section Ring
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D} (h : Coloured.ExactAt red J)
include h

/-- A representative away from the cap point. -/
def Reg (_ : Coloured.ExactAt red J) (z : Flag (ST4.size J.index) × Triangle) : Prop := RingFlag J z.1 → barycentric z.2 (ap red) ≠ 1

/-- The radial map onto the disk. -/
def ret (z : FlagSphere (mp J).1.val) : FlagSphere (mp J).1.val := pt (mp J) z.out.1 (rad h z.out.1 z.out.2)

/-- Where the radial map is defined. -/
def dom : Set (FlagSphere (mp J).1.val) := {z | Reg h z.out}

theorem reg_all {x y : Flag (ST4.size J.index) × Triangle} (hxy : Relation.EqvGen (FlagGluing (mp J).1.val) x y) (hx : Reg h x) :
    Reg h y ∧ pt (mp J) y.1 (rad h y.1 y.2) = pt (mp J) x.1 (rad h x.1 x.2) := by
  have := P84.glue_lift (mp J) (Q := fun z => Reg h z ∧ pt (mp J) z.1 (rad h z.1 z.2) = pt (mp J) x.1 (rad h x.1 x.2))
    (fun t q i hi hq => by
      obtain ⟨h2, h3⟩ := rad_glue h hi hq.1
      exact ⟨h2, h3.trans hq.2⟩) hxy
  exact this.mp ⟨hx, rfl⟩

omit h in
theorem out_rel (t : Flag (ST4.size J.index)) (q : Triangle) : Relation.EqvGen (FlagGluing (mp J).1.val) (t, q) (pt (mp J) t q).out :=
  Quotient.exact (Quotient.out_eq (pt (mp J) t q)).symm

theorem dom_iff (t : Flag (ST4.size J.index)) (q : Triangle) : pt (mp J) t q ∈ dom h ↔ Reg h (t, q) :=
  ⟨fun hz => (reg_all h (out_rel t q).symm hz).1, fun hz => (reg_all h (out_rel t q) hz).1⟩

theorem ret_pt {t : Flag (ST4.size J.index)} {q : Triangle} (hq : Reg h (t, q)) : ret h (pt (mp J) t q) = pt (mp J) t (rad h t q) :=
  (reg_all h (out_rel t q) hq).2

theorem rad_cont (t : Flag (ST4.size J.index)) : ContinuousOn (fun q => pt (mp J) t (rad h t q)) {q | Reg h (t, q)} := by
  refine (P84.inclusion_continuous (mp J).1.val t).comp_continuousOn ?_
  unfold rad Reg
  by_cases ht : RingFlag J t
  · simp only [ht, ite_true, true_imp_iff]; exact pr_cont red
  · simp only [ht, ite_false]; exact continuousOn_id

theorem reg_open (t : Flag (ST4.size J.index)) : IsOpen {q : Triangle | Reg h (t, q)} := by
  unfold Reg
  by_cases ht : RingFlag J t
  · simp only [ht, true_imp_iff]; exact isOpen_ne_fun (bary_cont _) continuous_const
  · simp only [ht, false_imp_iff, ofPred_true]; exact isOpen_univ

theorem pre_open {O : Set (FlagSphere (mp J).1.val)} (hO : IsOpen O) : IsOpen (dom h ∩ ret h ⁻¹' O) := by
  obtain ⟨R, h1, h2⟩ := P84.region_exists (mp J) (fun z => Reg h z ∧ pt (mp J) z.1 (rad h z.1 z.2) ∈ O)
    (fun t q i hi hq => by
      obtain ⟨h2, h3⟩ := rad_glue h hi hq.1
      exact ⟨h2, by rw [h3]; exact hq.2⟩) (fun t => (rad_cont h t).isOpen_inter_preimage (reg_open h t) hO)
  convert h1 using 1
  ext z
  induction z using Quotient.inductionOn with | _ z =>
  obtain ⟨t, q⟩ := z
  refine Iff.trans ?_ (h2 t q).symm
  constructor
  · rintro ⟨h3, h4⟩
    have h3 := (dom_iff h t q).1 h3
    exact ⟨h3, by change ret h (pt (mp J) t q) ∈ O at h4; rwa [ret_pt h h3] at h4⟩
  · rintro ⟨h3, h4⟩
    exact ⟨(dom_iff h t q).2 h3, by change ret h (pt (mp J) t q) ∈ O; rwa [ret_pt h h3]⟩

theorem dom_open : IsOpen (dom h) := by simpa using pre_open h isOpen_univ

theorem ret_cont : ContinuousOn (ret h) (dom h) := (continuousOn_open_iff (dom_open h)).2 fun _ hO => pre_open h hO

theorem ret_mem {z} (hz : z ∈ dom h) : ret h z ∈ K red J := by
  induction z using Quotient.inductionOn with | _ z =>
  have h1 := (dom_iff h z.1 z.2).1 hz
  change ret h (pt (mp J) z.1 z.2) ∈ _
  rw [ret_pt h h1]
  exact rad_cell h h1

theorem ret_id {z} (hz : z ∈ K red J) : z ∈ dom h ∧ ret h z = z := by
  induction z using Quotient.inductionOn with | _ z =>
  obtain ⟨h1, h2⟩ := cell_rad h (t := z.1) (q := z.2) hz
  have h3 : Reg h (z.1, z.2) := fun hr => by rw [h1 hr]; exact zero_ne_one
  refine ⟨(dom_iff h z.1 z.2).2 h3, ?_⟩
  change ret h (pt (mp J) z.1 z.2) = pt (mp J) z.1 z.2
  rw [ret_pt h h3, h2]

theorem dom_compl : ((dom h)ᶜ).Subsingleton := by
  have key : ∀ z ∈ (dom h)ᶜ, z = cap J := by
    intro z hz
    induction z using Quotient.inductionOn with | _ z =>
    have h1 : ¬ Reg h (z.1, z.2) := fun h1 => hz ((dom_iff h z.1 z.2).2 h1)
    unfold Reg at h1
    push Not at h1
    change pt (mp J) z.1 z.2 = _
    rw [ap_corner h1.2]
    exact ring_cap h h1.1
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

/-- The cone over a set. -/
def hat (S : Set (FlagSphere (mp J).1.val)) : Set (FlagSphere (mp J).1.val) := (dom h ∩ ret h ⁻¹' Sᶜ)ᶜ

theorem hat_closed {S} (hS : IsClosed S) : IsClosed (hat h S) := (pre_open h hS.isOpen_compl).isClosed_compl

theorem hat_union (S T) : hat h (S ∪ T) = hat h S ∪ hat h T := by
  ext z; simp only [hat, mem_compl_iff, mem_inter_iff, mem_preimage, mem_union]; tauto

theorem hat_inter {S T} (hST : Disjoint S T) : (hat h S ∩ hat h T).Subsingleton := by
  refine (dom_compl h).anti fun z hz hd => ?_
  simp only [hat, mem_compl_iff, mem_inter_iff, mem_preimage] at hz
  exact disjoint_left.1 hST (by tauto) (by tauto : ret h z ∈ T)

theorem hat_disj {S P} (hP : P ⊆ K red J \ S) : Disjoint P (hat h S) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨h1, h2⟩ := ret_id h (hP hz).1
  exact hz' ⟨h1, by change ret h z ∉ S; rw [h2]; exact (hP hz).2⟩

/-- **Janiszewski in the disk.** -/
theorem joined_off {S : Set (FlagSphere (mp J).1.val)} (hS : IsClosed S) {a b : FlagSphere (mp J).1.val} {Q : Set (FlagSphere (mp J).1.val) → Prop}
    (hQ : ∀ A B, A ⊆ B → Q B → Q A) (h0 : Q ∅)
    (hP : ∀ T ⊆ S, IsClosed T → Q T → ∃ P ⊆ K red J \ T, IsPreconnected P ∧ a ∈ P ∧ b ∈ P)
    (hc : ∀ x : S, ∃ W : Set S, IsClopen W ∧ x ∈ W ∧ Q (Subtype.val '' W)) (hSc : IsCompact S) :
    ∃ P ⊆ K red J \ S, IsPreconnected P ∧ a ∈ P ∧ b ∈ P := by
  obtain ⟨ψ⟩ := P266.flagSphere_sphere (mp J).1
  have vc : ∀ W : Set S, IsClosed W → IsClosed (Subtype.val '' W) := fun W hW => hS.isClosedEmbedding_subtypeVal.isClosedMap W hW
  have key : ∀ s : Finset (Set S), (∀ W ∈ s, IsClopen W ∧ Q (Subtype.val '' W)) →
      ∃ E, IsPreconnected E ∧ a ∈ E ∧ b ∈ E ∧ Disjoint E (hat h (Subtype.val '' (⋃ W ∈ s, W))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨P, h1, h2, h3, h4⟩ := hP ∅ (empty_subset _) isClosed_empty h0
      exact ⟨P, h2, h3, h4, by simpa using hat_disj h h1⟩
    | insert W s hW ih =>
      intro hs
      obtain ⟨E, e1, e2, e3, e4⟩ := ih fun W hW => hs W (Finset.mem_insert_of_mem hW)
      obtain ⟨hW1, hW2⟩ := hs W (Finset.mem_insert_self _ _)
      set U : Set S := ⋃ W ∈ s, W with hU
      have hUc : IsClopen U := s.finite_toSet.isClopen_biUnion fun W hW => (hs W (Finset.mem_insert_of_mem hW)).1
      have hWU : IsClosed (W \ U) := (hW1.diff hUc).isClosed
      obtain ⟨P, h1, h2, h3, h4⟩ := hP (Subtype.val '' (W \ U)) (Subtype.coe_image_subset _ _) (vc _ hWU)
        (hQ _ _ (image_mono sdiff_subset) hW2)
      have hd : Disjoint (Subtype.val '' (W \ U)) (Subtype.val '' U) := by
        rw [disjoint_image_iff Subtype.val_injective]; exact disjoint_sdiff_left
      have hu : Subtype.val '' (⋃ V ∈ insert W s, V) = Subtype.val '' (W \ U) ∪ (Subtype.val '' U : Set (FlagSphere (mp J).1.val)) := by
        rw [Finset.set_biUnion_insert, ← image_union, sdiff_union_self]
      have mv : ∀ {A B : Set (FlagSphere (mp J).1.val)}, Disjoint A B → Disjoint (ψ '' A) (ψ '' B) := fun hAB =>
        (disjoint_image_iff ψ.injective).2 hAB
      obtain ⟨F, f1, f2, f3, f4⟩ := IGBlueprint.Lib.N11_4Rba.jan_join (A := ψ '' hat h (Subtype.val '' (W \ U))) (B := ψ '' hat h (Subtype.val '' U))
        (ψ.isClosedMap _ (hat_closed h (vc _ hWU))) (ψ.isClosedMap _ (hat_closed h (vc _ hUc.isClosed)))
        (by rw [← image_inter ψ.injective]; exact ((hat_inter h hd).image _).isPreconnected)
        (h2.image _ ψ.continuous.continuousOn) (e1.image _ ψ.continuous.continuousOn) (mv (hat_disj h h1)) (mv e4)
        (mem_image_of_mem ψ h3) (mem_image_of_mem ψ h4) (mem_image_of_mem ψ e2) (mem_image_of_mem ψ e3)
      refine ⟨ψ ⁻¹' F, ?_, f2, f3, ?_⟩
      · rw [← ψ.isPreconnected_image, image_preimage_eq _ ψ.surjective]; exact f1
      · rw [hu, hat_union, ← image_union] at *
        rw [disjoint_left] at f4 ⊢
        exact fun z hz hz' => f4 hz (mem_image_of_mem ψ hz')
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  choose W h1 h2 h3 using hc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W (fun x => (h1 x).isOpen) fun x _ => mem_iUnion.2 ⟨x, h2 x⟩
  obtain ⟨E, e1, e2, e3, e4⟩ := key (s.image W) fun V hV => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hV
    exact ⟨h1 x, h3 x⟩
  have hSE : hat h S ⊆ hat h (Subtype.val '' (⋃ V ∈ s.image W, V)) := by
    intro z hz hz'
    refine hz ⟨hz'.1, fun hzS => hz'.2 ⟨⟨_, hzS⟩, ?_, rfl⟩⟩
    obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.1 (hs (mem_univ (⟨_, hzS⟩ : S)))
    exact mem_iUnion₂.2 ⟨W x, Finset.mem_image_of_mem W hx, hx'⟩
  have hE : ∀ z ∈ E, z ∈ dom h ∧ ret h z ∉ S := fun z hz => by
    by_contra hc
    exact disjoint_left.1 e4 hz (hSE hc)
  obtain ⟨P, p1, -, p3, p4⟩ := hP ∅ (empty_subset _) isClosed_empty h0
  refine ⟨ret h '' E, ?_, e1.image _ ((ret_cont h).mono fun z hz => (hE z hz).1), ⟨a, e2, (ret_id h (p1 p3).1).2⟩, ⟨b, e3, (ret_id h (p1 p4).1).2⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨ret_mem h (hE z hz).1, (hE z hz).2⟩
end Ring

/-- Small connected parts have small relatively open and closed neighbourhoods. -/
theorem small_part {X Y : Type*} [TopologicalSpace X] [T2Space X] [MetricSpace Y] {S : Set X} (hS : IsCompact S) {f : X → Y} (hf : ContinuousOn f S)
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ T ⊆ S, IsCompact T → IsPreconnected T → ∀ x ∈ T, ∀ y ∈ T, dist (f x) (f y) ≤ δ) (x : S) :
    ∃ W : Set S, IsClopen W ∧ x ∈ W ∧ ∀ y ∈ W, ∀ z ∈ W, dist (f y) (f z) < 4 * δ := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hg : Continuous fun y : S => f y := continuousOn_iff_continuous_domRestrict.1 hf
  set U : Set S := {y | dist (f x) (f y) < 2 * δ} with hU
  have hUo : IsOpen U := isOpen_lt (continuous_const.dist hg) continuous_const
  have hC : connectedComponent x ⊆ U := by
    intro y hy
    have h1 := hd (Subtype.val '' connectedComponent x) (Subtype.coe_image_subset _ _)
      (isClosed_connectedComponent.isCompact.image continuous_subtype_val)
      (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn) x ⟨x, mem_connectedComponent, rfl⟩ y ⟨y, hy, rfl⟩
    exact h1.trans_lt (by linarith)
  rw [connectedComponent_eq_iInter_isClopen] at hC
  have : Nonempty {s : Set S // IsClopen s ∧ x ∈ s} := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  obtain ⟨W, hW⟩ := exists_subset_nhds_of_compactSpace (V := fun s : {s : Set S // IsClopen s ∧ x ∈ s} => s.val)
    (fun s t => ⟨⟨s.1 ∩ t.1, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩)
    (fun s => s.2.1.isClosed) (hUo.mem_nhdsSet.2 hC)
  refine ⟨W.1, W.2.1, W.2.2, fun y hy z hz => ?_⟩
  have h1 : dist (f x) (f y) < 2 * δ := hW hy
  have h2 : dist (f x) (f z) < 2 * δ := hW hz
  linarith [dist_triangle_left (f y) (f z) (f x)]

end CriticalFK.P2009
#print axioms CriticalFK.P2009.joined_off
#print axioms CriticalFK.P2009.small_part
