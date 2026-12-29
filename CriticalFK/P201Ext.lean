import CriticalFK.P201TrLaw
import CriticalFK.P201Null
import CriticalFK.P201Dir

/-! P201: exterior windows: existence, uniqueness and monotonicity from the disc. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Bornology IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

/-- Existence for bounded simply connected domains. -/
def BddEx : Prop := ∀ U : Window, P25.BoundedDisk U → ∀ c a b : ℝ, 0 < a → 0 < b → 2 * heightGap ≤ a + b →
  ∃ F : Fld U → Layer, TwoValuedMap U c a b F

variable {D U : Window} {q : ℂ} {f g : ℂ → ℂ} {c a b : ℝ}

/-- The map of the exterior window. -/
def ex (P : Punct D U q f g) (E : Fld U → Fld D) (F : Fld D → Layer) : Fld U → Layer :=
  fun h => tr D U (pn D q) U f g (F (E h))

theorem graph_pair {c a b : ℝ} {F : Fld D → Layer} (hF : TwoValuedMap D c a b F) {p : Fld D → Layer → Prop}
    (h : ∀ᵐ x ∂(gffLaw D fun _ => c).map (fun k => (k, F k)), p x.1 x.2) :
    ∀ᵐ k ∂gffLaw D (fun _ => c), p k (F k) :=
  ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable h

section
variable (P : Punct D U q f g) (hU : IsDirichletDomain U) {E : Fld U → Fld D} (hE : Measurable E)
  (hEk : ∀ᵐ k ∂gffLaw D (fun _ => c), E (rf P k) = k) (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b)
  {F : Fld D → Layer} (hF : TwoValuedMap D c a b F)

include hU hE hEk in
/-- Almost sure statements about the disc, read in the exterior window. -/
theorem pull_ae {p : Fld D → Prop} (h : ∀ᵐ k ∂gffLaw D (fun _ => c), p k) :
    ∀ᵐ l ∂gffLaw U (fun _ => c), p (E l) := by
  obtain ⟨-, k2⟩ := inv_ae P hU hE hEk
  rw [← k2] at h
  exact ae_of_ae_map hE.aemeasurable h

include P ha hb hF in
theorem miss : ∀ᵐ k ∂gffLaw D (fun _ => c), q ∉ (F k).trace :=
  graph_pair hF (p := fun _ A => q ∉ A.trace) (point_null P.dir ha hb hF.2 P.qD)

include hU hE hEk ha hb hF in
theorem ex_map : TwoValuedMap U c a b (ex P E F) := by
  obtain ⟨k1, k2⟩ := inv_ae P hU hE hEk
  refine ⟨(meas_tr P.toU).comp (hF.1.comp hE), ?_⟩
  have h1 := coup_toU P hU hF.2 (point_null P.dir ha hb hF.2 P.qD)
  have hp : Measurable fun k : Fld D => (k, F k) := measurable_id.prodMk hF.1
  have e : ((gffLaw D fun _ => c).map fun k => (k, F k)).map
      (fun x => (rf P x.1, tr D U (pn D q) U f g x.2)) = (gffLaw U fun _ => c).map fun h => (h, ex P E F h) := by
    have hm : Measurable fun x : Fld D × Layer => (rf P x.1, tr D U (pn D q) U f g x.2) :=
      ((meas_rf P).comp measurable_fst).prodMk ((meas_tr P.toU).comp measurable_snd)
    rw [Measure.map_map hm hp, ← k2, Measure.map_map (hm.comp hp) hE]
    refine Measure.map_congr ?_
    filter_upwards [k1] with l hl
    show (rf P (E l), tr D U (pn D q) U f g (F (E l))) = (l, ex P E F l)
    rw [hl]; rfl
  rwa [e] at h1

include hU hE hEk ha hb hab hF in
theorem ex_uniq : Uniq U c a b (ex P E F) := by
  intro Q hQ
  have h1 := coup_toD P hU hE hEk hQ
  have hm : Measurable fun x : Fld U × Layer => (E x.1, tr U D U (pn D q) g f x.2) :=
    (hE.comp measurable_fst).prodMk ((meas_tr P.toD).comp measurable_snd)
  have h2 := ae_of_ae_map hm.aemeasurable (P25.unique D P.dir c a b ha hb hab F hF _ h1)
  filter_upwards [h2, hQ.2.2.1] with x hx hv
  have hv' := (validLayer_iff U x.2).1 hv.1
  exact tr_round P.toD P.toU hv'.1 hv'.2 hx.1.symm hx.2

include hU hE hEk ha hb hF in
theorem ex_ring : ∀ᵐ l ∂gffLaw U (fun _ => c), Ring (off U (ex P E F l)) := by
  refine pull_ae P hU hE hEk (p := fun k => Ring (off U (tr D U (pn D q) U f g (F k)))) ?_
  filter_upwards [miss P ha hb hF, graph_pair hF (p := fun _ A => IsConnected (A.trace ∪ (points D)ᶜ))
    (hF.2.2.2.1.mono fun x hx => hx.2.2.1)] with k h1 h2 using P.ring h1 h2

end

theorem tr_mono (P : Punct D U q f g) {A B : Layer} (h : A.trace ⊆ B.trace) :
    (tr D U (pn D q) U f g A).trace ⊆ (tr D U (pn D q) U f g B).trace :=
  union_subset_union_left _ (closure_mono (image_mono (inter_subset_inter_left _ h)))

/-- **All Dirichlet windows.** -/
theorem all_windows (H : BddEx) (U : Window) (hU : IsDirichletDomain U) (c : ℝ) :
    ∃ F : ℝ → ℝ → Fld U → Layer,
      (∀ a b, Off a b → TwoValuedMap U c a b (F a b) ∧ Uniq U c a b (F a b) ∧
        ∀ᵐ h ∂gffLaw U (fun _ => c), Ring (off U (F a b h))) ∧
      ∀ a b a' b', Off a b → a ≤ a' → b ≤ b' →
        ∀ᵐ h ∂gffLaw U (fun _ => c), (F a b h).trace ⊆ (F a' b' h).trace := by
  have key : ∀ W : Window, P25.BoundedDisk W → ∃ F : ℝ → ℝ → Fld W → Layer,
      ∀ a b, Off a b → TwoValuedMap W c a b (F a b) := fun W hW => by
    refine ⟨fun a b => if h : Off a b then Classical.choose (H W hW c a b h.1 h.2.1 h.2.2) else fun _ => emptyLayer,
      fun a b h => ?_⟩
    simp only [dite_eq_left h]
    exact Classical.choose_spec (H W hW c a b h.1 h.2.1 h.2.2)
  have hOff : ∀ {a b a' b' : ℝ}, Off a b → a ≤ a' → b ≤ b' → Off a' b' := fun h h1 h2 =>
    ⟨h.1.trans_le h1, h.2.1.trans_le h2, h.2.2.trans (add_le_add h1 h2)⟩
  rcases hU with hb | he
  · obtain ⟨F, hF⟩ := key U hb
    refine ⟨F, fun a b h => ⟨hF a b h, P25.unique U hb c a b h.1 h.2.1 h.2.2 _ (hF a b h), ?_⟩,
      fun a b a' b' h h1 h2 => P25.monotone U hb c a b a' b' h.1 h.2.1 h.2.2 h1 h2 _ _ (hF a b h)
        (hF a' b' (hOff h h1 h2))⟩
    filter_upwards [graph_pair (hF a b h) (p := fun _ A => IsConnected (A.trace ∪ (points U)ᶜ))
      ((hF a b h).2.2.2.1.mono fun x hx => hx.2.2.1)] with k hk
    refine ⟨?_, Or.inl (hb.2.subset (off_le _ _))⟩
    rw [off_compl]; exact hk
  · obtain ⟨D, q, f, g, P⟩ := exists_punct he
    have hU' : IsDirichletDomain U := Or.inr he
    obtain ⟨F, hF⟩ := key D P.dir
    obtain ⟨E, hE, hEk⟩ := exists_inv P c
    refine ⟨fun a b => ex P E (F a b), fun a b h => ⟨ex_map P hU' hE hEk h.1 h.2.1 (hF a b h),
      ex_uniq P hU' hE hEk h.1 h.2.1 h.2.2 (hF a b h), ex_ring P hU' hE hEk h.1 h.2.1 (hF a b h)⟩,
      fun a b a' b' h h1 h2 => ?_⟩
    have h3 := P25.monotone D P.dir c a b a' b' h.1 h.2.1 h.2.2 h1 h2 _ _ (hF a b h) (hF a' b' (hOff h h1 h2))
    exact (pull_ae P hU' hE hEk (p := fun k => (F a b k).trace ⊆ (F a' b' k).trace) h3).mono
      fun l hl => tr_mono P hl

/-- **The family of p. 86**, for all Dirichlet windows. -/
theorem family (H : BddEx) : TwoValuedFamilySpec twoValuedFamily := by
  refine Classical.epsilon_spec (exists_family (fun U hU c a b hab => ?_) meas_dirichlet fun U hU =>
    P202.admissible_of_dirichlet hU)
  obtain ⟨F, hF, -⟩ := all_windows H U hU c
  exact ⟨F a b, hF a b hab⟩

end CriticalFK.P201
