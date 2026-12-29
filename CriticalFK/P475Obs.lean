import CriticalFK.P475Nmap
import CriticalFK.P475Laws
import CriticalFK.P475Cut

/-! P475: **what a station knows about the ancestors**: their length paths and the jump address. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (branchPath cutReadout CriticalBranch CornerPath Node RecursiveInput cutIndex freshTreeUniforms)
open S44 (levelLaw critLaw)

variable {μ : Measure S05.D} [IsFiniteMeasure μ] {c : ℝ} {u : Node}

section Gen
variable {pk : Pick}

/-- The event is seen in the past of the station. -/
def Stn.Obs (S : Stn pk μ c u) (T : Set RecursiveInput) : Prop := ∃ A : Set S.Ω, MeasurableSet A ∧ ∀ᵐ w ∂(Lw μ c).restrict S.E, w ∈ T ↔ S.X w ∈ A

/-- The function is seen in the past of the station. -/
def Stn.ObsF (S : Stn pk μ c u) {Y : Type} [MeasurableSpace Y] (f : RecursiveInput → Y) : Prop :=
  ∃ g : S.Ω → Y, Measurable g ∧ ∀ᵐ w ∂(Lw μ c).restrict S.E, f w = g (S.X w)

omit [IsFiniteMeasure μ] in
theorem Stn.X_law (S : Stn pk μ c u) : MeasurePreserving S.X ((Lw μ c).restrict S.E) S.κ := by
  have := level_prob S.b
  exact measurePreserving_fst.comp S.law

omit [IsFiniteMeasure μ] in
theorem Stn.Obs.inter {S : Stn pk μ c u} {T T' : Set RecursiveInput} (h : S.Obs T) (h' : S.Obs T') : S.Obs (T ∩ T') := by
  obtain ⟨A, mA, hA⟩ := h
  obtain ⟨A', mA', hA'⟩ := h'
  refine ⟨A ∩ A', mA.inter mA', ?_⟩
  filter_upwards [hA, hA'] with w a b
  exact and_congr a b

omit [IsFiniteMeasure μ] in
theorem Stn.obs_empty (S : Stn pk μ c u) : S.Obs ∅ := ⟨∅, MeasurableSet.empty, ae_of_all _ fun _ => Iff.rfl⟩

omit [IsFiniteMeasure μ] in
theorem Stn.obs_univ (S : Stn pk μ c u) : S.Obs univ := ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩⟩

omit [IsFiniteMeasure μ] in
theorem Stn.ObsF.pre {S : Stn pk μ c u} {Y : Type} [MeasurableSpace Y] {f : RecursiveInput → Y} (h : S.ObsF f) {B : Set Y} (mB : MeasurableSet B) :
    S.Obs (f ⁻¹' B) := by
  obtain ⟨g, mg, hg⟩ := h
  exact ⟨g ⁻¹' B, mg mB, hg.mono fun w hw => by rw [mem_preimage, mem_preimage, hw]⟩

omit [IsFiniteMeasure μ] in
theorem Stn.ObsF.pi {S : Stn pk μ c u} {n : ℕ} {Y : Type} [MeasurableSpace Y] {f : Fin n → RecursiveInput → Y} (h : ∀ i, S.ObsF (f i)) :
    S.ObsF fun w i => f i w := by
  choose g mg hg using h
  refine ⟨fun x i => g i x, measurable_pi_iff.2 mg, ?_⟩
  filter_upwards [ae_all_iff.2 hg] with w hw
  exact funext hw

end Gen

omit [IsFiniteMeasure μ] in
/-- The branch of an ancestor. -/
theorem Stn.anc (S : Stn byNum μ c u) {i : ℕ} (hi : i < u.length) : ∃ G : S.Ω → Cs, Measurable G ∧ Adm (S.κ.map G) ∧
    ∀ᵐ w ∂(Lw μ c).restrict S.E, nbr c (u.take i) w = cutReadout 2 (G (S.X w)) := by
  obtain ⟨G, mG, hA, hG⟩ := S.hist i hi
  refine ⟨G, mG, hA, hG.mono fun w hw => ?_⟩
  obtain ⟨st, h1, h2⟩ := hw
  rw [nbr_some c h1, h2]

theorem Stn.obs_path (S : Stn byNum μ c u) (I : Inp) {i : ℕ} (hi : i < u.length) : S.ObsF fun w => branchPath (nbr c (u.take i) w) := by
  obtain ⟨G, mG, ⟨ρ1, μ1, i1, i2, i3, i4, i5⟩, hG⟩ := S.anc hi
  have m1 : AEMeasurable (fun x => branchPath (cutReadout 2 (G x))) S.κ :=
    AEMeasurable.comp_measurable (g := fun p => branchPath (cutReadout 2 p)) ((path_ae I (mkd_marks (i4.ok i3))).mono_ac i5) mG
  obtain ⟨g, mg, hg⟩ := m1
  refine ⟨g, mg, ?_⟩
  filter_upwards [hG, S.X_law.quasiMeasurePreserving.ae hg] with w a b
  rw [a]; exact b

theorem Stn.obs_index (S : Stn byNum μ c u) (I : Inp) {i : ℕ} (hi : i < u.length) (k n : ℕ) :
    S.Obs {w | cutIndex (nbr c (u.take i) w) k = some n} := by
  obtain ⟨G, mG, ⟨ρ1, μ1, i1, i2, i3, i4, i5⟩, hG⟩ := S.anc hi
  have m1 : NullMeasurableSet (G ⁻¹' {p : Cs | cutIndex (cutReadout 2 p) k = some n}) S.κ :=
    ((index_null I.map (mkd_marks (i4.ok i3)) k n).mono_ac i5).preimage ⟨mG, Measure.AbsolutelyContinuous.rfl⟩
  obtain ⟨A, -, mA, hA⟩ := m1.exists_measurable_superset_ae_eq
  refine ⟨A, mA, ?_⟩
  filter_upwards [hG, S.X_law.quasiMeasurePreserving.ae hA] with w a b
  show cutIndex (nbr c (u.take i) w) k = some n ↔ _
  rw [a]
  exact (iff_of_eq b).symm

/-! ## The address -/

theorem jnode_split {a : List ℕ} {k : ℕ} {v : Node} {w : RecursiveInput} : jnode c (a ++ [k]) w = some v ↔
    ∃ v0 n, v = v0 ++ [n] ∧ jnode c a w = some v0 ∧ cutIndex (nbr c v0 w) k = some n := by
  rw [jnode_snoc, Option.bind_eq_some_iff]
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨v0, h1, n, h2, h3⟩; exact ⟨v0, n, h3.symm, h1, h2⟩
  · rintro ⟨v0, n, h3, h1, h2⟩; exact ⟨v0, h1, n, h2, h3.symm⟩

/-- The nodes of the strict ancestors. -/
theorem jnode_take {w : RecursiveInput} (a : List ℕ) : ∀ v, jnode c a w = some v → v.length = a.length ∧ ∀ k, jnode c (a.take k) w = some (v.take k) := by
  induction a using List.reverseRecOn with
  | nil =>
    intro v h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, fun k => by simp only [List.take_nil]; exact h⟩
  | append_singleton a k0 ih =>
    intro v h
    obtain ⟨v0, n, rfl, h1, -⟩ := jnode_split.1 h
    obtain ⟨e, h3⟩ := ih v0 h1
    refine ⟨by simp [e], fun k => ?_⟩
    rcases Nat.lt_or_ge a.length k with hk | hk
    · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]; exact h
    · rw [List.take_append_of_le_length hk, List.take_append_of_le_length (by omega)]; exact h3 k

/-- **The address is seen in the past.** -/
theorem Stn.obs_node (S : Stn byNum μ c u) (I : Inp) (a : List ℕ) : ∀ v : Node, v <+: u → S.Obs {w | jnode c a w = some v} := by
  induction a using List.reverseRecOn with
  | nil =>
    intro v _
    by_cases h : v = []
    · subst h
      convert S.obs_univ using 1
      exact eq_univ_of_forall fun w => rfl
    · convert S.obs_empty using 1
      exact eq_empty_of_forall_notMem fun w hw => h (Option.some.inj hw).symm
  | append_singleton a k ih =>
    intro v hv
    rcases List.eq_nil_or_concat v with rfl | ⟨v0, n, rfl⟩
    · convert S.obs_empty using 1
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨v0, n, h, -⟩ := jnode_split.1 hw
      simp at h
    · rw [List.concat_eq_append] at hv ⊢
      have h0 : v0 <+: u := (List.prefix_append v0 [n]).trans hv
      have hl : v0.length < u.length := by have := hv.length_le; simp at this; omega
      have e : v0 = u.take v0.length := List.prefix_iff_eq_take.1 h0
      convert (ih v0 h0).inter (S.obs_index I hl k n) using 1
      ext w
      rw [← e]
      show jnode c (a ++ [k]) w = some (v0 ++ [n]) ↔ jnode c a w = some v0 ∧ cutIndex (nbr c v0 w) k = some n
      rw [jnode_split]
      constructor
      · rintro ⟨v1, n1, h1, h2, h3⟩
        obtain ⟨rfl, h4⟩ := List.append_inj' h1 rfl
        obtain rfl := List.singleton_inj.1 h4
        exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩; exact ⟨v0, n, rfl, h2, h3⟩

end CriticalFK.P475
