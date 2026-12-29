import CriticalFK.P221Support
import CriticalFK.P220Corr

/-! Recovering actual wall sublevels from supported arc profiles. The open
observation set must lie inside the protected set; `ShieldAt` alone does
not say that a shield's `inside` is open. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

def wallSublevel (d : DepthReader) (J : S10.AuxiliaryField) (root : ℕ)
    (origin n : ℤ) : Set Sph :=
  ⋃ i : ℕ, ⋃ (_ : d (comparisonWalls J) root i < ⊤ ∧
    ((d (comparisonWalls J) root i).toNat : ℤ) - origin ≤ n),
      wallTrace (comparisonWalls J) i

theorem localArcDepth_attained {d : DepthReader} {J : S10.AuxiliaryField}
    {root : ℕ} {a : DirectedPortion} (ha : localArcDepth d J root a < ⊤) :
    ∃ i, a.Nontrivial ∧ a.trace ⊆ wallTrace (comparisonWalls J) i ∧
      d (comparisonWalls J) root i = localArcDepth d J root a := by
  have hn : Nonempty {i : ℕ // a.Nontrivial ∧
      a.trace ⊆ wallTrace (comparisonWalls J) i} := by
    obtain ⟨i, _⟩ := iInf_lt_iff.mp ha
    exact ⟨i⟩
  obtain ⟨i, hi⟩ := ENat.exists_eq_iInf
    (fun i : {i : ℕ // a.Nontrivial ∧ a.trace ⊆ wallTrace (comparisonWalls J) i} =>
      d (comparisonWalls J) root i.val)
  exact ⟨i.val, i.property.1, i.property.2, hi⟩

theorem supported_arc_union_eq_wallSublevel {d : DepthReader} {J : ExtensionArray}
    {roots : ℕ → ℕ} {H : SharedShield} (origins : ℕ → ℤ) (s : ℕ) (n : ℤ)
    (hsimple : ∀ i W, comparisonWalls (J s) i = some W → W.loop.IsSimple)
    {O : Set Sph} (hO : IsOpen O) (hOH : O ⊆ H.inside) :
    (⋃ a : DirectedPortion,
      ⋃ (_ : ∃ k, supportedArcProfile d J roots H origins s a = some k ∧ k ≤ n),
        a.trace) ∩ O = wallSublevel d (J s) (roots s) (origins s) n ∩ O := by
  ext z
  constructor
  · rintro ⟨hz, hzO⟩
    obtain ⟨a, ⟨k, hk, hkn⟩, hza⟩ := mem_iUnion₂.mp hz
    unfold supportedArcProfile at hk
    split_ifs at hk with ha
    · obtain ⟨i, _, hai, hi⟩ := localArcDepth_attained ha.2.2
      refine ⟨mem_iUnion₂.mpr ⟨i, ⟨hi ▸ ha.2.2, ?_⟩, hai hza⟩, hzO⟩
      rw [hi, Option.some.inj hk]
      exact hkn
  · rintro ⟨hz, hzO⟩
    obtain ⟨i, ⟨hfin, hbound⟩, hzi⟩ := mem_iUnion₂.mp hz
    obtain ⟨W, hi, ht⟩ := P220.wallTrace_some hzi
    obtain ⟨a, ha, hza, hai⟩ := P220.small_portion (hsimple i W hi) (ht ▸ hzi) hO hzO
    have hat : a.trace ⊆ wallTrace (comparisonWalls (J s)) i :=
      ht ▸ fun x hx => (hai hx).1
    have hle : localArcDepth d (J s) (roots s) a ≤ d (comparisonWalls (J s)) (roots s) i :=
      iInf_le _ (⟨i, ha, hat⟩ : {j : ℕ // a.Nontrivial ∧
        a.trace ⊆ wallTrace (comparisonWalls (J s)) j})
    have haf := hle.trans_lt hfin
    have hnat := ENat.toNat_le_toNat hle (ne_of_lt hfin)
    have hzbound : ((localArcDepth d (J s) (roots s) a).toNat : ℤ) - origins s ≤ n := by
      exact (sub_le_sub_right (Int.ofNat_le.mpr hnat) _).trans hbound
    refine ⟨mem_iUnion₂.mpr ⟨a, ⟨_, ?_, hzbound⟩, hza⟩, hzO⟩
    exact ite_eq_left ⟨ha, fun x hx => hOH (hai hx).2, haf⟩

theorem closure_eq_on_open {X : Type*} [TopologicalSpace X]
    {A B O : Set X} (hO : IsOpen O) (he : A ∩ O = B ∩ O) :
    closure A ∩ O = closure B ∩ O := by
  have go : ∀ A B : Set X, A ∩ O = B ∩ O → closure A ∩ O ⊆ closure B ∩ O := by
    intro A B he x hx
    refine ⟨mem_closure_iff.mpr (fun V hV hxV => ?_), hx.2⟩
    obtain ⟨y, ⟨hyV, hyO⟩, hyA⟩ := mem_closure_iff.mp hx.1
      (V ∩ O) (hV.inter hO) ⟨hxV, hx.2⟩
    exact ⟨y, hyV, ((Set.ext_iff.mp he y).mp ⟨hyA, hyO⟩).1⟩
  exact Subset.antisymm (go A B he) (go B A he.symm)

theorem supported_sublevels_eq_wallSublevel {d : DepthReader} {J : ExtensionArray}
    {roots : ℕ → ℕ} {H : SharedShield} (origins : ℕ → ℤ) (s : ℕ) (n : ℤ)
    (hsimple : ∀ i W, comparisonWalls (J s) i = some W → W.loop.IsSimple)
    {O : Set Sph} (hO : IsOpen O) (hOH : O ⊆ H.inside) :
    arcSublevelsFromProfile (supportedArcProfile d J roots H origins s) n ∩ O =
      closure (wallSublevel d (J s) (roots s) (origins s) n) ∩ O :=
  closure_eq_on_open hO
    (supported_arc_union_eq_wallSublevel origins s n hsimple hO hOH)

/-- Finiteness is for the entire history of closed sublevels, jointly over
all integer cutoffs; it is not merely finiteness at each cutoff. -/
theorem finite_local_wallSublevels {d : DepthReader} {J : ExtensionArray}
    {roots : ℕ → ℕ} {H : SharedShield} (hr : RelativeArraysWithSupport d J roots H)
    (hsimple : ∀ s i W, comparisonWalls (J s) i = some W → W.loop.IsSimple)
    {O : Set Sph} (hO : IsOpen O) (hOH : O ⊆ H.inside) :
    ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
      (range (fun s n => closure
        (wallSublevel d (J s) (roots s) (origins s) n) ∩ O)).Finite := by
  obtain ⟨origins, heven, hf⟩ := finite_supportedArcSublevels hr
  refine ⟨origins, heven, ?_⟩
  apply (hf.image (fun f : ℤ → Set Sph => fun n => f n ∩ O)).subset
  rintro _ ⟨s, rfl⟩
  refine ⟨_, ⟨s, rfl⟩, funext (fun n => ?_)⟩
  exact supported_sublevels_eq_wallSublevel origins s n (hsimple s) hO hOH

end CriticalFK.P221
