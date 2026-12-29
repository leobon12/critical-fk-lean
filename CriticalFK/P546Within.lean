import CriticalFK.S17DefsShortcuts
import Mathlib.Topology.Compactness.SigmaCompact

/-! P546 (K39). A passage input restricted to the walks inside given sets, and the transfer from the edge mesh near
compacts (`S17.LocalEdgeMesh`) to the edge mesh of all walks (`S17.VanishingEdgeMesh`): the sets grow slowly. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P546
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- Only the walks which stay in `Q ω j`. -/
def within (E : PassageData Ω O W) (Q : Ω → ℕ → Set O) : PassageData Ω O W :=
  { E with available := fun ω j w => E.available ω j w ∧ range (E.draw ω j w) ⊆ Q ω j }

variable {E : PassageData Ω O W} {Q : Ω → ℕ → Set O}

theorem within_laws (h : OrderedWalkLaws E) : OrderedWalkLaws (within E Q) := by
  refine ⟨fun ω j w hw => ?_, fun ω j w hw => h.2 ω j w hw.1⟩
  obtain ⟨h0, h1, hp, hr⟩ := h.1 ω j w hw.1
  refine ⟨h0, h1, fun a b hab hb => ?_, ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := hp a b hab hb
    exact ⟨⟨p1, p5.trans hw.2⟩, p2, p3, p4, p5⟩
  · obtain ⟨r1, r2, r3, r4, r5⟩ := hr
    exact ⟨⟨r1, r5.subset.trans hw.2⟩, r2, r3, r4, r5⟩

/-- The range of a walk lies in a set which contains its first point and its edges. -/
theorem range_subset (h : OrderedWalkLaws E) {ω : Ω} {j : ℕ} {w : W j} (hw : E.available ω j w) {S : Set O}
    (h0 : E.draw ω j w 0 ∈ S)
    (he : ∀ a < E.edges ω j w, range (E.draw ω j (E.part j w a (a + 1))) ⊆ S) : range (E.draw ω j w) ⊆ S := by
  obtain ⟨hz, hp⟩ := h.2 ω j w hw
  rintro _ ⟨u, rfl⟩
  rcases Nat.eq_zero_or_pos (E.edges ω j w) with h1 | h1
  · rw [hz h1 u]; exact h0
  · obtain ⟨t, ht, t0, t1, -, hr⟩ := hp h1
    let A : Set (Fin (E.edges ω j w + 1)) := {a | t a ≤ u}
    have hA : (Finset.univ.filter fun a => t a ≤ u).Nonempty := ⟨0, by simp [t0]⟩
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ id hA
    have hau : t a ≤ u := (Finset.mem_filter.1 ha).2
    by_cases hl : a.val < E.edges ω j w
    · have hlt : a < (⟨a.val + 1, Nat.succ_lt_succ hl⟩ : Fin _) := Fin.mk_lt_mk.2 (Nat.lt_succ_self a.val)
      have hu : u ≤ t ⟨a.val + 1, Nat.succ_lt_succ hl⟩ := by
        by_contra hc
        exact absurd (hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 hc).le⟩)) (not_le.2 hlt)
      refine he a.val hl ?_
      have := hr a ⟨a.val + 1, Nat.succ_lt_succ hl⟩ hlt.le
      rw [this]
      exact ⟨u, ⟨hau, hu⟩, rfl⟩
    · have hal : a = Fin.last _ := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 a.2) (not_lt.1 hl))
      have hu1 : u = 1 := le_antisymm u.2.2 (by rw [← t1, ← hal]; exact hau)
      refine he (E.edges ω j w - 1) (by omega) ?_
      have := hr ⟨E.edges ω j w - 1, by omega⟩ (Fin.last _) (Fin.le_last _)
      simp only [Fin.val_last] at this
      rw [show E.edges ω j w - 1 + 1 = E.edges ω j w by omega, this]
      exact ⟨u, ⟨by rw [hu1]; exact unitInterval.le_one' , by rw [t1]; exact unitInterval.le_one'⟩, rfl⟩

theorem within_splicing (h : Splicing E) : Splicing (within E Q) := by
  obtain ⟨hl, hc, hm, hs⟩ := h
  refine ⟨within_laws hl, fun ω j u v hu hv huv => ?_, fun ω j u v hu hv => hm ω j u v hu.1 hv.1,
    fun ω j u g s hu hw => ?_⟩
  · obtain ⟨w, h1, h2, h3, h4, h5, h6⟩ := hc ω j u v hu.1 hv.1 huv
    refine ⟨w, ⟨h1, range_subset hl h1 ?_ fun a ha => ?_⟩, h2, h3, h4, h5, h6⟩
    · have h0 := h3 0 (Nat.zero_le _)
      rw [(hl.1 ω j w h1).1, (hl.1 ω j u hu.1).1] at h0
      rw [h0]
      exact hu.2 ⟨0, rfl⟩
    · by_cases hau : a < E.edges ω j u
      · rw [h5 a hau]
        exact ((hl.1 ω j u hu.1).2.2.1 a (a + 1) (Nat.le_succ a) hau).2.2.2.2.trans hu.2
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hau)
        have hb : b < E.edges ω j v := by omega
        rw [h6 b hb]
        exact ((hl.1 ω j v hv.1).2.2.1 b (b + 1) (Nat.le_succ b) hb).2.2.2.2.trans hv.2
  · obtain ⟨v, h1, h2, h3, h4, h5⟩ := hs ω j u g s hu.1 hw
    exact ⟨v, ⟨h1, h4.trans hu.2⟩, h2, h3, h4, h5⟩

/-- The walks inside one compact have small edges. -/
theorem within_mesh (hl : OrderedWalkLaws E) {ω : Ω} (h : LocalEdgeMesh E ω) {K : Set O} (hK : IsCompact K) :
    VanishingEdgeMesh (within E fun _ _ => K) ω := by
  intro ε hε
  filter_upwards [h K hK ε hε] with j hj w hw a ha
  refine hj w hw.1 a ha ⟨_, ⟨0, rfl⟩, hw.2 ?_⟩
  exact ((hl.1 ω j w hw.1).2.2.1 a (a + 1) (Nat.le_succ a) ha).2.2.2.2 ⟨0, rfl⟩

/-- Sets which contain every compact from some stage on. -/
def Exhausts (Q : Ω → ℕ → Set O) : Prop := ∀ ω, ∀ K : Set O, IsCompact K → ∀ᶠ j in atTop, K ⊆ Q ω j

/-- The compacts may grow so slowly that ALL walks inside them have small edges. -/
theorem exists_near (hl : OrderedWalkLaws E) : ∃ Q : Ω → ℕ → Set O, Exhausts Q ∧
    ∀ ω, LocalEdgeMesh E ω → VanishingEdgeMesh (within E Q) ω := by
  have key : ∀ ω, ∃ Q : ℕ → Set O, (∀ K : Set O, IsCompact K → ∀ᶠ j in atTop, K ⊆ Q j) ∧
      (LocalEdgeMesh E ω → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ w, E.available ω j w →
        range (E.draw ω j w) ⊆ Q j → ∀ a < E.edges ω j w, ∀ s t : unitInterval,
          dist (E.draw ω j (E.part j w a (a + 1)) s) (E.draw ω j (E.part j w a (a + 1)) t) ≤ ε) := by
    intro ω
    by_cases h : LocalEdgeMesh E ω
    swap
    · exact ⟨fun _ => univ, fun K _ => Eventually.of_forall fun _ => subset_univ K, fun h' => absurd h' h⟩
    have : LocallyCompactSpace O := O.2.locallyCompactSpace
    let X : CompactExhaustion O := default
    let P : ℕ → ℕ → Prop := fun j m => ∀ w, E.available ω j w → ∀ a < E.edges ω j w,
      (range (E.draw ω j (E.part j w a (a + 1))) ∩ X m).Nonempty → ∀ s t : unitInterval,
        dist (E.draw ω j (E.part j w a (a + 1)) s) (E.draw ω j (E.part j w a (a + 1)) t) ≤ 1 / ((m : ℝ) + 1)
    have hP : ∀ m, ∀ᶠ j in atTop, m ≤ Nat.findGreatest (P j) j ∧ P j (Nat.findGreatest (P j) j) := by
      intro m
      filter_upwards [h (X m) (X.isCompact m) (1 / ((m : ℝ) + 1)) (by positivity), eventually_ge_atTop m] with j hj hm
      exact ⟨Nat.le_findGreatest hm hj, Nat.findGreatest_spec (P := P j) hm hj⟩
    refine ⟨fun j => X (Nat.findGreatest (P j) j), fun K hK => ?_, fun _ ε hε => ?_⟩
    · obtain ⟨m, hm⟩ := X.exists_superset_of_isCompact hK
      filter_upwards [hP m] with j hj
      exact hm.trans (X.subset hj.1)
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      filter_upwards [hP m] with j hj w hw hQ a ha s t
      refine (hj.2 w hw a ha ⟨_, ⟨0, rfl⟩, hQ ?_⟩ s t).trans (le_trans ?_ hm.le)
      · exact ((hl.1 ω j w hw).2.2.1 a (a + 1) (Nat.le_succ a) ha).2.2.2.2 ⟨0, rfl⟩
      · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj.1)
  choose Q h1 h2 using key
  exact ⟨Q, h1, fun ω h ε hε => (h2 ω h ε hε).mono fun j hj w hw => hj w hw.1 hw.2⟩

end CriticalFK.P546
