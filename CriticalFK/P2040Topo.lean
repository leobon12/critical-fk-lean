import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Lattice

/-! P2040, part 1, topology only. Two open sets which are the same in a window and whose points near and in the window hang together in the same way outside of a closed set have the same
components there (`glue`). For a fixed trace in a window N there are only finitely many ways of hanging together, if only finitely many components in N lead out of N (`Tame`, `ways_finite`). -/
set_option autoImplicit false
open Set Topology
namespace CriticalFK.P2040

variable {X : Type*} [TopologicalSpace X]

/-- A is a component of F. -/
def IsComp (A F : Set X) : Prop := ∃ x ∈ F, A = connectedComponentIn F x

/-- y and y' lie in one component of F. -/
def Linked (F : Set X) (y y' : X) : Prop := y ∈ F ∧ y' ∈ connectedComponentIn F y

theorem Linked.right {F : Set X} {y y' : X} (h : Linked F y y') : y' ∈ F := connectedComponentIn_subset _ _ h.2

theorem Linked.symm {F : Set X} {y y' : X} (h : Linked F y y') : Linked F y' y :=
  ⟨h.right, by rw [← connectedComponentIn_eq h.2]; exact mem_connectedComponentIn h.1⟩

theorem Linked.trans {F : Set X} {x y z : X} (h : Linked F x y) (h' : Linked F y z) : Linked F x z :=
  ⟨h.1, by rw [connectedComponentIn_eq h.2]; exact h'.2⟩

theorem Linked.mono {F F' : Set X} (hF : F ⊆ F') {x y : X} (h : Linked F x y) : Linked F' x y :=
  ⟨hF h.1, connectedComponentIn_mono _ hF h.2⟩

theorem Linked.refl {F : Set X} {x : X} (h : x ∈ F) : Linked F x x := ⟨h, mem_connectedComponentIn h⟩

theorem Linked.of_conn {F S : Set X} (hS : IsPreconnected S) (hF : S ⊆ F) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : Linked F x y :=
  ⟨hF hx, hS.subset_connectedComponentIn hx hF hy⟩

theorem IsComp.sub {A F : Set X} (h : IsComp A F) : A ⊆ F := by obtain ⟨x, -, rfl⟩ := h; exact connectedComponentIn_subset _ _
theorem IsComp.conn {A F : Set X} (h : IsComp A F) : IsPreconnected A := by obtain ⟨x, -, rfl⟩ := h; exact isPreconnected_connectedComponentIn
theorem IsComp.nonempty {A F : Set X} (h : IsComp A F) : A.Nonempty := by obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, mem_connectedComponentIn hx⟩
theorem IsComp.eq_of_mem {A F : Set X} (h : IsComp A F) {y : X} (hy : y ∈ A) : A = connectedComponentIn F y := by
  obtain ⟨x, -, rfl⟩ := h; exact connectedComponentIn_eq hy
theorem IsComp.open [LocallyConnectedSpace X] {A F : Set X} (h : IsComp A F) (hF : IsOpen F) : IsOpen A := by
  obtain ⟨x, -, rfl⟩ := h; exact hF.connectedComponentIn
theorem IsComp.linked {A F : Set X} (h : IsComp A F) {x y : X} (hx : x ∈ A) (hy : y ∈ A) : Linked F x y := Linked.of_conn h.conn h.sub hx hy

/-- An open set A whose closure lies in V is not enlarged by a connected set which has the same points in V. -/
theorem same_inside {A A' V : Set X} (hA : IsOpen A) (hc : closure A ⊆ V) (h' : IsPreconnected A') (hn : A.Nonempty) (e : A' ∩ V = A ∩ V) : A' = A := by
  have h1 : A ⊆ A' := fun z hz => (e.symm.subset ⟨hz, hc (subset_closure hz)⟩).1
  refine Subset.antisymm ?_ h1
  refine h'.subset_left_of_subset_union hA isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) ?_
  · by_cases hk : z ∈ closure A
    · exact Or.inl (e.subset ⟨hz, hc hk⟩).1
    · exact Or.inr hk
  · obtain ⟨z, hz⟩ := hn; exact ⟨z, h1 hz, hz⟩

section glue
variable [LocallyConnectedSpace X] {Fs Ft Ωs Ωt Λ C D O W : Set X}

/-- **Gluing.** Fs and Ft are the same in O ∪ W; outside of C ⊆ D ⊆ O points of (O ∪ W) \ D which hang together in Ωs hang together in Ωt. Then a component of Fs which meets O
has in O ∪ W no more points than the component of Ft of the same point. -/
theorem glue_sub (hFs : IsOpen Fs) (hO : IsOpen O) (hD : IsClosed D) (hCD : C ⊆ D) (hDO : D ⊆ O) (hΛ : Λ ⊆ C)
    (es : Fs = Ωs \ Λ) (et : Ft = Ωt \ Λ) (same : Fs ∩ (O ∪ W) = Ft ∩ (O ∪ W))
    (rel : ∀ y ∈ (O ∪ W) \ D, ∀ y' ∈ (O ∪ W) \ D, Linked (Ωs \ C) y y' → Linked (Ωt \ C) y y') {a : X} (haO : a ∈ O) (ha : a ∈ Fs) :
    connectedComponentIn Fs a ∩ (O ∪ W) ⊆ connectedComponentIn Ft a := by
  set A := connectedComponentIn Fs a with hA
  set A' := connectedComponentIn Ft a with hA'
  have hAo : IsOpen A := hFs.connectedComponentIn
  have hAF : A ⊆ Fs := connectedComponentIn_subset _ _
  have inT : ∀ {z}, z ∈ Fs → z ∈ O → z ∈ Ft := fun h1 h2 => (same.subset ⟨h1, Or.inl h2⟩).1
  have haT : a ∈ Ft := inT ha haO
  have tsub : Ωt \ C ⊆ Ft := by rw [et]; exact sdiff_subset_sdiff_right hΛ
  have ssub : ∀ {z}, z ∈ Fs → z ∉ D → z ∈ Ωs \ C := fun h1 h2 => ⟨(es.subset h1).1, fun h => h2 (hCD h)⟩
  have step : ∀ {y y'}, y ∈ A' → Linked Ft y y' → y' ∈ A' := fun h1 h2 => by rw [hA', connectedComponentIn_eq h1]; exact h2.2
  let S : X → Prop := fun y => ∀ y' ∈ (O ∪ W) \ D, Linked (Ωs \ C) y y' → y' ∈ A'
  let G : Set X := {y | y ∈ A ∧ (y ∈ O → y ∈ A') ∧ (y ∉ D → S y)}
  have k1 : ∀ {z}, z ∈ O → z ∈ A' → z ∉ D → S z := fun h1 h2 h3 y' hy' hl => step h2 ((rel _ ⟨Or.inl h1, h3⟩ _ hy' hl).mono tsub)
  have loc : ∀ y ∈ A, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ A ∧ ∀ z ∈ V, (z ∈ G ↔ y ∈ G) := by
    intro y hy
    by_cases hyD : y ∈ D
    · have hyO := hDO hyD
      have hyA : y ∈ A ∩ O := ⟨hy, hyO⟩
      refine ⟨connectedComponentIn (A ∩ O) y, (hAo.inter hO).connectedComponentIn, mem_connectedComponentIn hyA, (connectedComponentIn_subset _ _).trans inter_subset_left, ?_⟩
      have key : ∀ z ∈ connectedComponentIn (A ∩ O) y, (z ∈ G ↔ z ∈ A') := fun z hz => by
        have hz' := connectedComponentIn_subset _ _ hz
        exact ⟨fun h => h.2.1 hz'.2, fun h => ⟨hz'.1, fun _ => h, fun h3 => k1 hz'.2 h h3⟩⟩
      intro z hz
      have hl : Linked Ft y z := Linked.of_conn isPreconnected_connectedComponentIn (fun v hv => by
        have := connectedComponentIn_subset _ _ hv; exact inT (hAF this.1) this.2) (mem_connectedComponentIn hyA) hz
      rw [key z hz, key y (mem_connectedComponentIn hyA)]
      exact ⟨fun h => step h hl.symm, fun h => step h hl⟩
    · have hy' : y ∈ A ∩ Dᶜ := ⟨hy, hyD⟩
      refine ⟨connectedComponentIn (A ∩ Dᶜ) y, (hAo.inter hD.isOpen_compl).connectedComponentIn, mem_connectedComponentIn hy', (connectedComponentIn_subset _ _).trans inter_subset_left, ?_⟩
      have key : ∀ z ∈ connectedComponentIn (A ∩ Dᶜ) y, (z ∈ G ↔ S z) := fun z hz => by
        have hz' := connectedComponentIn_subset _ _ hz
        exact ⟨fun h => h.2.2 hz'.2, fun (h : ∀ y' ∈ (O ∪ W) \ D, Linked (Ωs \ C) z y' → y' ∈ A') => ⟨hz'.1, fun hO => h z ⟨Or.inl hO, hz'.2⟩ (Linked.refl (ssub (hAF hz'.1) hz'.2)), fun _ => h⟩⟩
      intro z hz
      have hl : Linked (Ωs \ C) y z := Linked.of_conn isPreconnected_connectedComponentIn (fun v hv => by
        have := connectedComponentIn_subset _ _ hv; exact ssub (hAF this.1) this.2) (mem_connectedComponentIn hy') hz
      rw [key z hz, key y (mem_connectedComponentIn hy')]
      exact ⟨fun h y' h1 h2 => h y' h1 (hl.symm.trans h2), fun h y' h1 h2 => h y' h1 (hl.trans h2)⟩
  have haG : a ∈ G := by
    have h1 : a ∈ A' := mem_connectedComponentIn haT
    exact ⟨mem_connectedComponentIn ha, fun _ => h1, fun h3 => k1 haO h1 h3⟩
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨V, v1, v2, -, v4⟩ := loc y hy.1
    exact Filter.mem_of_superset (v1.mem_nhds v2) fun z hz => (v4 z hz).2 hy
  have hG' : IsOpen (A \ G) := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨V, v1, v2, v3, v4⟩ := loc y hy.1
    exact Filter.mem_of_superset (v1.mem_nhds v2) fun z hz => ⟨v3 hz, fun h => hy.2 ((v4 z hz).1 h)⟩
  have all : A ⊆ G := isPreconnected_connectedComponentIn.subset_left_of_subset_union hG hG' disjoint_sdiff_right
    (fun z hz => by by_cases h : z ∈ G; exacts [Or.inl h, Or.inr ⟨hz, h⟩]) ⟨a, mem_connectedComponentIn ha, haG⟩
  rintro y ⟨hy, hyOW⟩
  obtain ⟨-, g1, g2⟩ := all hy
  by_cases hyO : y ∈ O
  · exact g1 hyO
  · have hyD : y ∉ D := fun h => hyO (hDO h)
    exact g2 hyD y ⟨hyOW, hyD⟩ (Linked.refl (ssub (hAF hy) hyD))

end glue

/-- **Tame**: for compact K in an open set N only finitely many components of Ω ∩ N which meet K lead out of N. -/
def Tame (Ω : Set X) : Prop := ∀ N K : Set X, IsOpen N → IsCompact K → K ⊆ N → {c | IsComp c (Ω ∩ N) ∧ (c ∩ K).Nonempty ∧ ¬closure c ⊆ N}.Finite

/-- How the points of Y hang together in F. -/
def Way (Y F : Set X) : Set (X × X) := {p | p.1 ∈ Y ∧ p.2 ∈ Y ∧ Linked F p.1 p.2}

/-- A component of F ∩ N which does not lead out of N is a component of every set which is the same in N. -/
theorem closed_off [LocallyConnectedSpace X] {F G N : Set X} (hF : IsOpen F) (hN : IsOpen N) (e : F ∩ N = G) {y y' : X} (hy : y ∈ G) (hc : closure (connectedComponentIn G y) ⊆ N)
    (h : Linked F y y') : y' ∈ connectedComponentIn G y := by
  have hG : IsOpen G := e ▸ hF.inter hN
  have h1 : connectedComponentIn F y ⊆ connectedComponentIn G y := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hG.connectedComponentIn isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun z hz => ?_) ⟨y, mem_connectedComponentIn h.1, mem_connectedComponentIn hy⟩
    by_cases hk : z ∈ closure (connectedComponentIn G y)
    · left
      have hzG : z ∈ G := e ▸ ⟨connectedComponentIn_subset _ _ hz, hc hk⟩
      have : IsPreconnected (insert z (connectedComponentIn G y)) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hk subset_closure)
      exact this.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hy)) (insert_subset hzG (connectedComponentIn_subset _ _)) (mem_insert _ _)
    · exact Or.inr hk
  exact h1 h.2

/-- **Finitely many ways to hang together outside of C**, for all tame sets with one trace G in N. -/
theorem ways_finite [LocallyConnectedSpace X] (G N K C Y : Set X) (hN : IsOpen N) (hK : IsCompact K) (hKN : K ⊆ N) (hYK : Y ⊆ K) (hNC : Disjoint N C) (hC : IsClosed C) :
    {R | ∃ Ω : Set X, IsOpen Ω ∧ Tame Ω ∧ Ω ∩ N = G ∧ R = Way Y (Ω \ C)}.Finite := by
  rcases Set.eq_empty_or_nonempty {R | ∃ Ω : Set X, IsOpen Ω ∧ Tame Ω ∧ Ω ∩ N = G ∧ R = Way Y (Ω \ C)} with h0 | ⟨-, Ω₀, h1, h2, h3, -⟩
  · rw [h0]; exact finite_empty
  let L : Set (Set X) := {c | IsComp c G ∧ (c ∩ K).Nonempty ∧ ¬closure c ⊆ N}
  have hL : L.Finite := by have := h2 N K hN hK hKN; rwa [h3] at this
  let f : Set (Set X × Set X) → Set (X × X) := fun g => {p | p.1 ∈ Y ∧ p.2 ∈ Y ∧ (Linked G p.1 p.2 ∨ ∃ q ∈ g, p.1 ∈ q.1 ∧ p.2 ∈ q.2)}
  refine ((hL.prod hL).finite_subsets.image f).subset ?_
  rintro R ⟨Ω, o, -, e, rfl⟩
  have hF : IsOpen (Ω \ C) := o.sdiff hC
  have eF : (Ω \ C) ∩ N = G := by
    rw [← e]; ext z; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, disjoint_left.1 hNC h.2⟩, h.2⟩⟩
  have hGF : G ⊆ Ω \ C := eF ▸ inter_subset_left
  refine ⟨{q | q ∈ L ×ˢ L ∧ ∃ y ∈ q.1, ∃ y' ∈ q.2, Linked (Ω \ C) y y'}, fun q hq => hq.1, ?_⟩
  ext ⟨y, y'⟩
  constructor
  · rintro ⟨hy, hy', hl⟩
    refine ⟨hy, hy', ?_⟩
    rcases hl with hl | ⟨⟨c, c'⟩, ⟨⟨hc, hc'⟩, z, hz, z', hz', hzz⟩, h1, h2⟩
    · exact hl.mono hGF
    · exact (((hc.1.linked h1 hz).mono hGF).trans hzz).trans ((hc'.1.linked hz' h2).mono hGF)
  · rintro ⟨hy, hy', hl⟩
    refine ⟨hy, hy', ?_⟩
    have gy : y ∈ G := eF ▸ ⟨hl.1, hKN (hYK hy)⟩
    have gy' : y' ∈ G := eF ▸ ⟨hl.right, hKN (hYK hy')⟩
    by_cases h1 : closure (connectedComponentIn G y) ⊆ N
    · exact Or.inl ⟨gy, closed_off hF hN eF gy h1 hl⟩
    by_cases h2 : closure (connectedComponentIn G y') ⊆ N
    · exact Or.inl (Linked.symm ⟨gy', closed_off hF hN eF gy' h2 hl.symm⟩)
    have m := mem_connectedComponentIn gy
    have m' := mem_connectedComponentIn gy'
    exact Or.inr ⟨(_, _), ⟨⟨⟨⟨y, gy, rfl⟩, ⟨y, m, hYK hy⟩, h1⟩, ⟨y', gy', rfl⟩, ⟨y', m', hYK hy'⟩, h2⟩, y, m, y', m', hl⟩, m, m'⟩

end CriticalFK.P2040
#print axioms CriticalFK.P2040.glue_sub
#print axioms CriticalFK.P2040.ways_finite
