import CriticalFK.P464TreeGeo
import CriticalFK.P464Mate

/-! P464, `Q13_grid`, 23: gluing of the two facts of `P464TreeGeo`: cells which are not relatively compact (`Far`), and covers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201 CriticalFK.P460
open IGBlueprint.Lib.N5_3Fin (shore)
open MoT.S12G (shore_not_half)
open IGBlueprint.Lib.N6_6Region (closed_cases dom_in run_mem)
open scoped ENNReal NNReal
namespace CriticalFK.P464

/-- The set is in no compact part of the half-plane. -/
def Far (S : Set ℂ) : Prop := ∀ K : Set ℂ, IsCompact K → K ⊆ H → ¬ S ⊆ K

theorem far_of {S : Set ℂ} {z : Sph} (hz : z ∈ closure (IGBlueprint.pt '' S)) (hn : z ∉ half) : Far S := fun K hK hKH hS => by
  have h1 : closure (IGBlueprint.pt '' S) ⊆ IGBlueprint.pt '' K :=
    closure_minimal (image_mono hS) (hK.image OnePoint.continuous_coe).isClosed
  obtain ⟨w, hw, e⟩ := h1 hz
  exact hn ⟨w, hKH hw, e⟩

/-- **A far set in a cell reaches the boundary of the cells.** -/
theorem far_touch {X ι : Type} [MeasurableSpace X] {A : ι → Set X} {F : ι → X → ℂ → ℂ} {u : ι → ℂ → ℝ} {B : ℝ} (h : Cls A F u B) {x : X} {i : ι}
    (hi : x ∈ A i) {S : Set ℂ} (hS : S ⊆ H) (hf : Far S) (hc : IsCompact (closure (F i x '' S))) (hcH : closure (F i x '' S) ⊆ H) :
    (closure (F i x '' S) ∩ (H \ rgn A F x)).Nonempty := by
  by_contra hne
  have hsub : closure (F i x '' S) ⊆ rgn A F x := fun z hz => by
    by_contra h'; exact hne ⟨z, hz, hcH hz, h'⟩
  have hF : F i x '' S ⊆ Vw (F i x) := image_mono hS
  have hsub2 : closure (F i x '' S) ⊆ Vw (F i x) := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hz)
    by_cases e : j = i
    · have := hj.2; rwa [e] at this
    · exfalso
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ (h.cel_open x j) hj
      exact disjoint_left.1 (h.cel_disj x e) hw ⟨hi, hF hw'⟩
  refine hf (ivw (F i x) '' closure (F i x '' S)) (hc.image_of_continuousOn ((h.wk i x).cont_iv.mono hsub2)) ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩; exact (ivw_mem (hsub2 hz)).1
  · exact ⟨F i x z, subset_closure ⟨z, hz, rfl⟩, (h.wk i x).iv_co (hS hz)⟩

section
variable {X ι : Type} {Y : ι → Type} {κ : ι → Type} [MeasurableSpace X]
  {A : ι → Set X} {F : ι → X → ℂ → ℂ} {u : ι → ℂ → ℝ} {B : ℝ}
  {A' : ∀ i, κ i → Set (Y i)} {F' : ∀ i, κ i → Y i → ℂ → ℂ}

/-- **Gluing of covers.** -/
theorem glue_cover (h : Cls A F u B) {x : X} {y : ∀ i, Y i} {E : Set ℂ} (hE : H \ rgn A F x ⊆ E) {G : ι → Set ℂ}
    (hG : ∀ i, x ∈ A i → H \ rgn (A' i) (F' i) (y i) ⊆ closure (G i)) :
    H \ rgn (gA A A') (gF F F') (x, y) ⊆ E ∪ ⋃ i, ⋃ _ : x ∈ A i, closure (F i x '' G i) := by
  rintro z ⟨hz, hn⟩
  by_cases hz1 : z ∈ rgn A F x
  · right
    obtain ⟨i, hi, w, hw, rfl⟩ := mem_iUnion.1 hz1
    have hw1 : w ∉ rgn (A' i) (F' i) (y i) := fun h' => hn (by rw [grgn_eq]; exact mem_iUnion.2 ⟨i, hi, w, h', rfl⟩)
    have h1 := hG i hi ⟨hw, hw1⟩
    refine mem_iUnion₂.2 ⟨i, hi, ?_⟩
    have hc : ContinuousWithinAt (F i x) (G i) w := (((h.wk i x).diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)).continuousAt).continuousWithinAt
    exact hc.mem_closure_image h1
  · exact Or.inl (hE ⟨hz, hz1⟩)

end

/-- A tree which ends at once. -/
theorem leaf_tl {p : Ps} {t : Ty} (h : p.Leaf t) {ν : Nd} (h' : tl (Typed.Nf p (tyT p t) 0) ν) : ν = [] := by
  rcases ν with _ | ⟨i, ν⟩
  · rfl
  · exfalso
    have e : ∀ κ : Nd, tyT p t κ = t := fun κ => by
      induction κ with
      | nil => rfl
      | cons j κ ih => show p.nx (tyT p t κ) j.1 = t; rw [ih]; exact ite_eq_left h
    exact h'.2 ⟨Nat.zero_le _, by rw [e]; exact h⟩

theorem leaf_tA {p : Ps} {t : Ty} (h : p.Leaf t) {ν : Nd} {ω : Om} : ω ∈ tA p t ν ↔ ν = [] := by
  constructor
  · exact fun h' => leaf_tl h h'.1.1
  · rintro rfl
    exact ⟨⟨trivial, fun h' => h' ⟨Nat.zero_le _, h⟩⟩, mem_univ _⟩

theorem leaf_cel {p : Ps} {t : Ty} (h : p.Leaf t) (ω : Om) : cel (tA p t) (tF p t) ω [] = H := by
  rw [cel_of ((leaf_tA h).2 rfl)]; exact V_id

theorem leaf_rgn {p : Ps} {t : Ty} (h : p.Leaf t) (ω : Om) : rgn (tA p t) (tF p t) ω = H := by
  refine Subset.antisymm (iUnion_subset fun ν z hz => ?_) (by rw [← leaf_cel h ω]; exact subset_iUnion (cel (tA p t) (tF p t) ω) _)
  have e := (leaf_tA h).1 hz.1
  subst e; rwa [leaf_cel h ω] at hz

theorem tree_rgn (p : Ps) (t : Ty) (ω : Om) : rgn (tA p t) (tF p t) ω = (Ts p t).rg (Typed.Nf p (tyT p t) 0) ω := by
  ext z; simp only [rgn, cel, Tr.rg, mem_iUnion, mem_ofPred_eq, exists_prop]; rfl

/-! ### The extra line -/

/-- What is used about the extra line. -/
structure EG (c : Curve) : Prop where
  good : N4_5I.Good c
  reg : rgn eA eF c = N4_5K.offTr c
  list : ∀ p : Pocket, p.ofChord c → p.side = .right → ∃ i, c ∈ MoT.S13S2.slot .right (qk we .right) i ∧ (qk we .right i c).dom = p.dom

theorem ae_EG : ∀ᵐ c ∂chordal 4 we, EG c := by
  filter_upwards [ch_good we_legal, kw_all we_legal, (qk_spec we_legal .right).2] with c a b d using ⟨a, edge_reg b, d⟩

/-- A point of the line is on the boundary of a pocket on the right. -/
theorem EG.pocket {c : Curve} (h : EG c) {z : ℂ} (hz : z ∈ H \ rgn eA eF c) :
    ∃ n, c ∈ eA ((.right, n), 0) ∧ IGBlueprint.pt z ∈ kw we (.right, n) c '' shore .left := by
  rw [h.reg] at hz
  have hzt : IGBlueprint.pt z ∈ c.trace := by by_contra h'; exact hz.2 ⟨hz.1, h'⟩
  obtain ⟨t, ht, e⟩ := hzt
  have hG3 := good3 h.good
  obtain ⟨p, hp, hs, htp⟩ := N5_3Fin.interval_exists hG3 (σ := .right) (x := t) ht
    fun h1 => shore_not_half h1.2 ⟨z, hz.1, e.symm⟩
  obtain ⟨n, hn, hd⟩ := h.list p hp hs
  have hok : c ∈ okw we (.right, n) := ⟨hn, h.good⟩
  refine ⟨n, ?_, ?_⟩
  · show c ∈ if (0 : Fin 3) = 0 then okw we (.right, n) else ∅
    rw [ite_eq_left rfl]; exact hok
  · have h1 : c.run t ∈ Cl p := (run_mem hp h.good.1 ht).2 ⟨htp.1.le, htp.2.le⟩
    have h2 : c.run t ∈ Cl (qk we .right n c) := by unfold Cl; rw [hd]; exact h1
    have h3 := trace_arc hn.1 h2 (N9_8.run_mem_trace c t)
    rw [hn.2.1] at h3
    rw [kw_eq hok, ← e]; exact h3

/-- The shore of a pocket is on the real line. -/
theorem kw_shore {w : Word} {c : Curve} {i : Ix} (h : c ∈ okw w i) : kw w i c '' shore i.1 ⊆ shore i.1 := by
  have hgd := kw_gd (w := w) i c
  refine ((hgd.cont.mono N5_3Fin.shore_subset).image_closure).trans (closure_mono ?_)
  rw [kw_eq h]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := h.1.1.2.2.2.2.2.1 (mem_image_of_mem _ (h.1.2.1.symm ▸ hz : z ∈ (qk w i.1 i.2 c).side.physicalRay))
  rwa [h.1.2.1] at h1

end CriticalFK.P464
