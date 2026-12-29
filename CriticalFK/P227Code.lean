import CriticalFK.P227SFanOf
import CriticalFK.P227JointRead

/-! P227: the code of a leg. For each leg we write down which markers it meets, their order, which portions stay in the
window O, and the first directions. There are finitely many codes; two legs with the same code are alike. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {P Q C D : Curve} {A : List DirectedPortion} {R S O : Set Sph} {f g : SphereMap}

/-- All possible tokens. -/
def AllTok (A : List DirectedPortion) : Set Tok := insert Tok.src (insert Tok.tgt (Tok.mk '' {a | a ∈ A}))

theorem allTok_finite (A : List DirectedPortion) : (AllTok A).Finite :=
  ((A.finite_toSet.image _).insert _).insert _

theorem toks_all {u : Tok} (h : u ∈ toks A P) : u ∈ AllTok A := by
  rcases mem_toks.1 h with rfl | rfl | ⟨a, ha, -, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)

instance (A : List DirectedPortion) : Finite (AllTok A) := (allTok_finite A).to_subtype

abbrev LCode (A : List DirectedPortion) : Type :=
  (AllTok A → Prop) × (AllTok A → AllTok A → Prop) × (AllTok A → AllTok A → Prop) × (AllTok A → AllTok A → Option Bool)

def lcode (A : List DirectedPortion) (R : Set Sph) (f : SphereMap) (O : Set Sph) (C : Curve) : LCode A :=
  (fun u => u.1 ∈ toks A C, fun u v => u.1.time C ≤ v.1.time C, fun u v => piece C u.1 v.1 ⊆ O,
    fun u v => firstDirectionIn R f C (u.1.time C) (v.1.time C))

theorem code_alike (h : lcode A R f O C = lcode A S g O D) : Alike A R S f g O C D := by
  have h1 : ∀ u : AllTok A, u.1 ∈ toks A C ↔ u.1 ∈ toks A D := fun u => iff_of_eq (congrFun (congrArg Prod.fst h) u)
  have h2 : ∀ u v : AllTok A, u.1.time C ≤ v.1.time C ↔ u.1.time D ≤ v.1.time D := fun u v =>
    iff_of_eq (congrFun (congrFun (congrArg (fun c => c.2.1) h) u) v)
  have h3 : ∀ u v : AllTok A, piece C u.1 v.1 ⊆ O ↔ piece D u.1 v.1 ⊆ O := fun u v =>
    iff_of_eq (congrFun (congrFun (congrArg (fun c => c.2.2.1) h) u) v)
  have h4 : ∀ u v : AllTok A, firstDirectionIn R f C (u.1.time C) (v.1.time C) = firstDirectionIn S g D (u.1.time D) (v.1.time D) := fun u v =>
    congrFun (congrFun (congrArg (fun c => c.2.2.2) h) u) v
  have m : ∀ {a : Curve} {X : Curve}, a ∈ A → (Tok.mk a ∈ toks A X ↔ markerPoint a ∈ X.trace) := fun {a X} ha =>
    ⟨fun hh => Tok.on hh, fun hh => mk_mem ha hh⟩
  refine ⟨fun a ha => ?_, fun u hu v hv => h2 ⟨u, toks_all hu⟩ ⟨v, toks_all hv⟩, fun u v n _ => h3 ⟨u, toks_all n.left⟩ ⟨v, toks_all n.right⟩,
    fun u v n _ _ => h4 ⟨u, toks_all n.left⟩ ⟨v, toks_all n.right⟩⟩
  rw [← m ha, ← m ha]
  exact h1 ⟨Tok.mk a, Or.inr (Or.inr ⟨a, ha, rfl⟩)⟩

/-- Tokens of a leg which are not its end keep their germs. -/
theorem linked_cut (hP : P.Simple) (hQ : Q.Simple) (h : Linked A P Q) {ρ ρ' : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (h0' : 0 < ρ') (h1' : ρ' ≤ 1) :
    Linked A (P.part 0 ρ) (Q.part 0 ρ') := by
  intro a ha k1 k2
  have hC := simple_part' hP le_rfl h0 h1
  have hD := simple_part' hQ le_rfl h0' h1'
  obtain ⟨m1, t1⟩ := cut_tok hP h0 h1 (mk_mem ha k1) (by simp)
  obtain ⟨m2, t2⟩ := cut_tok hQ h0' h1' (mk_mem ha k2) (by simp)
  have I1 := (Tok.time_spec hC (mk_mem ha k1)).1
  have I2 := (Tok.time_spec hD (mk_mem ha k2)).1
  have hh := h a ha (Tok.on m1) (Tok.on m2)
  rw [t1, t2] at hh
  exact ⟨fun l1 l2 => GermOut.cut hP hQ h0 h1 h0' h1' I1.1 I2.1 l1 l2 (hh.1 (by nlinarith [I1.1]) (by nlinarith [I2.1])),
    fun l1 l2 => GermIn.cut h0 h1 h0' h1' I1 I2 (hh.2 (mul_pos h0 l1) (mul_pos h0' l2))⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.code_alike
#print axioms CriticalFK.P227.linked_cut
