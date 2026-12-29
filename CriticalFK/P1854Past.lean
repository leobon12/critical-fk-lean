import CriticalFK.P1854Relabel
import CriticalFK.P1854Facts

/-! P1854: **a node depends on the marks of strictly shorter addresses only**, and the marks of all births, handed to the callers by their numbers
and turned, are again independent uniform numbers (`outB_law`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open S48 (Rim)

/-! ### The strict past -/

theorem pass_birth (R : Rim) (v : S07.CornerPath) (t : ℝ≥0) (s : S07.Side) (b : List ℕ) : (R.pass v t s b).birth = R.birth ∨ (R.pass v t s b).birth = b := by
  unfold S48.Rim.pass
  dsimp only
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem child_birth (R : Rim) (v : S07.CornerPath) (i : ℕ) (b : List ℕ) : (R.child v i b).birth = R.birth ∨ (R.child v i b).birth = b := by
  unfold S48.Rim.child
  split
  · exact .inr rfl
  · split_ifs
    · exact .inr rfl
    · exact pass_birth ..

/-- The rim was born at the address or before it. -/
theorem birth_len (z : Germ) (τ : Tape) (a : List ℕ) : (gift z τ a).rim.birth.length ≤ a.length := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    rw [gift_snoc]
    rcases child_birth (gift z τ a).rim (P650.path (smp z τ a)) i (a ++ [i]) with h | h
    · refine (congrArg List.length h).trans_le (ih.trans ?_)
      rw [List.length_append]; omega
    · exact (congrArg List.length h).le

theorem gift_past (z : Germ) {τ τ' : Tape} (h2 : τ.2 = τ'.2) (a : List ℕ) (h : ∀ b, b.length < a.length → τ.1 b = τ'.1 b) :
    gift z τ a = gift z τ' a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    have hl : (a ++ [i]).length = a.length + 1 := by rw [List.length_append]; rfl
    have e := ih fun b hb => h b (by omega)
    have h1 := h a (by omega)
    have h3 := h _ (show (gift z τ a).rim.birth.length < _ by have := birth_len z τ a; omega)
    have es : smp z τ a = smp z τ' a := by
      unfold smp Gift.sample Gift.start Gift.first Gift.place
      rw [← e, h1, h2, h3]
    rw [gift_snoc, gift_snoc, e, es]

/-- All what is asked of an address is read from its gift. -/
theorem cell_past {S : Scene} {τ τ' : Tapes} {A : Adr} (h : giftAt S τ A = giftAt S τ' A) :
    BornAt S τ A = BornAt S τ' A ∧ emb S τ A = emb S τ' A ∧ chartAt S τ A = chartAt S τ' A ∧ ∀ n, Named S τ A n ↔ Named S τ' A n := by
  have hb : BornAt S τ A = BornAt S τ' A := congrArg (fun G : Gift => G.rim.birth = A.2) h
  have he : emb S τ A = emb S τ' A := by unfold emb; rw [h]
  have hc : chartAt S τ A = chartAt S τ' A := by unfold chartAt diskAt lenAt; rw [h, he]
  refine ⟨hb, he, hc, fun n => ⟨fun g => ?_, fun g => ?_⟩⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := g
    rw [hc] at a1 a2 a3; rw [h] at a3 a4 a5
    exact ⟨⟨a1, a2, a3⟩, a4, a5⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := g
    rw [← hc] at a1 a2 a3; rw [← h] at a3 a4 a5
    exact ⟨⟨a1, a2, a3⟩, a4, a5⟩

theorem number_past {S : Scene} {τ τ' : Tapes} {A : Adr} (h : giftAt S τ A = giftAt S τ' A) : number S τ A = number S τ' A := by
  obtain ⟨h1, -, -, h2⟩ := cell_past h
  have h3 : Named S τ A = Named S τ' A := funext fun n => propext (h2 n)
  let f : Prop → (ℕ → Prop) → Option ℕ := fun P Q => if h : P ∧ ∃ n, Q n then some h.2.choose else none
  change f (BornAt S τ A) (Named S τ A) = f (BornAt S τ' A) (Named S τ' A)
  rw [h1, h3]

theorem touch_past {S : Scene} {τ τ' : Tapes} {A : Adr} (h : giftAt S τ A = giftAt S τ' A) (S₁ : Scene) (τ₁ : Tapes) :
    touchLabel S τ S₁ τ₁ A = touchLabel S τ' S₁ τ₁ A := by
  unfold touchLabel
  rw [number_past h, (cell_past h).2.1, h]

theorem number_spec {S : Scene} {τ : Tapes} {A : Adr} {n : ℕ} (h : number S τ A = some n) : BornAt S τ A ∧ Named S τ A n := by
  unfold number at h
  split_ifs at h with g
  · cases h; exact ⟨g.1, g.2.choose_spec⟩

theorem number_some {S : Scene} {τ : Tapes} {A : Adr} (h : BornAt S τ A) {n : ℕ} (g : Named S τ A n) : ∃ m, number S τ A = some m ∧ Named S τ A m := by
  have : BornAt S τ A ∧ ∃ n, Named S τ A n := ⟨h, n, g⟩
  exact ⟨_, dite_eq_left this, this.2.choose_spec⟩

/-! ### Marks and spare variables apart -/

/-- One mark: the source number and the numbers of all targets. -/
abbrev Mark := ℕ → ℝ
def markLaw : Measure Mark := Measure.infinitePi fun _ => unif
instance mark_prob : IsProbabilityMeasure markLaw := by unfold markLaw; infer_instance
instance numbers_prob : IsProbabilityMeasure numbersLaw := by unfold numbersLaw; infer_instance
def adrLen (A : Adr) : ℕ := A.2.length
def marksOf (τ : Tapes) : Adr → Mark := fun A => (τ A.1).1 A.2
def sparesOf (τ : Tapes) : Bool → Spares := fun b => (τ b).2
def glue (e : Bool → Spares) (z : Adr ⊕ ℕ → Mark) : Tapes := fun b => (fun a => z (.inl (b,a)),e b)
/-- Marks of the addresses and spare marks. -/
def both (p : (Adr → Mark) × Numbers) : Adr ⊕ ℕ → Mark := Sum.elim p.1 p.2

theorem marksOf_meas : Measurable marksOf := by unfold marksOf; fun_prop
theorem sparesOf_meas : Measurable sparesOf := by unfold sparesOf; fun_prop
theorem glue_meas : Measurable fun p : (Bool → Spares) × (Adr ⊕ ℕ → Mark) => glue p.1 p.2 := by unfold glue; fun_prop
theorem both_meas : Measurable both := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i with
  | inl A => exact (measurable_pi_apply A).comp measurable_fst
  | inr n => exact (measurable_pi_apply n).comp measurable_snd
theorem glue_both (τ : Tapes) (w : Numbers) : glue (sparesOf τ) (both (marksOf τ,w)) = τ := rfl

theorem both_law : ((Measure.infinitePi fun _ : Adr => markLaw).prod numbersLaw).map both = Relabel.marks markLaw := by
  unfold Relabel.marks
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply both_meas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : both ⁻¹' (Set.pi (s : Set (Adr ⊕ ℕ)) t) = (Set.pi (s.toLeft : Set Adr) fun A => t (.inl A)) ×ˢ (Set.pi (s.toRight : Set ℕ) fun n => t (.inr n)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_toLeft, Finset.mem_toRight, both, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  have hn : numbersLaw = Measure.infinitePi fun _ : ℕ => markLaw := rfl
  rw [e, Measure.prod_prod, hn, Measure.infinitePi_pi _ fun i _ => ht _, Measure.infinitePi_pi _ fun i _ => ht _]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s), Finset.prod_disjSum]

theorem tapes_split : tapesLaw.map (fun τ => (sparesOf τ,marksOf τ)) =
    (Measure.pi fun _ : Bool => sparesLaw).prod (Measure.infinitePi fun _ : Adr => markLaw) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow P660.Marks Spares Bool (fun _ => P660.marksLaw) (fun _ => sparesLaw)
  have h2 : (Measure.pi fun _ : Bool => P660.marksLaw).map (MeasurableEquiv.curry Bool (List ℕ) Mark).symm = Measure.infinitePi fun _ : Adr => markLaw := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry_symm (fun (_ : Bool) (_ : List ℕ) => markLaw)
  have m2 : MeasurePreserving (MeasurableEquiv.curry Bool (List ℕ) Mark).symm (Measure.pi fun _ : Bool => P660.marksLaw) (Measure.infinitePi fun _ : Adr => markLaw) :=
    ⟨MeasurableEquiv.measurable _, h2⟩
  exact ((Measure.measurePreserving_swap.comp (m2.prod (MeasurePreserving.id _))).comp h1).map_eq

end CriticalFK.P1854
