import CriticalFK.P70SourceRecovery
import CriticalFK.P70Naturality

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem OccurrenceEncoding.sourceIsom {n m : ℕ+} {M N : Decorated n} {T : Decorated m}
    (enc : OccurrenceEncoding M T) (enc' : OccurrenceEncoding N T) : Isom M N := by
  let h := enc.colored
  let p := enc.sourceDarts.trans enc'.sourceDarts.symm
  have hp : ∀ a, enc'.sourceDarts (p a) = enc.sourceDarts a :=
    fun a => enc'.sourceDarts.apply_symm_apply _
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · apply enc'.sourceDarts.injective
    rw [hp, enc.source_root, enc'.source_root]
  · intro a
    apply enc'.sourceDarts.injective
    rw [hp, ← enc.source_pair h, ← enc'.source_pair h, hp]
  · intro a
    apply enc'.sourceDarts.injective
    rw [hp, ← enc.source_rotation h, ← enc'.source_rotation h, hp]
  · intro a
    have he := congrArg (sphereBaseColor T h) (hp a)
    rw [enc.source_color h, enc'.source_color h] at he
    by_cases ha : a.1 ∈ M.2 <;> simp_all

theorem encoding_sphere_eq {n : ℕ+} (M : Decorated n) (S : ColoredSphere)
    (enc : OccurrenceEncoding M (representative S.2.val)) : tutteSphere M = S := by
  rcases S with ⟨m, q, hq⟩
  have he := Nat.card_congr enc.darts
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, tutteSide_card] at he
  have hm : m = tutteEdges n := by
    apply Subtype.ext
    change (m : ℕ) = 3 * (n : ℕ)
    simp only [Dart, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at he
    omega
  subst m
  have hclass : tutteClass M = q := by
    calc
      tutteClass M = Quotient.mk _ (representative q) :=
        Quotient.sound ((tutteEncoding M).targetIsom enc)
      _ = q := Quotient.out_eq q
  exact congrArg (fun q => Sigma.mk (tutteEdges n) q)
    (Subtype.ext (p := fun q => IsColoredSphere (representative q)) hclass)

theorem tutteForward_surjective (n : ℕ+) : Function.Surjective (tutteForward n) := by
  intro S
  let T := representative S.val.2.val
  have hc : Fintype.card (Face T.1.val) = 2 * (n : ℕ) := S.property
  let M := inverseDecorated T S.val.2.property hc
  refine ⟨Quotient.mk _ M, Subtype.ext ?_⟩
  change tutteSphere M = S.val
  exact encoding_sphere_eq M S.val (inverseEncoding T S.val.2.property hc)

theorem tutteForward_injective (n : ℕ+) : Function.Injective (tutteForward n) := by
  intro q r he
  have hs : tutteSphere (representative q) = tutteSphere (representative r) := by
    simpa only [tutteForward_representative] using congrArg Subtype.val he
  have hclass : tutteClass (representative q) = tutteClass (representative r) := by
    exact (Sigma.mk.inj_iff.mp hs).2 |> eq_of_heq |> congrArg Subtype.val
  have hi : Isom (representative (tutteClass (representative q)))
      (representative (tutteClass (representative r))) := by rw [hclass]; exact isom_refl _
  have hm := ((tutteRepresentativeEncoding (representative r)).ofIsom hi).sourceIsom
    (tutteRepresentativeEncoding (representative q))
  calc
    q = Quotient.mk _ (representative q) := (Quotient.out_eq q).symm
    _ = Quotient.mk _ (representative r) := Quotient.sound (isom_symm hm)
    _ = r := Quotient.out_eq r

def tutteEquiv (n : ℕ+) : ST1.F n ≃ {T : ColoredSphere // sphereVolume T = 2 * (n : ℕ)} :=
  Equiv.ofBijective (tutteForward n) ⟨tutteForward_injective n, tutteForward_surjective n⟩

#print axioms tutteEquiv
end CriticalFK.P70
