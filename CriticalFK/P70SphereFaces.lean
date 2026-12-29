import CriticalFK.P70ThreeCycles

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem faceOf_next {m : ℕ+} (T : PlanarMap m) (a : Dart m) :
    faceOf T (faceRotation T.val a) = faceOf T a := vertex_step _ _

theorem coloring_flip {m : ℕ+} {T : Decorated m} {c : Dart m → Bool}
    (hc : IsColoring T c) (a : Dart m) :
    c (edgeFlip m a) = if a.1 ∈ T.2 then !c a else c a := by
  have h := hc.2 a
  by_cases ha : a.1 ∈ T.2 <;> cases hca : c a <;> cases hcf : c (edgeFlip m a) <;>
    simp_all

theorem coloring_face {m : ℕ+} {T : Decorated m} {c : Dart m → Bool}
    (hc : IsColoring T c) (a : Dart m) : c (faceRotation T.1.val a) = c (edgeFlip m a) := by
  have h := hc.1 (T.1.val.symm (edgeFlip m a))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

def sphereColor {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) : Dart m → Bool := h.2.choose

theorem sphereColor_spec {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) :
    IsColoring T (sphereColor T h) ∧ sphereColor T h (root m) = true ∧
      sphereColor T h (edgeFlip m (root m)) = false := h.2.choose_spec

theorem sphere_base_exists {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    ∃! a : Dart m, faceOf T.1 a = f ∧ a.1 ∉ T.2 := by
  let s := (faceDarts T.1 f).filter (fun a => a.1 ∉ T.2)
  have hc := Finset.card_filter_add_card_filter_not (s := faceDarts T.1 f)
    (fun a : Dart m => a.1 ∈ T.2)
  have hdeg := h.1 f
  change (faceDarts T.1 f).card = 3 ∧
    ((faceDarts T.1 f).filter (fun a => a.1 ∈ T.2)).card = 2 at hdeg
  have hs : s.card = 1 := by dsimp [s]; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
  have hamem : a ∈ s := by rw [ha]; simp
  refine ⟨a, ?_, ?_⟩
  · simpa only [s, faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] using hamem
  · intro b hb
    have hmem : b ∈ s := by
      simpa only [s, faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] using hb
    rw [ha] at hmem
    exact Finset.mem_singleton.mp hmem

def sphereBase {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) : Dart m :=
  (sphere_base_exists T h f).choose

theorem sphereBase_spec {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    faceOf T.1 (sphereBase T h f) = f ∧ (sphereBase T h f).1 ∉ T.2 :=
  (sphere_base_exists T h f).choose_spec.1

theorem sphereBase_unique {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val)
    (a : Dart m) (ha : faceOf T.1 a = f) (he : a.1 ∉ T.2) : a = sphereBase T h f :=
  (sphere_base_exists T h f).choose_spec.2 a ⟨ha, he⟩

theorem sphereBase_crossed {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    (faceRotation T.1.val (sphereBase T h f)).1 ∈ T.2 ∧
    (faceRotation T.1.val (faceRotation T.1.val (sphereBase T h f))).1 ∈ T.2 := by
  have hc := sphere_face_cycle T h (sphereBase T h f)
  constructor
  · by_contra hn
    exact hc.2.1 (sphereBase_unique T h f _
      ((faceOf_next _ _).trans (sphereBase_spec T h f).1) hn)
  · by_contra hn
    exact hc.2.2 (sphereBase_unique T h f _
      ((faceOf_next _ _).trans ((faceOf_next _ _).trans (sphereBase_spec T h f).1)) hn)

def sphereBaseEquiv {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) :
    Face T.1.val ≃ {a : Dart m // a.1 ∉ T.2} where
  toFun f := ⟨sphereBase T h f, (sphereBase_spec T h f).2⟩
  invFun a := faceOf T.1 a.val
  left_inv f := (sphereBase_spec T h f).1
  right_inv a := Subtype.ext (sphereBase_unique T h _ a.val rfl a.property).symm

def sphereDualPair {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) : Face T.1.val :=
  faceOf T.1 (edgeFlip m (sphereBase T h f))

theorem sphereBase_pair {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    sphereBase T h (sphereDualPair T h f) = edgeFlip m (sphereBase T h f) := by
  symm
  apply sphereBase_unique T h _ _ rfl
  simpa only [edgeFlip_apply] using (sphereBase_spec T h f).2

theorem sphereDualPair_involutive {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) :
    Function.Involutive (sphereDualPair T h) := by
  intro f
  change faceOf T.1 (edgeFlip m (sphereBase T h (sphereDualPair T h f))) = f
  rw [sphereBase_pair]
  simpa only [edgeFlip_apply, Bool.not_not, Prod.eta] using (sphereBase_spec T h f).1

theorem sphereDualPair_ne {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    sphereDualPair T h f ≠ f := by
  intro hf
  have he := sphereBase_pair T h f
  rw [hf] at he
  have hb := congrArg Prod.snd he
  rw [edgeFlip_apply] at hb
  cases hbit : (sphereBase T h f).2 <;> simp [hbit] at hb

def sphereBaseColor {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) : Bool :=
  sphereColor T h (sphereBase T h f)

theorem sphereBaseColor_pair {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    sphereBaseColor T h (sphereDualPair T h f) = sphereBaseColor T h f := by
  unfold sphereBaseColor
  rw [sphereBase_pair, coloring_flip (sphereColor_spec T h).1]
  simp only [(sphereBase_spec T h f).2, ↓reduceIte]

#print axioms sphereBaseEquiv
#print axioms sphereDualPair_involutive
#print axioms sphereDualPair_ne
end CriticalFK.P70
