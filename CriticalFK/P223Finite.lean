import CriticalFK.P223Keys
import CriticalFK.P223Shrink
import CriticalFK.P223Geometry

/-! P223: almost surely the callers of all copies which cross `W` and are used in `V` show finitely many keys in `V`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11

abbrev AIx := ℕ × ℕ × ℕ

variable (d : DepthReader) (L : LiftFamily) (V W : Window) (p q : Sph)

/-- The caller of copy, root and slot. -/
def ard (J : ExtensionArray) (x : AIx) : UnroutedCaller :=
  modelCaller d L (J x.1) x.2.1 (callerIndex x.2.2).1 (if (callerIndex x.2.2).2.1 then Side.left else Side.right)
    (callerIndex x.2.2).2.2

def Act (J : ExtensionArray) (x : AIx) : Prop :=
  RingSeparates (J x.1) x.2.1 p q ∧
  CanonAt d L (J x.1) x.2.1 (callerIndex x.2.2).1 (if (callerIndex x.2.2).2.1 then Side.left else Side.right)
    (callerIndex x.2.2).2.2 ∧
  UsedIn (ard d L J x) (points V) ∧ ¬ closure (points (ard d L J x).node.domain) ⊆ points W

def keys (J : ExtensionArray) : Set (Window × Bool) := {k | ∃ x, Act d L V W p q J x ∧ key V (ard d L J x) = k}

def HasRings (J : ExtensionArray) : Prop := ∀ s, ∃ r, RingSeparates (J s) r p q

theorem finite_iff_codes {A : AIx → Prop} {f : AIx → Window × Bool} :
    {k | ∃ x, A x ∧ f x = k}.Finite ↔ ∃ N, ∀ x, A x → ∃ y, Encodable.encode y ≤ N ∧ A y ∧ f y = f x := by
  constructor
  · intro h
    choose! g hg using fun (k : Window × Bool) (hk : k ∈ {k | ∃ x, A x ∧ f x = k}) => hk
    obtain ⟨N, hN⟩ := (h.image fun k => Encodable.encode (g k)).bddAbove
    exact ⟨N, fun x hx => ⟨g (f x), hN ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, hg _ ⟨x, hx, rfl⟩⟩⟩
  · rintro ⟨N, hN⟩
    have h1 : {y : AIx | Encodable.encode y ≤ N}.Finite :=
      (Set.finite_Iic N).preimage (Encodable.encode_injective.injOn)
    refine (h1.image f).subset ?_
    rintro k ⟨x, hx, rfl⟩
    obtain ⟨y, h2, -, h3⟩ := hN x hx
    exact ⟨y, h2, h3⟩

variable {d L V W p q}

theorem meas_finite (hs : CallerFamilyMeasurable) (hh : U6_1h) (hL : ∀ n, Measurable (L n)) :
    MeasurableSet {J | HasRings p q J → (keys d L V W p q J).Finite} := by
  let _ := window_standardBorel
  have ev : ∀ s, Measurable fun J : ExtensionArray => J s := fun s => measurable_pi_apply s
  have mr : ∀ s r, MeasurableSet {J : ExtensionArray | RingSeparates (J s) r p q} := fun s r => ev s (measurable_ringSeparates hh r p q)
  have h1 : MeasurableSet {J : ExtensionArray | HasRings p q J} := by
    rw [show {J : ExtensionArray | HasRings p q J} = ⋂ s, ⋃ r, {J | RingSeparates (J s) r p q} by ext; simp [HasRings]]
    exact MeasurableSet.iInter fun s => MeasurableSet.iUnion fun r => mr s r
  have hN : ∀ x : AIx, GoodNode (L (callerIndex x.2.2).1) fun J => (modelCaller d L J x.2.1 (callerIndex x.2.2).1
      (if (callerIndex x.2.2).2.1 then Side.left else Side.right) (callerIndex x.2.2).2.2).node := fun x =>
    goodNode_model hs hh hL _ _ _ _
  have mA : ∀ x, MeasurableSet {J | Act d L V W p q J x} := fun x =>
    (mr x.1 x.2.1).inter (((ev x.1) (measurable_canonAt hs hh hL _ _ _ _)).inter
      (((ev x.1) (measurable_usedIn hs (hL _) (hN x) V)).inter ((ev x.1) ((hN x).1 (measurable_closure_sub W))).compl))
  have mk : ∀ x y, MeasurableSet {J | key V (ard d L J x) = key V (ard d L J y)} := fun x y => by
    have h : ∀ x, Measurable fun J => (ard d L J x).node.domain := fun x => (hN x).1.comp (ev x.1)
    have k0 : ∀ x J, (ard d L J x).kind = kd (0, x.2.2) := fun x J => by rw [ard, model_kind, kd]
    have e : {J | key V (ard d L J x) = key V (ard d L J y)} =
        {J | (ard d L J x).node.domain ⊓ V = (ard d L J y).node.domain ⊓ V} ∩
          {_J | decide (kd (0, x.2.2) = 0) = decide (kd (0, y.2.2) = 0)} := by
      ext J
      show key V (ard d L J x) = key V (ard d L J y) ↔ _
      rw [key_iff, k0, k0]; rfl
    rw [e]
    exact (meas_cut (h x) (h y) V).inter (MeasurableSet.const _)
  have h2 : MeasurableSet {J | (keys d L V W p q J).Finite} := by
    have e : {J | (keys d L V W p q J).Finite} =
        ⋃ N : ℕ, ⋂ x, ({J | Act d L V W p q J x}ᶜ ∪ ⋃ y, ⋃ (_ : Encodable.encode y ≤ N),
          {J | Act d L V W p q J y} ∩ {J | key V (ard d L J y) = key V (ard d L J x)}) := by
      ext J
      show Set.Finite {k | ∃ x, Act d L V W p q J x ∧ key V (ard d L J x) = k} ↔ _
      rw [finite_iff_codes]
      simp only [mem_iUnion, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, ← imp_iff_not_or,
        exists_prop]
    rw [e]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun x => (mA x).compl.union
      (MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => (mA y).inter (mk y x))
  exact h1.imp h2

/-- **Finitely many keys.** -/
theorem ae_finite (h1 : S11.P6_11) (ha : S10.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h) (hf : S10.U6_1f_measurability)
    (hd : IsGraphDepth d) (hs : CallerFamilyMeasurable) (hL : ∀ n, Measurable (L n)) (hLg : ∀ᵐ J ∂auxiliaryLaw, LiftGood L J)
    {U : Window} (hVc : IsCompact (closure (points V))) (hVW : closure (points V) ⊆ points W) (hWU : W ≤ U)
    (hpq : p ≠ q) (hp : p ∉ onSphere U) (hq : q ∉ onSphere U)
    {κ : Kernel (LocalAuxiliaryField U) ExtensionArray} (hκ : ConditionalMarginals U κ) :
    ∀ᵐ J ∂copiesLaw U κ, HasRings p q J → (keys d L V W p q J).Finite := by
  obtain ⟨κ', hκ', e⟩ := exists_shrink hWU hκ
  have hB : Buffered (closure (points V)) W p q :=
    ⟨hVc, hVW, hpq, fun h => hp (image_mono hWU h), fun h => hq (image_mono hWU h)⟩
  obtain ⟨V', -, pat, -, H⟩ := U6_localVersions_geometry_of h1 ha hb hh hf d hd _ W p q hB
  rw [← e]
  refine ae_copies (A := {J | HasRings p q J → (keys d L V W p q J).Finite}) (meas_finite hs hh hL) ?_
  filter_upwards [H κ' hκ', P220.ae_conditional_copies W κ' hκ' _ hLg] with x hx hg
  obtain ⟨x1, x2, x3⟩ := hx
  filter_upwards [x3, hg] with J hJ hgJ
  intro hR
  choose r₀ hr₀ using hR
  refine ((pat x).finite_toSet.image fun P => (P.domain ⊓ V, decide (P.kind = 0))).subset ?_
  rintro _ ⟨⟨s, r, n⟩, ⟨a1, a2, a3, a4⟩, rfl⟩
  have hring : ∀ t, RingSeparates (J t) (Function.update r₀ s r t) p q := fun t => by
    by_cases ht : t = s
    · subst ht; rw [Function.update_self]; exact a1
    · rw [Function.update_of_ne ht]; exact hr₀ t
  obtain ⟨o, -, ho⟩ := hJ _ hring
  have hVV : points V ⊆ points (V' x) := subset_closure.trans x1
  refine ⟨_, ho s (ard d L J (s, r, n)) ?_ ⟨a3.1.mono (inter_subset_inter_right _ hVV), a3.2.mono (inter_subset_inter_right _ hVV), a4⟩, ?_⟩
  · rw [Function.update_self]
    exact (canonical_iff d (hgJ s) r _).2 ⟨_, _, _, a2, rfl⟩
  · refine Prod.ext (TopologicalSpace.Opens.ext ?_) rfl
    show points (win (points (ard d L J (s, r, n)).node.domain ∩ points (V' x))) ∩ points V =
      points (ard d L J (s, r, n)).node.domain ∩ points V
    rw [show points (win (points (ard d L J (s, r, n)).node.domain ∩ points (V' x))) =
      points (ard d L J (s, r, n)).node.domain ∩ points (V' x) from
        ((ard d L J (s, r, n)).node.domain.isOpen.inter (V' x).isOpen).interior_eq, inter_assoc, inter_eq_right.2 hVV]

end CriticalFK.P223
