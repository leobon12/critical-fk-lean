import CriticalFK.P223Walls
import CriticalFK.P223Pattern
import CriticalFK.P223Random

/-! P223: the slots of the comparison experiment read through the measurable model: a slot is a candidate exactly when
the caller at its own index is canonical; presence, equality of callers and the local keys are measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11 P214 P202

theorem trace_meet {W W' : Wall} (hW : W.Valid) (hW' : W'.Valid) (hp : pole ∉ W.loop.trace) {s : Side}
    (h : sideWindow W s = sideWindow W' s) : ¬ Disjoint W.loop.trace W'.loop.trace := by
  have t := P209.sides hW s
  have t' := P209.sides hW' s
  have e : ∀ z : ℂ, pt z ∈ W.side s ↔ pt z ∈ W'.side s := fun z => by
    have h1 : z ∈ points (sideWindow W s) ↔ z ∈ points (sideWindow W' s) := by rw [h]
    rwa [P209.points_sideWindow hW, P209.points_sideWindow hW'] at h1
  obtain ⟨x, hx⟩ := (trace_connected hW).nonempty
  induction x using OnePoint.rec with
  | infty => exact absurd hx hp
  | coe z =>
    have h1 : pt z ∉ W.side s := fun h' => t.disjA.le_bot ⟨h', hx⟩
    have h2 : pt z ∈ closure (W'.side s) := by
      refine mem_closure_iff.2 fun o ho hzo => ?_
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := mem_closure_iff.1 (t.clA hx) (o \ {pole}) (ho.sdiff isClosed_singleton)
        ⟨hzo, fun h' => OnePoint.coe_ne_infty z h'⟩
      induction y using OnePoint.rec with
      | infty => exact absurd rfl hy2
      | coe u => exact ⟨_, hy1, (e u).1 hy3⟩
    rw [t'.closureA] at h2
    exact fun hd => hd.le_bot ⟨hx, h2.resolve_left fun h' => h1 ((e z).2 h')⟩

theorem level_of_mean {W W' : Wall} {s : Side} (h : W.datum s / heightGap = W'.datum s / heightGap) : W.level = W'.level := by
  have h0 := heightGap_pos.ne'
  have h1 : W.datum s = W'.datum s := by field_simp at h; exact h
  simp only [Wall.datum, sideHeight, integerHeight] at h1
  have h2 : (W.level : ℝ) * heightGap = W'.level * heightGap := by linarith
  exact_mod_cast mul_right_cancel₀ h0 h2

variable {d : DepthReader} {L : LiftFamily} {J : AuxiliaryField}

/-- **Own index.** -/
theorem cand_own (hJ : GoodJ J) (hL : LiftGood L J) {r n : ℕ} {s : Side} {a : List ℕ} :
    CanonicalCaller d J r (callerFrom d J r n s a) ↔ CanonAt d L J r n s a := by
  constructor
  swap
  · intro h
    obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 h.1
    exact (canonical_iff d hL r _).2 ⟨n, s, a, h, (model_eq d hL hW r s a).symm⟩
  rintro ⟨n', s', a', W', hW', hp', hr', e, hC⟩
  have ea : a = a' := congrArg UnroutedCaller.address e
  have es : decide (s = .left) = decide (s' = .left) := congrArg UnroutedCaller.interiorSide e
  have es' : s = s' := by cases s <;> cases s' <;> simp_all
  subst es'
  set W := selectedWall (comparisonWalls J) n with hWd
  have e' : selectedWall (comparisonWalls J) n' = W' := by simp [selectedWall, hW']
  have ed : sideWindow W s = sideWindow W' s := by rw [← e']; exact congrArg (fun C => C.root.domain) e
  have em : W.datum s / heightGap = W'.datum s / heightGap := by rw [← e']; exact congrArg (fun C => C.root.mean) e
  have hl := level_of_mean em
  have hp : WallParity false W := by unfold WallParity at hp' ⊢; rw [hl]; exact hp'
  have hn : comparisonWalls J n ≠ none := fun h => by
    have : W = defaultWall := by rw [hWd]; simp [selectedWall, h]
    rw [this] at hp; simp [WallParity, defaultWall] at hp
  obtain ⟨W₀, hW₀⟩ := Option.ne_none_iff_exists'.1 hn
  have h0 : W = W₀ := by rw [hWd]; simp [selectedWall, hW₀]
  rw [← h0] at hW₀
  obtain ⟨w₁, m₁⟩ := comparison_parity hJ.valid hW₀ hp
  obtain ⟨w₂, m₂⟩ := comparison_parity hJ.valid hW' hp'
  have hS := hJ.valid false
  have o₁ : Occurs (walls false J) W := ⟨_, w₁⟩
  have o₂ : Occurs (walls false J) W' := ⟨_, w₂⟩
  have hloop : W.loop = W'.loop := by
    by_contra hne
    exact trace_meet (valid_of hS o₁) (valid_of hS o₂) (hJ.ok W o₁).1 ed (disj_of hS o₁ o₂ hne)
  have h2 := hS.2.1 _ _ _ _ w₁ w₂ hloop
  have hnn : n = n' := by omega
  subst hnn
  subst ea
  have hWW : W' = W := Option.some_injective _ (hW'.symm.trans hW₀)
  subst hWW
  refine ⟨hn, hp, hr', ?_⟩
  rw [model_eq d hL hW₀]; exact hC

/-! ### Slots -/

variable (d L) in
/-- The caller of a slot in the model. -/
def rd (b : ComparisonBase) (i : ℕ × ℕ) : UnroutedCaller :=
  modelCaller d L (b.scalar i.1) (b.roots i.1) (callerIndex i.2).1 (if (callerIndex i.2).2.1 then Side.left else Side.right)
    (callerIndex i.2).2.2

variable (d L) in
def Cn (b : ComparisonBase) (i : ℕ × ℕ) : Prop :=
  CanonAt d L (b.scalar i.1) (b.roots i.1) (callerIndex i.2).1 (if (callerIndex i.2).2.1 then Side.left else Side.right)
    (callerIndex i.2).2.2

variable (d L) in
def Prs (b : ComparisonBase) (i : ℕ × ℕ) : Prop :=
  Cn d L b i ∧ ∀ m < i.2, Cn d L b (i.1, m) → ¬ SameCaller (rd d L b (i.1, m)) (rd d L b i)

structure GoodB (L : LiftFamily) (b : ComparisonBase) : Prop where
  good : ∀ s, GoodJ (b.scalar s)
  lift : ∀ s, LiftGood L (b.scalar s)

variable {b : ComparisonBase}

theorem slot_eq (hb : GoodB L b) {i : ℕ × ℕ} (h : Cn d L b i) : slotCaller d b i.1 i.2 = rd d L b i := by
  obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 h.1
  exact (model_eq d (hb.lift i.1) hW _ _ _).symm

theorem cand_iff (hb : GoodB L b) (i : ℕ × ℕ) : SlotCandidate d b i.1 i.2 ↔ Cn d L b i :=
  cand_own (hb.good i.1) (hb.lift i.1)

theorem present_iff (hb : GoodB L b) (i : ℕ × ℕ) : Present d b i.1 i.2 ↔ Prs d L b i := by
  have E : ∀ m, Cn d L b (i.1, m) → slotCaller d b i.1 m = rd d L b (i.1, m) := fun m hc => slot_eq (i := (i.1, m)) hb hc
  have F : ∀ m, SlotCandidate d b i.1 m ↔ Cn d L b (i.1, m) := fun m => cand_iff hb (i.1, m)
  have E0 : Cn d L b i → slotCaller d b i.1 i.2 = rd d L b i := fun hc => slot_eq hb hc
  constructor
  · rintro ⟨h1, h2⟩
    have c := (cand_iff hb i).1 h1
    refine ⟨c, fun m hm hc hs => h2 m hm ((F m).2 hc) ?_⟩
    rw [E m hc, E0 c]; exact hs
  · rintro ⟨h1, h2⟩
    refine ⟨(cand_iff hb i).2 h1, fun m hm hc hs => ?_⟩
    have c := (F m).1 hc
    refine h2 m hm c ?_
    rw [← E0 h1, ← E m c]; exact hs

/-! ### Measurability -/

/-- Kind and side of a slot do not depend on the sample. -/
def kd (i : ℕ × ℕ) : Fin 3 :=
  if (callerIndex i.2).2.2 = [] then 0 else if Even (callerIndex i.2).2.2.length then 2 else 1
def sd (i : ℕ × ℕ) : Bool := decide ((if (callerIndex i.2).2.1 then Side.left else Side.right) = Side.left)

theorem measurable_scalar (s : ℕ) : Measurable fun b : ComparisonBase => b.scalar s := by
  have h : Measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum) := comap_measurable _
  exact (measurable_pi_apply s).comp h.fst

theorem measurable_scalars : Measurable ComparisonBase.scalar := measurable_pi_iff.2 measurable_scalar

theorem measurable_roots (s : ℕ) : Measurable fun b : ComparisonBase => b.roots s := by
  have h : Measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum) := comap_measurable _
  exact (measurable_pi_apply s).comp h.snd.snd.fst

theorem meas_rooted {p : ℕ → AuxiliaryField → Prop} (h : ∀ r, MeasurableSet {J | p r J}) (s : ℕ) :
    MeasurableSet {b : ComparisonBase | p (b.roots s) (b.scalar s)} := by
  have e : {b : ComparisonBase | p (b.roots s) (b.scalar s)} =
      ⋃ r, {b | b.roots s = r} ∩ {b | p r (b.scalar s)} := by
    ext b; simp
  rw [e]
  exact MeasurableSet.iUnion fun r => (measurable_roots s (measurableSet_singleton r)).inter (measurable_scalar s (h r))

theorem fun_rooted {Y : Type} [MeasurableSpace Y] {f : ℕ → AuxiliaryField → Y} (h : ∀ r, Measurable (f r)) (s : ℕ) :
    Measurable fun b : ComparisonBase => f (b.roots s) (b.scalar s) :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × AuxiliaryField => f p.1 p.2) h).comp
    ((measurable_roots s).prodMk (measurable_scalar s))

variable (hs : CallerFamilyMeasurable) (hh : U6_1h) (hL : ∀ n, Measurable (L n))
include hs hh hL

theorem meas_cn (i : ℕ × ℕ) : MeasurableSet {b | Cn d L b i} := meas_rooted (fun r => measurable_canonAt hs hh hL r _ _ _) i.1

theorem meas_dom (i : ℕ × ℕ) : Measurable fun b => (rd d L b i).node.domain :=
  fun_rooted (f := fun r J => (modelCaller d L J r (callerIndex i.2).1 (if (callerIndex i.2).2.1 then Side.left else Side.right)
    (callerIndex i.2).2.2).node.domain) (fun r => (goodNode_model hs hh hL r _ _ _).1) i.1

theorem meas_mean (i : ℕ × ℕ) : Measurable fun b => (rd d L b i).node.mean :=
  fun_rooted (f := fun r J => (modelCaller d L J r (callerIndex i.2).1 (if (callerIndex i.2).2.1 then Side.left else Side.right)
    (callerIndex i.2).2.2).node.mean) (fun r => (goodNode_model hs hh hL r _ _ _).2.1) i.1

theorem meas_same (i j : ℕ × ℕ) : MeasurableSet {b | SameCaller (rd d L b i) (rd d L b j)} := by
  let _ := window_standardBorel
  exact (measurableSet_eq_fun (meas_dom hs hh hL i) (meas_dom hs hh hL j)).inter
    ((measurableSet_eq_fun (meas_mean hs hh hL i) (meas_mean hs hh hL j)).inter
      ((MeasurableSet.const (kd i = kd j)).inter
        (MeasurableSet.const (sd i = sd j))))

theorem meas_prs (i : ℕ × ℕ) : MeasurableSet {b | Prs d L b i} := by
  refine (meas_cn hs hh hL i).inter ?_
  have e : {b | ∀ m < i.2, Cn d L b (i.1, m) → ¬ SameCaller (rd d L b (i.1, m)) (rd d L b i)} =
      ⋂ m, ⋂ (_ : m < i.2), {b | Cn d L b (i.1, m) → ¬ SameCaller (rd d L b (i.1, m)) (rd d L b i)} := by
    ext b; simp
  show MeasurableSet {b | ∀ m < i.2, Cn d L b (i.1, m) → ¬ SameCaller (rd d L b (i.1, m)) (rd d L b i)}
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    (meas_cn hs hh hL (i.1, m)).imp (meas_same hs hh hL (i.1, m) i).compl

omit hs hh hL

/-- What a caller shows in `V`, with the flag of the root rim. -/
def key (V : Window) (C : UnroutedCaller) : Window × Bool := (C.node.domain ⊓ V, decide (C.kind = 0))

theorem key_iff {V : Window} {C C' : UnroutedCaller} : key V C = key V C' ↔
    C.node.domain ⊓ V = C'.node.domain ⊓ V ∧ decide (C.kind = 0) = decide (C'.kind = 0) := Prod.ext_iff

theorem model_kind (J : AuxiliaryField) (r n : ℕ) (s : Side) (a : List ℕ) : (modelCaller d L J r n s a).kind =
    if a = [] then 0 else if Even a.length then 2 else 1 := rfl

theorem rd_kind (b : ComparisonBase) (i : ℕ × ℕ) : (rd d L b i).kind = kd i := by rw [rd, model_kind, kd]

theorem meas_cut {X : Type} [MeasurableSpace X] {f g : X → Window} (hf : Measurable f) (hg : Measurable g) (V : Window) :
    MeasurableSet {x | f x ⊓ V = g x ⊓ V} := by
  let _ := window_standardBorel
  have h : ∀ {f : X → Window}, Measurable f → Measurable fun x => f x ⊓ V := fun {f} hf => by
    have m : Measurable fun x => (f x, V) := hf.prodMk measurable_const
    exact Lib.N2_3.measurable_inf_window.comp m
  exact measurableSet_eq_fun (h hf) (h hg)

theorem meas_key (hs : CallerFamilyMeasurable) (hh : U6_1h) (hL : ∀ n, Measurable (L n)) (V : Window) (i j : ℕ × ℕ) :
    MeasurableSet {b | key V (rd d L b i) = key V (rd d L b j)} := by
  have e : {b | key V (rd d L b i) = key V (rd d L b j)} =
      {b | (rd d L b i).node.domain ⊓ V = (rd d L b j).node.domain ⊓ V} ∩
        {_b | decide (kd i = 0) = decide (kd j = 0)} := by
    ext b
    show key V (rd d L b i) = key V (rd d L b j) ↔ _
    rw [key_iff, rd_kind, rd_kind]; rfl
  rw [e]
  exact (meas_cut (meas_dom hs hh hL i) (meas_dom hs hh hL j) V).inter (MeasurableSet.const _)

theorem kind_zero {r n : ℕ} {s : Side} {a : List ℕ} : (modelCaller d L J r n s a).kind = 0 ↔ a = [] := by
  show (if a = [] then (0 : Fin 3) else if Even a.length then 2 else 1) = 0 ↔ a = []
  split_ifs with h h2 <;> simp [h]

end CriticalFK.P223
