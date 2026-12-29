import CriticalFK.I01TopActual7

/-! P1163: subtrees of the primary tree, and the packing of a cut. -/
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P1163
open I01

def rekey (birth : ℕ) : Unit ⊕ S12.PrimaryNode → Unit ⊕ S12.PrimaryNode :=
  Sum.map id (fun v => (birth, v.2))

theorem measurable_rekey (birth : ℕ) : Measurable (rekey birth) :=
  measurable_id.sumMap (measurable_const.prodMk measurable_snd)

/-- Address of a continuation node inside the two-root primary encoding. -/
def below (a b : S12.Address) : S12.Address :=
  if a = [] then match b with
    | [] => []
    | i :: tail => (i + 1) :: tail
  else a ++ b

def subtree (a : S12.Address) (T : S12.PrimaryInput) : S12.PrimaryInput :=
  fun b => rekey (Encodable.encode b) (T (below a b))

theorem measurable_subtree (a : S12.Address) : Measurable (subtree a) := by
  exact measurable_pi_iff.2 fun b =>
    (measurable_rekey _).comp (measurable_pi_apply _)

/-- Put the two central callers back into the primary address convention. -/
def joinCentral (T : S12.PrimaryInput × S12.PrimaryInput) : S12.PrimaryInput
  | [] => rekey (Encodable.encode ([] : S12.Address)) (T.1 [])
  | 0 :: a => rekey (Encodable.encode (0 :: a)) (T.2 a)
  | (i + 1) :: a => rekey (Encodable.encode ((i + 1) :: a)) (T.1 (i :: a))

theorem measurable_joinCentral : Measurable joinCentral := by
  refine measurable_pi_iff.2 fun a => ?_
  cases a with
  | nil => exact (measurable_rekey _).comp ((measurable_pi_apply []).comp measurable_fst)
  | cons i a =>
    cases i with
    | zero => exact (measurable_rekey _).comp ((measurable_pi_apply a).comp measurable_snd)
    | succ i => exact ((measurable_rekey _).comp ((measurable_pi_apply (i :: a)).comp measurable_fst))

theorem joinCentral_subtrees (T : S12.PrimaryInput)
    (h : ∀ a v, T a = .inr v → v.1 = Encodable.encode a) :
    joinCentral (subtree [] T, subtree [0] T) = T := by
  funext a
  have hr (a : S12.Address) (n : ℕ) :
      rekey (Encodable.encode a) (rekey n (T a)) = T a := by
    cases he : T a with
    | inl v => cases v; rfl
    | inr v =>
      simp only [rekey, Sum.map_inr]
      exact congrArg Sum.inr (Prod.ext (h a v he).symm rfl)
  cases a with
  | nil => exact hr [] _
  | cons i a =>
    cases i with
    | zero => exact hr (0 :: a) _
    | succ i => exact hr ((i + 1) :: a) _

theorem descendCaller_append {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (a b : S12.Address) :
    descendCaller x c (a ++ b) =
      (descendCaller x c a).bind (fun d => descendCaller x d b) := by
  induction a generalizing c with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, descendCaller]
    cases h : (callerChildren x c)[i]? with
    | none => rfl
    | some d => exact ih d

theorem finiteCaller_below (x : PalmSample) (a b : S12.Address) :
    finiteCaller x (below a b) =
      (finiteCaller x a).bind (fun d => descendCaller x.2.1 d b) := by
  cases a with
  | nil =>
    cases b with
    | nil => simp [below, descendCaller]
    | cons i b =>
      simp only [below, ite_true]
      unfold finiteCaller
      cases h : embeddedCut (markedLoop x) with
      | none => rfl
      | some pair => rfl
  | cons i a =>
    simp only [below, List.cons_ne_nil, ite_false, List.cons_append]
    unfold finiteCaller
    cases h : embeddedCut (markedLoop x) with
    | none => rfl
    | some pair =>
      cases i with
      | zero => exact descendCaller_append x.2.1 _ a b
      | succ i => exact descendCaller_append x.2.1 _ (i :: a) b

/-- Reading a caller from the primary tree needs a birth-number change,
even when the caller was already present at an ordinary address. -/
theorem subtree_finitePrimary (x : PalmSample) (a : S12.Address)
    (c : FanCaller (ST1.representative x.2.1.1.1))
    (hc : finiteCaller x a = some c) (P unit : ℝ) :
    subtree a (finitePrimary x P unit) = callerTree x.2.1 c P unit := by
  funext b
  simp only [subtree, finitePrimary, finiteCaller_below, hc, Option.bind_some, callerTree]
  cases h : descendCaller x.2.1 c b <;> rfl

def packCut (c : FiniteChartCode) (z : ChartCut c) :
    OutsideData × (Fin c.blocks → TreeArray) :=
  (outsideOf c z, fun b => z.2.2 (some b))

def unpackCut (c : FiniteChartCode)
    (z : OutsideData × (Fin c.blocks → TreeArray)) : ChartCut c :=
  (z.1.1,
    (fun b => match b with
      | none => z.1.2.2.1
      | some b => z.1.2.1 b.val),
    fun b => match b with
      | none => z.1.2.2.2
      | some b => z.2 b)

theorem measurable_packCut (c : FiniteChartCode) : Measurable (packCut c) :=
  (measurable_outsideOf c).prodMk (measurable_pi_iff.2 fun b =>
    (measurable_pi_apply (some b)).comp measurable_snd.snd)

theorem measurable_unpackCut (c : FiniteChartCode) : Measurable (unpackCut c) := by
  refine measurable_fst.fst.prodMk
    ((measurable_pi_iff.2 fun b => ?_).prodMk (measurable_pi_iff.2 fun b => ?_))
  · cases b with
    | none => exact measurable_fst.snd.snd.fst
    | some b => exact (measurable_pi_apply b.val).comp measurable_fst.snd.fst
  · cases b with
    | none => exact measurable_fst.snd.snd.snd
    | some b => exact (measurable_pi_apply b).comp measurable_snd

@[simp] theorem unpackCut_packCut (c : FiniteChartCode) (z : ChartCut c) :
    unpackCut c (packCut c z) = z := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext b
    cases b <;> simp [unpackCut, packCut, outsideOf]
  · funext b
    cases b <;> rfl

theorem packCut_injective (c : FiniteChartCode) : Function.Injective (packCut c) :=
  Function.LeftInverse.injective (unpackCut_packCut c)

end CriticalFK.P1163
