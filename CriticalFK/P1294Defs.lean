import CriticalFK.P559Plan

/-! Recognition of an actual continuation from the payload of its disk and its
entry mode. A nonroot node is reached through inherited labels only (a "chain"
node, whose route is a piece of one query route) or it lies below a first fresh
birth (which is a child of the root of the same query). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1294
open I01 P559

abbrev Labels := ℕ → Unit ⊕ ℝ
abbrev Order := ℕ → Unit ⊕ ℕ
/-- Sign, direction, labels and their order: what is passed on at a birth. -/
abbrev Marks := Bool × Bool × Labels × Order
/-- All coordinates of a node except number and area. -/
abbrev BareShape := Bool × Bool × ℝ × ℝ≥0∞ × S12.SidePath × Labels × Order

def nodeSource (v : S12.PrimaryNode) : ℝ := v.2.2.2.1
def nodeLife (v : S12.PrimaryNode) : ℝ≥0∞ := v.2.2.2.2.1
def nodePath (v : S12.PrimaryNode) : S12.SidePath := v.2.2.2.2.2.2.1
def nodeLabels (v : S12.PrimaryNode) : Labels := v.2.2.2.2.2.2.2.1
def nodeMarks (v : S12.PrimaryNode) : Marks :=
  (v.2.1, v.2.2.1, v.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2)

def bare : Unit ⊕ S12.PrimaryNode → Unit ⊕ BareShape
  | .inl u => .inl u
  | .inr v => .inr (v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.2)

/-- Size of the jump of a side path at a time. -/
def jumpSize (w : S12.SidePath) (s : ℝ≥0) : ℝ := ‖w s - Function.leftLim (fun t => w t) s‖

/-- The jump at time s is the one of rank k before the lifetime: exactly k
jumps are larger, and no other jump has the same size. -/
def RankedJump (w : S12.SidePath) (T : ℝ≥0∞) (k : ℕ) (s : ℝ≥0) : Prop :=
  0 < s ∧ (s : ℝ≥0∞) < T ∧ 0 < jumpSize w s ∧
    {r : ℝ≥0 | (r : ℝ≥0∞) < T ∧ jumpSize w s < jumpSize w r}.Finite ∧
    {r : ℝ≥0 | (r : ℝ≥0∞) < T ∧ jumpSize w s < jumpSize w r}.ncard = k ∧
    ∀ r : ℝ≥0, (r : ℝ≥0∞) < T → jumpSize w r = jumpSize w s → r = s

/-- The first label strictly inside the boundary of the present disk. A label
outside the disk is read as 1, the active slot as 0. -/
def FirstLabel (l : Labels) (j : ℕ) (r : ℝ) : Prop :=
  l j = .inr r ∧ 0 < r ∧ r < 1 ∧ ∀ i < j, ∀ s, l i = .inr s → ¬ (0 < s ∧ s < 1)

/-- Node a is reached from the root by inherited births only; s is the total
time spent on the way to its birth. -/
inductive Chain (T : S12.PrimaryInput) : S12.Address → ℝ≥0 → Prop
  | root : Chain T [] 0
  | step {a s v w k r} : Chain T a s → T a = .inr v →
      RankedJump (nodePath v) (nodeLife v) k r → T (a ++ [k]) = .inr w →
      nodeSource w = 0 → Chain T (a ++ [k]) (s+r)

/-- The hypothetical continuation with source zero and target window [l,r]. -/
def windowTree (u : BlockPayload) (i : ℕ) (l r : ℚ) : S12.PrimaryInput :=
  payloadTree u i (windowsCode [(l,r)] + 1)

/-- A property of all queries whose window is a small neighbourhood of p. -/
def NearWindow (u : BlockPayload) (i : ℕ) (p : ℝ) (S : S12.PrimaryInput → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ l r : ℚ, p - δ < l → (l : ℝ) < p → p < r → (r : ℝ) < p + δ →
    S (windowTree u i l r)

def Numbered (T : S12.PrimaryInput) : Prop := ∀ a v, T a = .inr v → v.1 = Encodable.encode a

abbrev StartRule := BlockPayload × EntryMode → EuclideanSpace ℝ (Fin 2)
def RootEntry (f : StartRule) (u : BlockPayload) (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  ∃ v, T [] = .inr v ∧ nodeLabels v = e.2.2.1 ∧ (nodeMarks v).2.2.2 = e.2.2.2 ∧
    nodePath v 0 = f (u,e)

def Births (T : S12.PrimaryInput) : Prop :=
  ∀ a s v, Chain T a s → T a = .inr v → ∀ k,
    (∃ w, T (a ++ [k]) = .inr w) ∧ ∃ r, RankedJump (nodePath v) (nodeLife v) k r

/-- none: the child starts afresh; some: it inherits these labels. -/
abbrev ChildRule := S12.SidePath × Labels × Order × ℝ≥0 → Option (EuclideanSpace ℝ (Fin 2) × Marks)
def Transmits (g : ChildRule) (T : S12.PrimaryInput) : Prop :=
  ∀ a s v k r w, Chain T a s → T a = .inr v → RankedJump (nodePath v) (nodeLife v) k r →
    T (a ++ [k]) = .inr w →
    g (nodePath v, nodeLabels v, (nodeMarks v).2.2.2, r) =
      if nodeSource w = 0 then some (nodePath w 0, nodeMarks w) else none

def Targets (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  ∀ a s v, Chain T a s → T a = .inr v →
    ∃ j r p, FirstLabel (nodeLabels v) j r ∧ e.2.2.1 j = .inr p

/-- The route stays away from the end point before its lifetime, tends to it
there, and is constant afterwards. -/
def Lifetimes (T : S12.PrimaryInput) : Prop :=
  ∀ a s v, Chain T a s → T a = .inr v → 0 < nodeLife v ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < nodeLife v → ∃ ε : ℝ, 0 < ε ∧ ∀ q ≤ t, ε ≤ ‖nodePath v q‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, (t : ℝ≥0∞) < nodeLife v ∧ ‖nodePath v t‖ < ε) ∧
    ∀ t : ℝ≥0, nodeLife v ≤ t → nodePath v t = 0

def Routes (i : ℕ) (u : BlockPayload) (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  ∀ a s v j r p, Chain T a s → T a = .inr v → FirstLabel (nodeLabels v) j r →
    e.2.2.1 j = .inr p → ∀ t : ℝ≥0, (t : ℝ≥0∞) < nodeLife v →
      NearWindow u i p fun Q => ((s+t : ℝ≥0) : ℝ≥0∞) < rootDuration Q ∧
        ∀ q ≤ t, rootPath Q (s+q) - rootPath Q s = nodePath v q - nodePath v 0

def FreshBirths (i : ℕ) (u : BlockPayload) (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  ∀ a s v j r p k q w, Chain T a s → T a = .inr v → FirstLabel (nodeLabels v) j r →
    e.2.2.1 j = .inr p → RankedJump (nodePath v) (nodeLife v) k q →
    T (a ++ [k]) = .inr w → nodeSource w ≠ 0 →
      NearWindow u i p fun Q => ∃ m, RankedJump (rootPath Q) (rootDuration Q) m (s+q) ∧
        ∀ b, bare (T (a ++ k :: b)) = bare (Q (m :: b))

/-- A property of every entry which is not fresh, almost surely for the common
null sets of all mark bounds; `α` is a rule which may depend on the entry only. -/
def OnEntries (α : Type) (S : α → ℕ → BlockPayload → EntryMode → S12.PrimaryInput → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable → ∀ (b : Fin c.blocks) i,
    ∃ f : α, ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false →
      S f i (localInput c b x).1 ((localInput c b x).2 i) (continuation c b i x)

end CriticalFK.P1294
