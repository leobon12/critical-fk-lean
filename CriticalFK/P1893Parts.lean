import CriticalFK.P1893Tree
import CriticalFK.P965Assembly

/-! P1893. The statements between the pieces of the plan for the surgery. Nothing is proved here. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1893
open I01 P1402
open P1302 (callers childStep readsTarget setTape)
open P1751 (requests rimLen npart npMass Even)
open P1752 (spots Twin pieceOf isCut ringId)
open H22 (IsProper Shows TakenBy pool layout hidden)
open P965 (IsCut Fixed targetAt transportRead)

/-- A prescribed chart which is legal is the chart of a map. -/
def Build : Prop := ∀ (c : FiniteChartCode) (B : Blueprint) (W : Views), Legal c B W → Selects c B →
  S03.centralWindow B.runs.length B.runs.sum →
    ∃ y : PalmSample, y.2.2.2 = false ∧ P1920.Aimed c y ∧ (∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1) ∧ Plays c B W y

/-- The class of a typical chart has positive mass. -/
def Mass : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P : ℝ, 1 < P → ∀ m x, Draft c P m x → codeAt c P m x = c →
  pairLaw P (H22.cls c P m x) ≠ 0

/-- Lists for the births of the chart x: every caller which shows its target finds one, a reader the same entry as in x, and the
last entry is taken (first half of `FitsAt`). -/
def ListsOk (c : FiniteChartCode) (x : PalmSample) (G : S12.Address → Option (ℕ × List ℕ)) : Prop :=
  ∀ b ∈ callers c, (poolBirth x b ≠ b → G b = none) ∧ (poolBirth x b = b → ∃ l, G b = some (rimLen x b, l) ∧
    (∀ v ∈ l, v < rimLen x b) ∧
    (∀ a ∈ callers c, poolBirth x a = b → Shows c a b → ∃ i, TakenBy x b a l i ∧
      (readsTarget c a → targetPoolIndex x a = some i ∧ ∀ q, pool c x b = some q → l[i]? = q.2[i]?)) ∧
    (l ≠ [] → ∃ a ∈ callers c, poolBirth x a = b ∧ Shows c a b ∧ TakenBy x b a l (l.length - 1)))

/-- The same map with another tape: only the target lists change, and only loose callers see it. -/
structure Retaped (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (u : Seeds) : Prop where
  draft : Draft c P m (setTape x u)
  key : keyOf c P m (setTape x u) = keyOf c P m x
  layout : layout c P m (setTape x u) = layout c P m x
  npart : npart c P m (setTape x u) = npart c P m x
  npMass : ∀ n, npMass c P m (setTape x u) n = npMass c P m x n
  spots : spots c (setTape x u) P m = spots c x P m
  kind : SameKind c P m x P m (setTape x u)
  caller : ∀ a ∈ callers c, mosaicCaller (setTape x u) a = mosaicCaller x a
  reader : ∀ a, readsTarget c a → mosaicTrace (setTape x u) a = mosaicTrace x a ∧
    ∀ i, mosaicState (setTape x u) a i = mosaicState x a i

/-- Any lists which are admissible can be written on the tape; the new code is read off the old interfaces with the new targets. -/
def Relist : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P : ℝ, 1 < P → ∀ m x, Draft c P m x →
  ∀ G, ListsOk c x G → ∀ T : S12.Address → ℕ, (∀ a, Loose c x a → ∀ q, G (poolBirth x a) = some q → Finds x (poolBirth x a) a q.2 (T a)) →
    ∃ u, Retaped c P m x u ∧ (callers c).map (pool c (setTape x u)) = (callers c).map G ∧
      (∀ a, Loose c x a → ∀ d, mosaicCaller x a = some d → targetAt (setTape x u) a = d.disk.boundary.idxOf (T a)) ∧
      codeAt c P m (setTape x u) = codeFrom c.key c.groups (ifaceWith c P m x T)

/-- The map y shows the requests in the same order as the chart x. -/
structure Parallel (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (m' : MosaicMarks) (y : PalmSample) : Prop where
  kind : SameKind c P m x P' m' y
  shape : marksHaveShape (requests c) m'
  window : ∀ r ∈ requests c, ∀ t ∈ r.times, t.Interior m'
  caller : ∀ a ∈ callers c, 0 < P965.rimLen y a
  index : ∀ a, readsTarget c a → targetPoolIndex y a = targetPoolIndex x a
  cut : ∀ a ∈ callers c, ∀ t, IsCut c.key.requests a t → stp c P' m' y a t ≤ (mosaicTrace y a).length
  desig : ∀ i r, (requests c)[i]? = some r → r.isJump = true → (designatedStep y P' (requests c) m' r.address i).isSome
  ring : ∀ i r, (requests c)[i]? = some r → isCut r = true → (pieceOf c y P' m' i r).outerStart < (pieceOf c y P' m' i r).outerStop ∧
    (pieceOf c y P' m' i r).outerStop ≤ (P1302.place (pieceOf c y P' m' i r)).2
  slices : ∀ i j a b, (requests c)[i]? = some a → (requests c)[j]? = some b → isCut a = true → isCut b = true →
    ringId c x P m i a = ringId c x P m j b → ((pieceOf c y P' m' i a).outerStop ≤ (pieceOf c y P' m' j b).outerStart ↔
      (pieceOf c x P m i a).outerStop ≤ (pieceOf c x P m j b).outerStart)
  /-- A window may reach beyond 1: no ring mark lies there, and a mark at the end of its ring stays there. -/
  unit : ∀ r ∈ requests c, isCut r = true → ∀ t ∈ r.times, mosaicTime m' t ≤ 1 ∧ (mosaicTime m t = 1 → mosaicTime m' t = 1)

/-- All clauses of a good chart but the code read only the order. -/
def Order : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P P' : ℝ, 1 < P → 1 < P' → ∀ m x m' y, Draft c P m x → Parallel c P m x P' m' y →
  P1300.SidesBalanced c P' y m' → y.2.2.2 = false → 0 < palmBlue y → S03.centralWindow (palmBlue y) (palmRed y) → P1920.Aimed c y →
    (∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1) → Draft c P' m' y

/-- At one key and one choice of marks the nuisance data may be exchanged. -/
def Exchange : Prop := OnScales fun c bound P => Near c P fun j k => ∀ m x, boundedChartMarks c bound m → Draft c (P j) m x →
  codeAt c (P j) m x = c → keyOf c (P j) m x = k → ∀ n, npMass c (P j) m x n ≠ 0 → Even c (P j) n →
    ∃ y, Draft c (P j) m y ∧ codeAt c (P j) m y = c ∧ keyOf c (P j) m y = k ∧ hidden c (P j) m y = hidden c (P j) m x ∧ npart c (P j) m y = n

/-- Almost all scales are typical. -/
def Typical : Prop := OnScales fun c _ P => ∀ R₀ : Measure ChartScales,
  S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀ → R₀ {s | ¬ Generic c s} = 0

/-- Charts of one kind whose keys tend to a typical scale have settled readings. -/
def Settle : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s → ∀ J M X,
  Approach c bound P ok s J M X → (∀ i j, SameKind c (P (J i)) (M i) (X i) (P (J j)) (M j) (X j)) → Firm c (fun i => P (J i)) M X

/-- Twins without a statement on their code. -/
def TwinDrafts : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s →
  ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ k, KeyFine c (P j) k → ok j k → keyScales c (P j) k ∈ V →
    ∀ m x, boundedChartMarks c bound m → Draft c (P j) m x → codeAt c (P j) m x = c → keyOf c (P j) m x = k → IsProper (spots c x (P j) m) →
      ∀ j' ≥ n₀, ∀ k', KeyFine c (P j') k' → ok j' k' → keyScales c (P j') k' ∈ V →
        ∃ u' y, boundedChartMarks c bound (u',m.2) ∧ Draft c (P j') (u',m.2) y ∧ keyOf c (P j') (u',m.2) y = k' ∧
          IsProper (spots c y (P j') (u',m.2)) ∧ Twin c k (m.2, spots c x (P j) m) k' (m.2, spots c y (P j') (u',m.2)) ∧
          SameKind c (P j) m x (P j') (u',m.2) y

/-- The loose targets of the charts y can be chosen as in the charts x. -/
def Matched : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ (Q Q' : ℕ → ℝ) (M M' : ℕ → MosaicMarks) (x y : ℕ → PalmSample),
  Firm c (inter Q Q') (inter M M') (inter x y) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℕ → Seeds,
    (∀ i, Retaped c (Q' (φ i)) (M' (φ i)) (y (φ i)) (u i)) ∧
    LooseSharp c (inter (Q ∘ φ) (Q' ∘ φ)) (inter (M ∘ φ) (M' ∘ φ)) (inter (x ∘ φ) fun i => setTape (y (φ i)) (u i))

/-- The two halves of the code settle along a regular sequence. -/
def PortsSettle : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ Q M X, Firm c Q M X → LooseSharp c Q M X →
  Fixed fun j => (codeAt c (Q j) (M j) (X j)).ports
def TransportsSettle : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ Q M X, Firm c Q M X → LooseSharp c Q M X →
  ∀ i k i' k', Fixed fun j => transportRead (X j) (Q j) c.key.requests (M j) (i, true, k) (i', false, k')

end CriticalFK.P1893
