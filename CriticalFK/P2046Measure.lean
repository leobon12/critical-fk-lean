import CriticalFK.P2046Defs
import CriticalFK.P564FanTree

/-! P2046: the rule is Borel in the tape. For a fixed map the statement that the table gives the ball B to the side s is a countable
combination of statements on the trace and the target of each caller. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P2046
open I01 P1856 P564
open P564 (entryCaller entryTape)

attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

section Map
variable {k : ℕ} (y : ST1.Sample (ST4.size k))

/-- A statement on the trace and the target of a caller is Borel. -/
theorem trace_prop (c : Cl y) (G : List (Ev y) → Option ℕ → Prop) :
    Measurable fun u : Seeds => G (callerTrace (k := k) (y,u) c) (c.target (y,u)) :=
  (measurable_of_countable fun q : List (Ev y) × Option ℕ => G q.1 q.2).comp
    ((callerTrace_measurable y c).prodMk (target_measurable y c))

/-- **The ball of a side is Borel in the seeds.** -/
theorem at_measurable (h : Table) (n : ℕ) (c : Cl y) (a : S12.Address) (s : S03.TutteSide (ST1.representative y.1)) (B : RationalBall) :
    Measurable fun u : Seeds => At (k := k) (y,u) h n c a s B := by
  induction n generalizing c a s with
  | zero => exact measurable_const
  | succ n ih =>
    have key : (fun u : Seeds => At (k := k) (y,u) h (n+1) c a s B) = fun u => ∃ w Bs, (a,w,Bs) ∈ h ∧
        ((Bs[(cuts (k := k) (y,u) h c a).ncard]? = some B ∧ ∀ l, Stays (k := k) (y,u) h c a l s) ∨
        (∃ l ∈ cuts (k := k) (y,u) h c a, Bs[(cuts (k := k) (y,u) h c a ∩ Iio l).ncard]? = some B ∧ Stays (k := k) (y,u) h c a l s ∧
          ∀ z, stateAt (k := k) (y,u) c l = some z → s ∉ z.disk.sides ∨
            ∃ e : Ev y, (callerTrace (k := k) (y,u) c)[l]? = some e ∧ Glued (k := k) (y,fun _ => 0) z e s) ∨
        ∃ (i : ℕ) (w' : ℚ × ℚ) (Bs' : List RationalBall) (l : ℕ) (z : PeelState (ST1.representative y.1)) (e : Ev y)
          (s' : S03.TutteSide (ST1.representative y.1)), (((a ++ [i],w',Bs') ∈ h ∧ stepOf (k := k) (y,u) c w' = some l ∧ stateAt (k := k) (y,u) c l = some z ∧
          (callerTrace (k := k) (y,u) c)[l]? = some e ∧
          ((s' = s ∧ s ∈ e.child.sides) ∨ Mate (k := k) (y,fun _ => 0) z e s s')) ∧
            At (k := k) (y,u) h n (detachedCaller (k := k) (y,u) c e) (a ++ [i]) s' B)) := by
      funext u
      simp only [At, and_assoc]
      rfl
    rw [key]
    refine .exists fun w => .exists fun Bs => .and measurable_const (.or ?_ (.or ?_ ?_))
    · exact trace_prop y c fun tr _ => Bs[({l | ∃ i w Bs, (a ++ [i],w,Bs) ∈ h ∧
        (tr.findIdx? fun e => decide ((w.1 : ℝ) * c.disk.filling.1 < e.child.filling.1 ∧
          (e.child.filling.1 : ℝ) < w.2 * c.disk.filling.1)) = some l} : Set ℕ).ncard]? = some B ∧ ∀ l, s ∈ c.disk.sides ∧
        ∀ i ∈ ({l | ∃ i w Bs, (a ++ [i],w,Bs) ∈ h ∧
          (tr.findIdx? fun e => decide ((w.1 : ℝ) * c.disk.filling.1 < e.child.filling.1 ∧
          (e.child.filling.1 : ℝ) < w.2 * c.disk.filling.1)) = some l} : Set ℕ), i < l → ∀ e, tr[i]? = some e → s ∈ e.after.disk.sides
    · exact trace_prop y c fun tr t =>
        let S : Set ℕ := {l | ∃ i w Bs, (a ++ [i],w,Bs) ∈ h ∧
          (tr.findIdx? fun e => decide ((w.1 : ℝ) * c.disk.filling.1 < e.child.filling.1 ∧
          (e.child.filling.1 : ℝ) < w.2 * c.disk.filling.1)) = some l}
        ∃ l ∈ S, Bs[(S ∩ Iio l).ncard]? = some B ∧ (s ∈ c.disk.sides ∧ ∀ i ∈ S, i < l → ∀ e, tr[i]? = some e → s ∈ e.after.disk.sides) ∧
          ∀ z : PeelState (ST1.representative y.1),
            (if l = 0 then t.map fun t => (⟨c.disk,frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ : PeelState _)
              else (tr[l-1]?).map (·.after)) = some z → s ∉ z.disk.sides ∨
                ∃ e : Ev y, tr[l]? = some e ∧ Glued (k := k) (y,fun _ => 0) z e s
    · refine .exists fun i => .exists fun w' => .exists fun Bs' => .exists fun l => .exists fun z => .exists fun e =>
        .exists fun s' => .and ?_ ?_
      · exact trace_prop y c fun tr t => (a ++ [i],w',Bs') ∈ h ∧
          (tr.findIdx? fun e => decide ((w'.1 : ℝ) * c.disk.filling.1 < e.child.filling.1 ∧
            (e.child.filling.1 : ℝ) < w'.2 * c.disk.filling.1)) = some l ∧
          (if l = 0 then t.map fun t => (⟨c.disk,frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ : PeelState _)
              else (tr[l-1]?).map (·.after)) = some z ∧ tr[l]? = some e ∧
          ((s' = s ∧ s ∈ e.child.sides) ∨ Mate (k := k) (y,fun _ => 0) z e s s')
      · exact measurable_varying (B := Prop) (f := fun u (d : Cl y) => At (k := k) (y,u) h n d (a ++ [i]) s' B)
          (fun d => ih d (a ++ [i]) s') (detachedCaller_measurable y c e)

theorem gives_measurable (h : Table) (c : Cl y) (s : S03.TutteSide (ST1.representative y.1)) (B : RationalBall) :
    Measurable fun u : Seeds => Gives (k := k) (y,u) h c s B := .exists fun n => at_measurable y h n c [] s B

end Map

/-- **The balls of the rule are Borel in the tape.** -/
theorem ruled_measurable (h : Table) (g : Guide) (F : S08.Filling) (n : ℕ) (B : RationalBall) :
    Measurable fun u : Seeds => Ruled h g F u n B := by
  unfold Ruled
  cases hJ : joinedDisk F.2 with
  | none => simp only [reduceCtorEq, false_and, exists_false]; exact measurable_const
  | some J =>
    simp only [Option.some.injEq, exists_eq_left']
    refine .exists fun s => .and measurable_const ?_
    have h1 : Measurable fun u : Seeds => entryTape J u (modeOf g) :=
      (entryTape_measurable J).comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable (β := FanCaller (ST1.representative J.sample.1)) fun u : Seeds => entryCaller J (entryTape J u (modeOf g)) (modeOf g) :=
      (entryCaller_measurable J).comp (h1.prodMk measurable_const)
    exact measurable_varying (B := Prop) (f := fun u (d : Cl J.sample) => Gives (k := J.index) (J.sample,entryTape J u (modeOf g)) h d s B)
      (fun d => (gives_measurable J.sample h d s B).comp h1) h2

theorem flatMap_measurable {α β Ω : Type} [MeasurableSpace Ω] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass (List β)]
    (l : List α) (f : α → Ω → List β) (hf : ∀ a, Measurable (f a)) : Measurable fun ω => l.flatMap fun a => f a ω := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact (measurable_from_prod_countable_left (f := fun q : List β × List β => q.1 ++ q.2) fun b =>
      measurable_of_countable fun a : List β => a ++ b).comp ((hf a).prodMk ih)

theorem filterMap_measurable {α β Ω : Type} [MeasurableSpace Ω] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass (List β)]
    (l : List α) (p : α → Ω → Prop) (hp : ∀ a, Measurable (p a)) (f : α → β) :
    Measurable fun ω => l.filterMap fun a => if p a ω then some (f a) else none := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have h1 : (fun ω => (a :: l).filterMap fun a => if p a ω then some (f a) else none) = fun ω =>
        if p a ω then f a :: l.filterMap (fun a => if p a ω then some (f a) else none)
          else l.filterMap fun a => if p a ω then some (f a) else none := by
      funext ω
      by_cases h : p a ω <;> simp [h]
    rw [h1]
    exact .ite (measurableSet_setOfPred.2 (hp a)) ((measurable_of_countable (List.cons (f a))).comp ih) ih

theorem ruleOf_measurable (F : Option S08.Filling) (P : Slots) (t : Hint) : Measurable fun u : Seeds => ruleOf F P u t := by
  rcases t with _ | ⟨h, g⟩
  · exact measurable_const
  cases F with
  | none => exact measurable_const
  | some F =>
    simp only [ruleOf]
    exact flatMap_measurable P _ fun q => filterMap_measurable (ballsOf h) _ (fun B => ruled_measurable h g F q.2 B) _

/-- The rule for the disk number e, from the reading `fill` of its filling and the reading `pos` of its places. -/
def ruleAt (fill : Data → ℕ → Option S08.Filling) (pos : Data → ℕ → Slots) (e h : ℕ) (v : Data × BlockSeeds) : List Entry :=
  ruleOf (fill v.1 e) (pos v.1 e) (v.2 e) ((Encodable.decode h).getD none)

theorem ruleAt_measurable (fill : Data → ℕ → Option S08.Filling) (pos : Data → ℕ → Slots) (e h : ℕ) : Measurable (ruleAt fill pos e h) :=
  measurable_from_prod_countable_right fun d => (ruleOf_measurable (fill d e) (pos d e) _).comp (measurable_pi_apply e)

/-- Every triangle side of the filling gets a ball. -/
def Complete (h : Table) (g : Guide) (F : S08.Filling) (u : Seeds) : Prop :=
  ∀ n, (∀ J, joinedDisk F.2 = some J → ∀ t, J.interior.sides[n]? = some (.inl t) → ∃ B ∈ ballsOf h, Ruled h g F u n B)

theorem complete_measurable (h : Table) (g : Guide) (F : S08.Filling) : Measurable fun u : Seeds => Complete h g F u := by
  unfold Complete
  cases hJ : joinedDisk F.2 with
  | none => simp only [reduceCtorEq, false_imp_iff, implies_true]; exact measurable_const
  | some J =>
    simp only [Option.some.injEq, forall_eq']
    refine .forall fun n => .forall fun t => .imp measurable_const (.exists fun B => .and measurable_const ?_)
    exact ruled_measurable h g F n B

/-- The same for the disk number e of a raw block; its perimeter is positive. -/
def CompleteAt (fill : Data → ℕ → Option S08.Filling) (e : ℕ) (t : Hint) (v : Data × BlockSeeds) : Prop :=
  match t, fill v.1 e with
  | some (h,g), some F => 0 < F.1 ∧ Complete h g F (v.2 e)
  | none, some _ => False
  | _, none => True

theorem completeAt_measurable (fill : Data → ℕ → Option S08.Filling) (e : ℕ) (t : Hint) : Measurable (CompleteAt fill e t) := by
  refine measurable_from_prod_countable_right fun d => ?_
  unfold CompleteAt
  dsimp only
  rcases t with _ | ⟨h, g⟩ <;> cases fill d e with
  | none => exact measurable_const
  | some F => first | exact measurable_const | exact .and measurable_const ((complete_measurable h g F).comp (measurable_pi_apply e))

end CriticalFK.P2046
