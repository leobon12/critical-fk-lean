import CriticalFK.P504Near
import CriticalFK.P504Inner
import CriticalFK.P504Words
import CriticalFK.P503Represents

/-! One peeling step: both children sit in the parent without longer distances, they cover
its vertices, and their roots are at most three edges from the root of the parent. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P504
open S03 I01 S08 P160 F14

def Lip {p q : ℕ} {C : Disk p} {T : Disk q} (g : Site C → Site T) : Prop :=
  ∀ (n : ℕ) (u v : Site C), Near C n u v → Near T n (g u) (g v)

theorem face_step {l q p : ℕ} {side : Side} {runs : List ℕ} {D : Disk l} {E : Disk q}
    {T : Disk p} (h : FaceAssembly side runs D E T) :
    ∃ (gD : Site D → Site T) (gE : Site E → Site T), Lip gD ∧ Lip gE ∧
      Near T 3 (boundaryVertex T 0) (gD (boundaryVertex D 0)) ∧
      Near T 2 (boundaryVertex T 0) (gE (boundaryVertex E (ringRoot side runs.length q))) ∧
      ∀ v, (∃ u, gD u = v) ∨ ∃ u, gE u = v := by
  obtain ⟨h0, hl, hq, e, h1, h2, -, h3, -⟩ := h
  obtain ⟨r, hr, her⟩ := Option.map_eq_some_iff.1 h3
  have H := run_word side h0 hl hq (P487.pos_of_bd hr)
  have hK := P487.run_ct side runs
  revert e
  generalize runWord side runs = w at H hK
  intro e h1 h2 h3 her
  let s : FaceDart D E w.length → Site T := fun x => diskVertex T (e.symm x)
  have hf : ∀ x, e.symm (faceFlip D E x) = diskFlip T (e.symm x) := fun x =>
    e.injective (by rw [h1, e.apply_symm_apply, e.apply_symm_apply])
  have hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x := fun x => by
    change diskVertex T (e.symm (faceNext D E w (faceFlip D E x))) = diskVertex T (e.symm x)
    rw [show e.symm (faceNext D E w (faceFlip D E x)) = diskNext T (diskFlip T (e.symm x)) from
      e.injective (by rw [h2, h1, e.apply_symm_apply, e.apply_symm_apply]), P487.vertex_step]
  have nf : ∀ x, Near T 1 (s x) (s (faceFlip D E x)) := fun x => by
    change Near T 1 (diskVertex T (e.symm x)) (diskVertex T (e.symm (faceFlip D E x)))
    rw [hf]; exact near_flip _
  have hroot : boundaryVertex T 0 = s (.inl (.inr false)) := by
    rw [← P487.bd_vertex T hr]
    change _ = diskVertex T (e.symm (.inl (.inr false)))
    rw [← her, e.symm_apply_apply]
  have nroot : Near T 1 (boundaryVertex T 0) (s (.inl (.inr true))) := hroot ▸ nf _
  obtain ⟨gD, a1, a2, a3⟩ := disk_lift D (fun a => s (.inl (.inl (.inl a))))
    (s (.inr (⟨0, H.pos⟩, false))) (inner_step s H hs)
  obtain ⟨gE, b1, b2, b3⟩ := disk_lift E (fun a => s (.inl (.inl (.inr a))))
    (s (.inl (.inr false))) (outer_step s H hs)
  have lD : Lip gD := fun n u v h => h.map (fun a => e.symm (.inl (.inl (.inl a)))) gD
    (fun a => hf (.inl (.inl (.inl a)))) a1
  have lE : Lip gE := fun n u v h => h.map (fun a => e.symm (.inl (.inl (.inr a)))) gE
    (fun a => hf (.inl (.inl (.inr a)))) b1
  have cD : ∀ i a, boundaryDart D i = some a → s (.inl (.inl (.inl a))) = gD (boundaryVertex D i) :=
    fun i a ha => by rw [← P487.bd_vertex D ha, a1]
  have cE : ∀ i a, boundaryDart E i = some a → s (.inl (.inl (.inr a))) = gE (boundaryVertex E i) :=
    fun i a ha => by rw [← P487.bd_vertex E ha, b1]
  have n0 : Near T 2 (boundaryVertex T 0) (s (.inr (⟨0, H.pos⟩, false))) := by
    have hp := H.pos
    have h4 := nf (.inr (⟨w.length - 1, by omega⟩, true))
    rw [last_link s H hs (by simp only; omega)] at h4
    have h5 : cyclicNext (⟨w.length - 1, by omega⟩ : Fin w.length) = ⟨0, hp⟩ := Fin.ext (by
      change (w.length - 1 + 1) % w.length = 0
      rw [Nat.sub_add_cancel hp, Nat.mod_self])
    change Near T 1 _ (s (.inr (cyclicNext (⟨w.length - 1, by omega⟩ : Fin w.length), false))) at h4
    rw [h5] at h4
    exact nroot.trans h4
  refine ⟨gD, gE, lD, lE, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos l with hz | hz
    · rw [a2 hz]; exact n0.mono (by omega)
    · obtain ⟨a, ha⟩ := P487.bd_exists D hz 1
      rw [inner_first s H hs ha, cD 1 a ha] at n0
      exact n0.trans (lD _ _ _ (near_boundary D 0)).symm
  · rcases Nat.eq_zero_or_pos q with hz | hz
    · rw [b2 hz, hroot]; exact .refl _ _
    · by_cases hside : side = .left
      · obtain ⟨a, ha⟩ := P487.bd_exists E hz 0
        rw [ringRoot, ite_eq_left hside, ← cE 0 a ha, ← root_outer s H hs ha, hroot]
        exact .refl _ _
      · rw [ringRoot, ite_eq_right hside]
        obtain ⟨a, ha⟩ := P487.bd_exists E hz (runs.length - 1)
        have h4 := lE _ _ _ (near_boundary E ((runs.length + q - 2) % q))
        rw [P487.bv_mod E (show ((runs.length + q - 2) % q + 1) % q = (runs.length - 1) % q by
          rw [Nat.mod_add_mod, show runs.length + q - 2 + 1 = runs.length - 1 + q by omega,
            Nat.add_mod_right]), ← cE _ a ha,
          ← flip_root_outer s H hs (by rw [hK]; exact ha)] at h4
        exact nroot.trans h4.symm
  · have hr1 : ∃ u, gE u = s (.inl (.inr false)) := by
      rcases Nat.eq_zero_or_pos q with hz | hz
      · exact ⟨boundaryVertex E 0, b2 hz _⟩
      · obtain ⟨a, ha⟩ := P487.bd_exists E hz 0
        exact ⟨_, (cE 0 a ha).symm.trans (root_outer s H hs ha).symm⟩
    have hr2 : ∃ u, gE u = s (.inl (.inr true)) := by
      rcases Nat.eq_zero_or_pos q with hz | hz
      · rw [root_loop s hs (by omega)]; exact hr1
      · obtain ⟨a, ha⟩ := P487.bd_exists E hz (P487.ct w w.length - 1)
        exact ⟨_, (cE _ a ha).symm.trans (flip_root_outer s H hs ha).symm⟩
    have key : ∀ x, (∃ u, gD u = s x) ∨ ∃ u, gE u = s x := by
      rintro (((a | a) | (_ | _)) | ⟨i, (_ | _)⟩)
      · exact .inl ⟨_, a1 a⟩
      · exact .inr ⟨_, b1 a⟩
      · exact .inr hr1
      · exact .inr hr2
      · refine .inl ?_
        rcases Nat.eq_zero_or_pos l with hz | hz
        · refine ⟨boundaryVertex D 0, (a2 hz _).trans (inner_link_zero s H hs i.val i.isLt ?_).symm⟩
          have := cf_mono w (show i.val ≤ w.length from i.isLt.le)
          have := H.inner; omega
        · obtain ⟨a, ha⟩ := P487.bd_exists D hz (l - cf w i.val + 1)
          exact ⟨_, (cD _ a ha).symm.trans (inner_link s H hs i ha).symm⟩
      · refine .inr ?_
        rcases Nat.eq_zero_or_pos q with hz | hz
        · have h4 : 0 < P487.ct w (i.val + 1) := ct_pos H (Nat.succ_pos i.val)
          have h5 := P487.ct_mono w (show i.val + 1 ≤ w.length from i.isLt)
          have h6 := H.outer
          rw [outer_link_eq s H hs (w.length - (i.val + 1)) i (by have := i.isLt; omega) (by omega)]
          exact hr2
        · obtain ⟨a, ha⟩ := P487.bd_exists E hz (P487.ct w (i.val + 1) - 1)
          exact ⟨_, (cE _ a ha).symm.trans (outer_link s H hs i ha).symm⟩
    intro v
    obtain ⟨a, ha⟩ : ∃ a, v = diskVertex T a := by
      obtain ⟨-, -, -, h⟩ := disk_lift T (diskVertex T) (boundaryVertex T 0) (P487.vertex_step T)
      exact (h v).resolve_left (P487.pos_of_bd hr).ne'
    have h4 := key (e a)
    change (∃ u, gD u = diskVertex T (e.symm (e a))) ∨ ∃ u, gE u = diskVertex T (e.symm (e a)) at h4
    rw [e.symm_apply_apply, ← ha] at h4
    exact h4

theorem bridge_step {p q : ℕ} {A : Disk p} {B : Disk q} {T : Disk (p+q+2)}
    (h : BridgeAssembly A B T) :
    ∃ (gA : Site A → Site T) (gB : Site B → Site T), Lip gA ∧ Lip gB ∧
      Near T 1 (boundaryVertex T 0) (gA (boundaryVertex A 0)) ∧
      Near T 2 (boundaryVertex T 0) (gA (boundaryVertex A (p-1))) ∧
      boundaryVertex T 0 = gB (boundaryVertex B 0) ∧
      ∀ v, (∃ u, gA u = v) ∨ ∃ u, gB u = v := by
  obtain ⟨e, h1, h2, -, h3, -⟩ := h
  obtain ⟨r, hr, her⟩ := Option.map_eq_some_iff.1 h3
  let s : BridgeDart A B → Site T := fun x => diskVertex T (e.symm x)
  have hf : ∀ x, e.symm (bridgeFlip A B x) = diskFlip T (e.symm x) := fun x =>
    e.injective (by rw [h1, e.apply_symm_apply, e.apply_symm_apply])
  have hs : ∀ x, s (bridgeNext A B (bridgeFlip A B x)) = s x := fun x => by
    change diskVertex T (e.symm (bridgeNext A B (bridgeFlip A B x))) = diskVertex T (e.symm x)
    rw [show e.symm (bridgeNext A B (bridgeFlip A B x)) = diskNext T (diskFlip T (e.symm x)) from
      e.injective (by rw [h2, h1, e.apply_symm_apply, e.apply_symm_apply]), P487.vertex_step]
  have hroot : boundaryVertex T 0 = s (.inr false) := by
    rw [← P487.bd_vertex T hr]
    change _ = diskVertex T (e.symm (.inr false))
    rw [← her, e.symm_apply_apply]
  have nroot : Near T 1 (boundaryVertex T 0) (s (.inr true)) := by
    rw [hroot]
    change Near T 1 (diskVertex T (e.symm (.inr false)))
      (diskVertex T (e.symm (bridgeFlip A B (.inr false))))
    rw [hf]; exact near_flip _
  obtain ⟨l1, l2⟩ := P487.bridge_left_inv s hs
  obtain ⟨r1, r2⟩ := P487.bridge_right_inv s hs
  obtain ⟨gA, a1, a2, a3⟩ := disk_lift A (fun a => s (.inl (.inl a))) (s (.inr true)) l1
  obtain ⟨gB, b1, b2, b3⟩ := disk_lift B (fun a => s (.inl (.inr a))) (s (.inr false)) r1
  have hA0 : gA (boundaryVertex A 0) = s (.inr true) := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · exact a2 h0 _
    · obtain ⟨a, ha⟩ := P487.bd_exists A h0 0
      rw [← P487.bd_vertex A ha, a1]; exact l2 a ha
  have hB0 : gB (boundaryVertex B 0) = s (.inr false) := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exact b2 h0 _
    · obtain ⟨a, ha⟩ := P487.bd_exists B h0 0
      rw [← P487.bd_vertex B ha, b1]; exact r2 a ha
  have lA : Lip gA := fun n u v h => h.map (fun a => e.symm (.inl (.inl a))) gA
    (fun a => hf (.inl (.inl a))) a1
  have lB : Lip gB := fun n u v h => h.map (fun a => e.symm (.inl (.inr a))) gB
    (fun a => hf (.inl (.inr a))) b1
  refine ⟨gA, gB, lA, lB, hA0 ▸ nroot, ?_, hroot.trans hB0.symm, ?_⟩
  · rcases Nat.eq_zero_or_pos p with h0 | h0
    · rw [a2 h0]; exact nroot.mono (by omega)
    · have h4 := lA _ _ _ (near_boundary A (p-1))
      rw [P487.bv_mod A (show (p - 1 + 1) % p = 0 % p by
        rw [Nat.sub_add_cancel h0, Nat.mod_self, Nat.zero_mod]), hA0] at h4
      exact nroot.trans h4.symm
  · intro v
    obtain ⟨a, ha⟩ : ∃ a, v = diskVertex T a := by
      obtain ⟨-, -, -, h⟩ := disk_lift T (diskVertex T) (boundaryVertex T 0) (P487.vertex_step T)
      exact (h v).resolve_left (P487.pos_of_bd hr).ne'
    have key : ∀ x, (∃ u, gA u = s x) ∨ ∃ u, gB u = s x := by
      rintro ((a | a) | (_ | _))
      · exact .inl ⟨_, a1 a⟩
      · exact .inr ⟨_, b1 a⟩
      · exact .inr ⟨_, hB0⟩
      · exact .inl ⟨_, hA0⟩
    have h4 := key (e a)
    change (∃ u, gA u = diskVertex T (e.symm (e a))) ∨ ∃ u, gB u = diskVertex T (e.symm (e a)) at h4
    rw [e.symm_apply_apply, ← ha] at h4
    exact h4

/-- The survivor and the detached disk of one step, as parts of the parent. -/
theorem code_step (c : DiskCode) (hc : c ≠ .point) (T : Filling) (h : Represents c T) :
    ∃ (R S : Filling) (gR : Site R.2 → Site T.2) (gS : Site S.2 → Site T.2),
      Represents c.retained R ∧ Represents c.detached S ∧ Good T R gR ∧ Good T S gS ∧
      ∀ v, (∃ u, gR u = v) ∨ ∃ u, gS u = v := by
  cases c with
  | point => exact absurd rfl hc
  | bridge a b =>
    rcases T with ⟨p, T⟩
    dsimp only [Represents] at h
    obtain ⟨D, D', E, hr, ha, hb, rfl, hT⟩ := h
    change BridgeAssembly D E T at hT
    obtain ⟨gA, gB, lA, lB, n1, n2, n3, hc⟩ := bridge_step hT
    obtain ⟨g, lg, sg, hg⟩ := reroot_map hr
    have GA : Good ⟨_, T⟩ ⟨_, D'⟩ (gA ∘ g) := by
      refine ⟨fun n u v h => lA _ _ _ (lg _ _ _ h), ?_⟩
      change Near T 3 (boundaryVertex T 0) (gA (g (boundaryVertex D' 0)))
      rw [hg]
      split_ifs
      · exact n1.mono (by omega)
      · exact n2.mono (by omega)
    have GB : Good ⟨_, T⟩ ⟨_, E⟩ gB := ⟨lB, by
      change Near T 3 (boundaryVertex T 0) (gB (boundaryVertex E 0))
      rw [← n3]; exact .refl _ _⟩
    have hc' : ∀ v, (∃ u, (gA ∘ g) u = v) ∨ ∃ u, gB u = v := by
      intro v
      refine (hc v).imp_left ?_
      rintro ⟨u, rfl⟩
      obtain ⟨u, rfl⟩ := sg u
      exact ⟨u, rfl⟩
    by_cases hab : a.perimeter ≤ b.perimeter
    · simp only [DiskCode.retained, DiskCode.detached, hab, ite_true]
      exact ⟨⟨_, E⟩, ⟨_, D'⟩, gB, gA ∘ g, hb, ha, GB, GA, fun v => (hc' v).symm⟩
    · simp only [DiskCode.retained, DiskCode.detached, hab, ite_false]
      exact ⟨⟨_, D'⟩, ⟨_, E⟩, gA ∘ g, gB, ha, hb, GA, GB, hc'⟩
  | ring p side runs a b =>
    rcases T with ⟨q, T⟩
    dsimp only [Represents] at h
    obtain ⟨D, E, E', hr, ha, hb, rfl, hT⟩ := h
    change FaceAssembly side runs D E T at hT
    obtain ⟨gD, gE, lD, lE, n1, n2, hc⟩ := face_step hT
    obtain ⟨g, lg, sg, hg⟩ := reroot_map hr
    refine ⟨⟨_, E'⟩, ⟨_, D⟩, gE ∘ g, gD, hb, ha, ⟨fun n u v h => lE _ _ _ (lg _ _ _ h), ?_⟩,
      ⟨lD, n1⟩, fun v => ?_⟩
    · change Near T 3 (boundaryVertex T 0) (gE (g (boundaryVertex E' 0)))
      rw [hg]; exact n2.mono (by omega)
    · refine (hc v).symm.imp_left ?_
      rintro ⟨u, rfl⟩
      obtain ⟨u, rfl⟩ := sg u
      exact ⟨u, rfl⟩

end CriticalFK.P504
