import CriticalFK.P487Bridge
import CriticalFK.P503Isom
import CriticalFK.S19DefsAnalysis

/-! Bounded access in one disk, by darts. `Near D n u v`: at most n edges lead from u to v.
Maps of disks which carry darts to darts and respect the flips do not increase it. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P504
open S03 S08 P160

abbrev Site {p : ℕ} (D : Disk p) : Type := FillingVertex ⟨p, D⟩

inductive Near {p : ℕ} (D : Disk p) : ℕ → Site D → Site D → Prop
  | refl (n : ℕ) (u : Site D) : Near D n u u
  | step (n : ℕ) (u : Site D) (a : DiskDart D) (h : Near D n u (diskVertex D a)) :
      Near D (n+1) u (diskVertex D (diskFlip D a))

variable {p : ℕ} {D : Disk p}

theorem Near.mono {n m : ℕ} {u v : Site D} (h : Near D n u v) (hm : n ≤ m) : Near D m u v := by
  induction h generalizing m with
  | refl => exact .refl _ _
  | step n u a h ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .step m u a (ih (by omega))

theorem Near.trans {n m : ℕ} {u v w : Site D} (h : Near D n u v) (g : Near D m v w) :
    Near D (n+m) u w := by
  induction g with
  | refl => exact h.mono (by omega)
  | step m v a g ih => exact .step _ _ a (ih h)

theorem near_flip (a : DiskDart D) : Near D 1 (diskVertex D a) (diskVertex D (diskFlip D a)) :=
  .step 0 _ a (.refl 0 _)

theorem Near.symm {n : ℕ} {u v : Site D} (h : Near D n u v) : Near D n v u := by
  induction h with
  | refl => exact .refl _ _
  | step n u a h ih =>
    have h1 := near_flip (diskFlip D a)
    rw [P487.flip_flip] at h1
    rw [Nat.add_comm]
    exact h1.trans ih

theorem Near.map {q : ℕ} {E : Disk q} (j : DiskDart D → DiskDart E) (g : Site D → Site E)
    (hj : ∀ a, j (diskFlip D a) = diskFlip E (j a))
    (hg : ∀ a, g (diskVertex D a) = diskVertex E (j a)) {n : ℕ} {u v : Site D}
    (h : Near D n u v) : Near E n (g u) (g v) := by
  induction h with
  | refl => exact .refl _ _
  | step n u a h ih =>
    rw [hg, hj]
    rw [hg] at ih
    exact .step n _ _ ih

theorem near_distance {n : ℕ} {u v : Site D} (h : Near D n u v) :
    S19.tutteDistance D u v ≤ n := by
  cases D with
  | inl x => exact Nat.zero_le _
  | inr T =>
    have hw : ∃ w : (ST1.primalGraph (ST1.representative T.2.val).1.val).Walk u v,
        w.length ≤ n := by
      induction h with
      | refl => exact ⟨.nil, Nat.zero_le _⟩
      | step n u a h ih =>
        obtain ⟨w, hw⟩ := ih
        by_cases he : diskVertex (.inr T) a = diskVertex (.inr T) (diskFlip (.inr T) a)
        · rw [← he]; exact ⟨w, by omega⟩
        · have ha : (ST1.primalGraph (ST1.representative T.2.val).1.val).Adj
              (diskVertex (.inr T) a) (diskVertex (.inr T) (diskFlip (.inr T) a)) :=
            ⟨he, .inl ⟨a, rfl, rfl⟩⟩
          exact ⟨w.concat ha,
            (SimpleGraph.Walk.length_concat w ha).trans_le (Nat.succ_le_succ hw)⟩
    obtain ⟨w, hw⟩ := hw
    exact (SimpleGraph.dist_le w).trans hw

theorem root_site (D : Disk p) : S19.rootSite D = boundaryVertex D 0 := by cases D <;> rfl

/-- Consecutive boundary vertices are neighbours. -/
theorem near_boundary (D : Disk p) (i : ℕ) :
    Near D 1 (boundaryVertex D i) (boundaryVertex D (i+1)) := by
  rcases Nat.eq_zero_or_pos p with h | h
  · rw [P487.point_vertex h D (boundaryVertex D (i+1)) (boundaryVertex D i)]; exact .refl _ _
  · obtain ⟨a, ha⟩ := P487.bd_exists D h i
    have h1 := near_flip a
    rw [P487.bd_vertex D ha, ← P487.vertex_step, P487.flip_flip,
      P487.bd_vertex D (P487.bd_next D ha)] at h1
    exact h1

/-- A map of sites which does not increase access distances; the image of the root is
at most three edges from the root. -/
def Good (T C : Filling) (g : Site C.2 → Site T.2) : Prop :=
  (∀ n u v, Near C.2 n u v → Near T.2 n (g u) (g v)) ∧
  Near T.2 3 (boundaryVertex T.2 0) (g (boundaryVertex C.2 0))

/-- The new root of a rerooted disk is the chosen boundary site. -/
theorem reroot_map {E : Disk p} {i : ℕ} (h : I01.IsReroot D E i) :
    ∃ g : Site E → Site D, (∀ n u v, Near E n u v → Near D n (g u) (g v)) ∧
      Function.Surjective g ∧ g (boundaryVertex E 0) = boundaryVertex D i := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · rw [I01.IsReroot, ite_eq_left hp] at h
    subst h
    exact ⟨id, fun _ _ _ h => h, Function.surjective_id, P487.point_vertex hp D _ _⟩
  · rw [I01.IsReroot, ite_eq_right hp.ne'] at h
    obtain ⟨r, hr, e, h1, h2, -, h3, -⟩ := h
    obtain ⟨g, a1, -, a3⟩ := disk_lift E (fun a => diskVertex D (e a)) (boundaryVertex D i)
      (fun a => by rw [h2, h1, P487.vertex_step])
    obtain ⟨b, hb⟩ := P487.bd_exists E hp 0
    refine ⟨g, fun n u v h => h.map e g h1 a1, fun v => ?_, ?_⟩
    · obtain ⟨g', b1, -, b3⟩ := disk_lift D (fun a => diskVertex D a) (boundaryVertex D i)
        (P487.vertex_step D)
      obtain ⟨a, rfl⟩ := (b3 v).resolve_left hp.ne'
      exact ⟨diskVertex E (e.symm a), by rw [a1, e.apply_symm_apply]⟩
    · rw [hb] at h3
      cases Option.some.inj h3
      rw [← P487.bd_vertex E hb, a1, P487.bd_vertex D hr]

end CriticalFK.P504
