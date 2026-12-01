import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124387__k15

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 64
def M60 : ℕ := (65535 * 2^48 + 281474976710655)
def P60 : ℕ := (65536 * 2^48 + 0)
def M2 : ℕ := (65535 * 2^48 + 281474976710655) * 2^64 + (65535 * 2^48 + 281474976710655)
def NGOAL : ℕ := (65535 * 2^48 + 281474976710655) * 2^64
def NT : Bool := false

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

end CircP

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [12, 18]⟩,
    ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.and, [5, 20]⟩, ⟨GateOp.or, [4, 22]⟩,
    ⟨GateOp.or, [17, 23]⟩, ⟨GateOp.or, [19, 24]⟩, ⟨GateOp.or, [21, 25]⟩], 26⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem witnessFit : Monotone2 witness := monoTwoB_sound witness (by decide +kernel)

structure Slice where
  project : Nat → Nat
  top : Nat
  mapAnd : ∀ a b, project (a &&& b) = project a &&& project b
  mapOr : ∀ a b, project (a ||| b) = project a ||| project b
  capAnd : ∀ x, project x &&& top = project x
  capOr : ∀ x, project x ||| top = top

def clipped (u : Slice) (x : Nat) : Nat := u.project x

def constantOn (u : Slice) (x : Nat) : Prop := clipped u x = 0 ∨ clipped u x = u.top

instance (u : Slice) (x : Nat) : Decidable (constantOn u x) := inferInstanceAs (Decidable (_ ∨ _))

def deadCount (u : Slice) (s : Finset Nat) := (s.filter (constantOn u)).card

def pairOn (u a b : Nat) : Finset Nat := ({a &&& b, a ||| b} : Finset Nat).filter (fun w => w ≠ 0 ∧ w ≠ u)

def emptyOn (_ : Nat) : Finset Nat := ∅

lemma clip_and (u : Slice) (a b : Nat) : clipped u (a &&& b) = clipped u a &&& clipped u b := u.mapAnd a b
lemma clip_or (u : Slice) (a b : Nat) : clipped u (a ||| b) = clipped u a ||| clipped u b := u.mapOr a b
lemma clip_meet (u : Slice) (x : Nat) : clipped u x &&& u.top = clipped u x := u.capAnd x
lemma clip_join (u : Slice) (x : Nat) : clipped u x ||| u.top = u.top := u.capOr x

lemma pairKind {full a b w : Nat} (h : w ∈ pairOn full a b) :
    w = a &&& b ∨ w = a ||| b := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp h).1

lemma clipKind {u : Slice} {full a b w : Nat} (h : w ∈ pairOn full a b) :
    clipped u w = clipped u a &&& clipped u b ∨ clipped u w = clipped u a ||| clipped u b := by
  rcases pairKind h with rfl | rfl
  · exact Or.inl (clip_and ..)
  · exact Or.inr (clip_or ..)

lemma staysConstant {u : Slice} {full a b w : Nat} (h : w ∈ pairOn full a b)
    (ha : constantOn u a) (hb : constantOn u b) : constantOn u w := by
  unfold constantOn at *
  rcases clipKind (u := u) h with e | e <;> rcases ha with ax | ax <;>
    rcases hb with bx | bx <;> simp [e, ax, bx]

lemma goodExists {u : Slice} {full goal k : Nat} {s : Finset Nat}
    (h : live (pairOn full) emptyOn goal k s) (hg : ¬ constantOn u goal) :
    ∃ x ∈ s, ¬ constantOn u x := by
  apply live_separates (fun x => ¬ constantOn u x) hg _ _ h
  · intro a b z hz hzc
    by_contra! hc
    exact hzc (staysConstant hz hc.1 hc.2)
  · intro a z hza
    simp [emptyOn] at hza

lemma count_lt {u : Slice} {full goal k : Nat} {s : Finset Nat}
    (h : live (pairOn full) emptyOn goal k s) (hg : ¬ constantOn u goal) :
    deadCount u s ≤ k := by
  obtain ⟨x, hx, hgood⟩ := goodExists h hg
  have hproper : s.filter (constantOn u) ⊂ s := by
    constructor
    · exact Finset.filter_subset _ _
    · intro hs
      exact hgood (Finset.mem_filter.mp (hs hx)).2
  have hc := Finset.card_lt_card hproper
  have hlen := live_card h
  unfold deadCount
  omega

lemma count_step {u : Slice} {full a b w : Nat} {r : Finset Nat} (h : w ∈ pairOn full a b) (hf : w ∉ r) :
    deadCount u (insert a (insert b r)) ≤ deadCount u (insert w r) + 1 := by
  have hw : w ∉ r.filter (constantOn u) := by simp [hf]
  unfold deadCount
  by_cases ha : constantOn u a <;> by_cases hb : constantOn u b <;> by_cases hz : constantOn u w
  all_goals try exact (hz (staysConstant h ha hb)).elim
  all_goals simp only [Finset.filter_insert, ha, hb, hz, if_true, if_false, Finset.card_insert_of_notMem hw]
  all_goals have h1 := Finset.card_insert_le a (insert b (r.filter (constantOn u)))
  all_goals have h2 := Finset.card_insert_le a (r.filter (constantOn u))
  all_goals have h3 := Finset.card_insert_le b (r.filter (constantOn u))
  all_goals omega

def coveredBy (u : Slice) (w : Nat) (av : Finset Nat) : Prop := constantOn u w ∨ clipped u w ∈ av

lemma simpleIfInputConstant {u : Slice} {full a b w : Nat} (h : w ∈ pairOn full a b)
    (hc : constantOn u a ∨ constantOn u b) :
    constantOn u w ∨ clipped u w = clipped u a ∨ clipped u w = clipped u b := by
  rcases clipKind (u := u) h with e | e <;> rcases hc with (ha | ha) | (hb | hb) <;>
    simp [constantOn, e, *, Nat.and_comm u.top _, Nat.or_comm u.top _, clip_meet, clip_join]

lemma projectLive {full goal k : Nat} {u : Slice} {s : Finset Nat}
    (hg : ¬constantOn u goal) (liveS : live (pairOn full) emptyOn goal k s) :
    ∀ av : Finset Nat, (∀ w ∈ s, coveredBy u w av) →
      build (pairOn u.top) emptyOn (clipped u goal) (k - deadCount u s) av := by
  induction k generalizing s with
  | zero =>
    intro av hav
    have eq : s = {goal} := liveS
    have h := hav goal (by simp [eq])
    simpa only [Nat.zero_sub, build] using h.resolve_left hg
  | succ k ih =>
    intro av hav
    rcases liveS with skip | ⟨a, ha, b, hb, _, w, hw, fresh, r, hs, tail⟩ | ⟨a, _, z, hz, _⟩
    · exact build_mono (ih skip av hav) (Nat.sub_le_sub_right (Nat.le_succ k) _)
    · have hwr : w ∉ r := fun hn => fresh (by simp [hs, hn])
      have must : deadCount u s ≤ deadCount u (insert w r) + 1 := hs ▸ count_step hw hwr
      have tailcost := count_lt tail hg
      have known : ∀ v ∈ r, coveredBy u v av := fun v hv => hav v (by simp [hs,hv])
      by_cases covered : coveredBy u w av
      · have ht := ih tail av (by intro v hv; rcases Finset.mem_insert.mp hv with rfl | here; exact covered; exact known _ here)
        exact build_mono ht (by omega)
      · have wgood : ¬ constantOn u w := fun hh => covered (Or.inl hh)
        have wout : clipped u w ∉ av := fun hh => covered (Or.inr hh)
        have abgood : ¬(constantOn u a ∨ constantOn u b) := by
          intro hc
          rcases simpleIfInputConstant hw hc with bad | same | same
          · exact wgood bad
          · apply covered
            simpa only [coveredBy,constantOn,same] using hav a ha
          · apply covered
            simpa only [coveredBy,constantOn,same] using hav b hb
        have ag : ¬constantOn u a := fun h => abgood (.inl h)
        have bg : ¬constantOn u b := fun h => abgood (.inr h)
        have xa := (hav a ha).resolve_left ag
        have xb := (hav b hb).resolve_left bg
        have kind := clipKind (u := u) hw
        have ne : clipped u a ≠ clipped u b := by
          intro eq
          rcases kind with z | z <;> simp only [eq, Nat.and_self, Nat.or_self] at z <;> exact wout (z ▸ xb)
        have mem : clipped u w ∈ pairOn u.top (clipped u a) (clipped u b) := by
          apply Finset.mem_filter.mpr
          constructor
          · simpa only [Finset.mem_insert, Finset.mem_singleton] using kind
          · exact ⟨fun h => wgood (.inl h),fun h => wgood (.inr h)⟩
        have eqc : deadCount u s = deadCount u (insert w r) := by
          simp only [hs,deadCount,Finset.filter_insert,ag,bg,wgood,if_false]
        have ht := ih tail (insert (clipped u w) av) (by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | here
          · exact Or.inr (by simp)
          · rcases known _ here with bad | inside
            · exact Or.inl bad
            · exact Or.inr (by simp [inside]))
        have e : k + 1 - deadCount u s = (k - deadCount u (insert w r)) + 1 := by omega
        rw [e]
        exact Or.inr (Or.inl ⟨_, xa, _, xb, ne, _, mem, ht⟩)
    · simp [emptyOn] at hz

def selectWord (places : List Nat) (w : Nat) : Nat := enc (places.map fun i => w.testBit i)

lemma selectWithin (places : List Nat) (w i : Nat) (h : places.length ≤ i) :
    (selectWord places w).testBit i = false := by
  simp [selectWord, testBit_enc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none h]

def chooseSlice (places : List Nat) (count : places.length = 2 * P) : Slice where
  project := selectWord places
  top := M2
  mapAnd := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [selectWord,testBit_enc,Nat.testBit_land,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases h : places[i]? <;> simp [h,Nat.testBit_land]
  mapOr := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [selectWord,testBit_enc,Nat.testBit_lor,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases h : places[i]? <;> simp [h,Nat.testBit_lor]
  capAnd := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land,testBit_M2]
    by_cases h : i < 2 * P
    · simp [h]
    · have hi := selectWithin places x i (by omega)
      simp [hi]
  capOr := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor,testBit_M2]
    by_cases h : i < 2 * P
    · simp [h]
    · have hi := selectWithin places x i (by omega)
      simp [hi]

def samplePairs : List (Fin 6 × Fin 6) := [(0,2),(1,5),(2,0),(3,0),(4,0),(5,1),(2,0),(5,1),(0,2),(3,3),(0,4),(0,5),(0,2),(0,4),(0,5),(1,5),(2,0),(2,4),(3,0),(3,2),(3,3),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,1),(5,3),(0,2),(0,4),(0,5),(1,5),(2,0),(2,4),(3,0),(3,2),(3,3),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,1),(5,3),(0,2),(0,4),(0,5),(1,5),(2,0),(2,4),(3,0),(3,2),(3,3),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(1,2),(2,5),(0,0),(0,0),(0,0),(0,1),(2,1),(5,0),(0,0),(3,1),(0,0),(0,0),(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,5),(3,1),(3,4),(5,0),(5,2),(5,4),(5,5),(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,5),(3,1),(3,4),(5,0),(5,2),(5,4),(5,5),(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,5),(3,1),(3,4),(5,0),(5,2)]
def sampleInputs : List (List Bool) := samplePairs.map oneRow

def inputCodes : List Nat := [
  1970332353199420 * 2^64 + 1970332353199361,
  69806060513230849 * 2^64 + 2251808403652610,
  (3840 * 2^48 + 4123184332866) * 2^64 + 13510850421915716,
  (12288 * 2^48 + 13194189865472) * 2^64 + 270217008438313480,
  0 * 2^64 + (64512 * 2^48 + 69269496791056),
  (49152 * 2^48 + 263883797299328) * 2^64 + 211107037839520,
  (16393 * 2^48 + 17601916870044) * 2^64 + 310749559704059996,
  (4370 * 2^48 + 4692269671008) * 2^64 + (2048 * 2^48 + 72568044257440),
  (33312 * 2^48 + 35768624087041) * 2^64 + (4225 * 2^48 + 4536576512257),
  307371847098580992 * 2^64 + (8448 * 2^48 + 149809030758912),
  (8320 * 2^48 + 79302578667520) * 2^64 + (16418 * 2^48 + 17628760515584),
  (2048 * 2^48 + 142937056870402) * 2^64 + (33292 * 2^48 + 35747149170690)]

def smallCodes : List Nat := [
  217020518514230019 * 2^64 + 65535,
  (3084 * 2^48 + 13245881256972) * 2^64 + 4294901760,
  (4112 * 2^48 + 17661175009296) * 2^64 + 72057589742960640,
  (57568 * 2^48 + 247256450130144) * 2^64 + (65280 * 2^48 + 0),
  (8481 * 2^48 + 36426173456673) * 2^64 + 1095233372160,
  (17476 * 2^48 + 75059993789508) * 2^64 + 280375465083135,
  (2570 * 2^48 + 11038234380810) * 2^64 + (65535 * 2^48 + 0),
  (37008 * 2^48 + 158950575083664) * 2^64 + 4278255360]

def places : List Nat := [0,0,0,0,0,0,0,0,10,10,10,10,10,10,10,10,2,2,2,2,2,2,2,2,17,17,17,17,17,17,17,17,3,3,3,3,3,3,3,3,19,19,19,19,19,19,19,19,9,9,9,9,9,9,9,9,29,29,29,29,29,29,29,29,66,78,85,86,89,71,91,92,66,78,85,86,89,71,91,92,66,78,85,86,89,71,91,92,66,78,85,86,89,71,91,92,66,78,85,86,89,71,91,92,66,78,85,86,89,71,91,92,66,78,85,86,89,71,91,92,66,78,85,86,89,71,91,92]

def eligibleStart (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
def initialStates : List (List ℕ) := smallCodes.sublists.filter eligibleStart

lemma sampleCount : sampleInputs.length = 2 * P := by decide +kernel
lemma inputWidth : ∀ w ∈ sampleInputs, w.length = 12 := by decide +kernel
lemma codesDistinct : inputCodes.Nodup := by decide +kernel
lemma codesCover : (List.range 12).all (fun i =>
    let x := beh sampleInputs i
    Nat.beq x 0 || Nat.beq x M2 || inputCodes.contains x) = true := by decide +kernel
lemma sampleTarget : enc (samplePairs.map (fun p => (11806251060 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel

end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def maskSlice (m : Nat) : Slice where
  project := fun v => v &&& m
  top := m
  mapAnd := by intro a b; simp [Nat.and_assoc,Nat.and_left_comm,Nat.and_comm]
  mapOr := by intro a b; apply Nat.eq_of_testBit_eq; intro i
              simp only [Nat.testBit_land,Nat.testBit_lor]
              cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> decide
  capAnd := by intro x; simp [Nat.and_assoc]
  capOr := by intro x; apply Nat.eq_of_testBit_eq; intro i
              simp only [Nat.testBit_lor,Nat.testBit_land]
              cases x.testBit i <;> cases m.testBit i <;> decide

def selectSlice (places : List Nat) : Slice where
  project := selectWord places
  top := 2^places.length-1
  mapAnd := by
    intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [selectWord,testBit_enc,Nat.testBit_land,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases h : places[i]? <;> simp [h,Nat.testBit_land]
  mapOr := by
    intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [selectWord,testBit_enc,Nat.testBit_lor,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases h : places[i]? <;> simp [h,Nat.testBit_lor]
  capAnd := by
    intro x; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_land,Nat.testBit_two_pow_sub_one]
    by_cases h : i<places.length
    · simp [h]
    · rw [selectWithin places x i (by omega)]; simp
  capOr := by
    intro x; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
    by_cases h : i<places.length
    · simp [h]
    · rw [selectWithin places x i (by omega)]; simp [h]

def NoBuild (full goal k : Nat) (av : List Nat) :=
  ¬ build (pairOn full) emptyOn goal k av.toFinset

def NoLive (full goal k : Nat) (s : List Nat) :=
  ¬ live (pairOn full) emptyOn goal k s.toFinset

lemma liftNoBuild {u : Slice} {full goal cap k : Nat} {av dst : List Nat}
    (hg : ¬constantOn u goal) (ex : NoBuild u.top (clipped u goal) cap dst)
    (cost : k ≤ cap) (cover : ∀w∈av.toFinset, coveredBy u w dst.toFinset) : NoBuild full goal k av := by
  intro h
  obtain ⟨s,hs,hl⟩ := compress h
  have result := projectLive hg hl dst.toFinset (fun w hw => cover w (hs hw))
  exact ex (build_mono result (by omega))

structure Tag where
  mask : Nat
  cap : Nat
  signals : List Nat

def TagValid (goal : Nat) (p : Tag) : Prop :=
  (goal &&& p.mask) ≠ 0 ∧ (goal &&& p.mask) ≠ p.mask ∧
  NoBuild p.mask (goal &&& p.mask) p.cap p.signals

def isDead (m v : Nat) : Bool :=
  let w := Nat.land v m
  Nat.beq w 0 || Nat.beq w m

def allowsWire (t : Tag) (v : Nat) : Bool :=
  isDead t.mask v || t.signals.contains (Nat.land v t.mask)

def fitsTag (k : Nat) (s : List Nat) (t : Tag) : Bool :=
  Nat.ble k (t.cap + (s.filter (isDead t.mask)).length) && s.all (allowsWire t)

lemma fitsTag_sound {k full goal : Nat} {s : List Nat} {t : Tag} (nd : s.Nodup)
    (valid : TagValid goal t) (ok : fitsTag k s t = true) : NoLive full goal k s := by
  intro h
  obtain ⟨nozero,nofull,lower⟩ := valid
  simp only [fitsTag,Bool.and_eq_true] at ok
  obtain ⟨cost,all⟩ := ok
  have cut : ¬ constantOn (maskSlice t.mask) goal := fun bad => bad.elim nozero nofull
  have cover : ∀v ∈ s.toFinset, coveredBy (maskSlice t.mask) v t.signals.toFinset := by
    intro v hv
    have merged := List.all_eq_true.mp all v (List.mem_toFinset.mp hv)
    simpa [allowsWire,isDead,coveredBy,constantOn,clipped,maskSlice,land_eq] using merged
  have card : deadCount (maskSlice t.mask) s.toFinset = (s.filter (isDead t.mask)).length := by
    have eq : s.toFinset.filter (constantOn (maskSlice t.mask)) = (s.filter (isDead t.mask)).toFinset := by
      ext v; rw [Finset.mem_filter]; simp [constantOn,clipped,maskSlice,isDead,land_eq]
    rw [deadCount,eq,List.toFinset_card_of_nodup (nd.filter _)]
  have enough := projectLive cut h t.signals.toFinset cover
  rw [card] at enough
  exact lower (build_mono enough (Nat.sub_le_of_le_add (Nat.ble_eq.mp cost)))

def rawSep (v p n : Nat) : Bool := v.testBit p && !(v.testBit n)

lemma someSeparator {full goal k p n : Nat} {s : Finset Nat}
    (gp : rawSep goal p n = true) (h : live (pairOn full) emptyOn goal k s) :
    ∃v∈s,rawSep v p n = true := by
  apply live_separates (fun v => rawSep v p n = true) gp _ _ h
  · intro a b z hz sep
    rcases pairKind hz with rfl | rfl
    all_goals revert sep
    all_goals simp only [rawSep,Nat.testBit_land,Nat.testBit_lor]
    all_goals cases a.testBit p <;> cases b.testBit p <;> cases a.testBit n <;> cases b.testBit n <;> decide
  · intro a z hz; simp [emptyOn] at hz

def missingPair (goal : Nat) (s : List Nat) (p n : Nat) :=
  rawSep goal p n && !(s.any fun w => rawSep w p n)

lemma missingPair_sound {full goal k p n : Nat} {s : List Nat}
    (h : missingPair goal s p n = true) : NoLive full goal k s := by
  intro liveS
  simp only [missingPair,Bool.and_eq_true] at h
  obtain ⟨gt,absent⟩ := h
  obtain ⟨w,hw,se⟩ := someSeparator gt liveS
  have yes : (s.any fun x => rawSep x p n) = true := List.any_eq_true.mpr ⟨w,List.mem_toFinset.mp hw,se⟩
  simp [yes] at absent

end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15
namespace Raw

def base (s : List Nat) (a b : Nat) := s.filter (fun x => !(x == a || x == b))
def withOne (on : Bool) (w : Nat) (s : List Nat) := if on then ins w s else s
def out (s : List Nat) (a b z : Nat) (ka kb : Bool) := ins z (withOne ka a (withOne kb b (base s a b)))

lemma base_mem {s : List Nat} {x a b : Nat} :
    x ∈ (base s a b).toFinset ↔ x ∈ s.toFinset ∧ x ≠ a ∧ x ≠ b := by simp [base,not_or]

lemma one_mem {x w : Nat} {s : List Nat} {f : Bool} :
    x ∈ (withOne f w s).toFinset ↔ (f=true ∧ x=w) ∨ x ∈ s.toFinset := by
  cases f <;> simp [withOne,ins_toFinset]

lemma out_mem {s : List Nat} {a b z x : Nat} {ka kb : Bool} :
    x ∈ (out s a b z ka kb).toFinset ↔
    x=z ∨ (ka=true ∧ x=a) ∨ (kb=true ∧ x=b) ∨ x∈s.toFinset ∧ x≠a ∧ x≠b := by
  simp only [out,ins_toFinset,Finset.mem_insert,one_mem,base_mem]

lemma one_nd {f : Bool} {a : Nat} {s : List Nat} (hn : s.Nodup) (absent : a∉s) :
    (withOne f a s).Nodup := by cases f <;> simp [withOne,hn,ins_nodup,absent]

lemma out_nd {s : List Nat} {a b z : Nat} (hn:s.Nodup) (ha:a∈s) (hb:b∈s) (ab:a≠b) (zf:z∉s)
    (ka kb : Bool) : (out s a b z ka kb).Nodup := by
  have nb : b∉base s a b := fun h => (base_mem.mp (List.mem_toFinset.mpr h)).2.2 rfl
  have na : a∉withOne kb b (base s a b) := by
    intro h
    have hh := one_mem.mp (List.mem_toFinset.mpr h)
    rcases hh with same | hr
    · exact ab same.2
    · exact (base_mem.mp hr).2.1 rfl
  have nz : z∉withOne ka a (withOne kb b (base s a b)) := by
    intro h
    rcases one_mem.mp (List.mem_toFinset.mpr h) with hh | other
    · exact zf (hh.2 ▸ ha)
    · rcases one_mem.mp other with hh | hr
      · exact zf (hh.2 ▸ hb)
      · exact zf (List.mem_toFinset.mp (base_mem.mp hr).1)
  exact ins_nodup nz (one_nd (one_nd (hn.filter _) nb) na)

def flags : List (Bool × Bool) := [(false,false),(true,false),(false,true),(true,true)]

def rawKids (full k : Nat) (s : List Nat) : List (List Nat) :=
  s.flatMap fun a => s.flatMap fun b => if a < b then
   ([a &&& b,a ||| b] : List Nat).flatMap fun z =>
     if z=0 ∨ z=full ∨ z∈s then [] else
       (flags.map (fun h => out s a b z h.1 h.2)).filter (fun c => Nat.ble c.length (k+1))
   else []

lemma one_step {s : List Nat} {r : Finset Nat} {full goal k a b z : Nat} (hn:s.Nodup)
    (ha:a∈s) (hb:b∈s) (ab:a<b) (hz:z ∈ pairOn full a b)
    (fresh:z∉s.toFinset) (shape:s.toFinset=insert a (insert b r))
    (tail:live (pairOn full) emptyOn goal k (insert z r)) :
    ∃ c ∈ rawKids full k s, c.Nodup ∧ live (pairOn full) emptyOn goal k c.toFinset := by
  let ka := decide (a∈r)
  let kb := decide (b∈r)
  let c := out s a b z ka kb
  have eq : c.toFinset = insert z r := by
    ext x
    simp only [c,out_mem,ka,kb,decide_eq_true_eq,shape,Finset.mem_insert]
    grind
  have distinct := out_nd hn ha hb (Nat.ne_of_lt ab) (fun h => fresh (List.mem_toFinset.mpr h)) ka kb
  have liveC : live (pairOn full) emptyOn goal k c.toFinset := eq ▸ tail
  have bound := live_card liveC
  rw [List.toFinset_card_of_nodup distinct] at bound
  have f : (ka,kb) ∈ flags := by cases ka <;> cases kb <;> decide
  have kind := pairKind hz
  have hmem : z∈[a&&&b,a|||b] := by simpa using kind
  obtain ⟨zn,zt⟩ := (Finset.mem_filter.mp hz).2
  have clean : ¬(z=0 ∨ z=full ∨ z∈s) := by simpa [zn,zt] using fresh
  refine ⟨c,List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩,distinct,liveC⟩
  simp only [ab,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨z,hmem,by simpa only [clean,↓reduceIte] using
    (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(ka,kb),f,rfl⟩,Nat.ble_eq.mpr bound⟩ :
      c ∈ (flags.map (fun h => out s a b z h.1 h.2)).filter (fun l => Nat.ble l.length (k+1)))⟩

lemma next_or_goal {s : List Nat} {full goal k : Nat} (hn:s.Nodup)
   (h:live (pairOn full) emptyOn goal (k+1) s.toFinset) :
    s=[goal] ∨ ∃ c∈rawKids full k s,c.Nodup ∧ live (pairOn full) emptyOn goal k c.toFinset := by
  rcases first_live h with singleton | ⟨a,ha,b,hb,ne,z,hz,fr,r,eq,tail⟩ | ⟨a,_,z,hz,_⟩
  · exact .inl (singleton_list hn singleton)
  · right
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact one_step hn (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) lt hz fr eq tail
    · have sw : z∈pairOn full b a := by simpa only [pairOn,Nat.and_comm b a,Nat.or_comm b a] using hz
      rw [Finset.insert_comm] at eq
      exact one_step hn (List.mem_toFinset.mp hb) (List.mem_toFinset.mp ha) gt sw fr eq tail
  · simp [emptyOn] at hz

end Raw
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15
namespace Raw

def Closed (full goal k : Nat) (s : List Nat) := s.Nodup → NoLive full goal k s

def checkHint (goal k : Nat) (tags : List Tag) (next : List (List Nat)) (s : List Nat) (h : Nat) : Bool :=
  if h < 1296 then missingPair goal s (h / 36) (h % 36)
  else if h - 1296 < tags.length then
    match tags[h-1296]? with
    | some t => fitsTag k s t
    | none => false
  else
    match next[h-1296-tags.length]? with
    | some c => s==c
    | none => false

set_option maxRecDepth 100000 in
lemma fromHint {goal full k h : Nat} {tags : List Tag} {next : List (List Nat)} {s : List Nat}
    (valid : ∀t∈tags,TagValid goal t) (known : ∀c∈next,Closed full goal k c)
    (ok : checkHint goal k tags next s h = true) : Closed full goal k s := by
  intro nd
  unfold checkHint at ok
  split at ok
  · exact missingPair_sound ok
  · split at ok
    · split at ok
      next c hc => exact fitsTag_sound nd (valid _ (List.mem_of_getElem? hc)) ok
      next => contradiction
    · split at ok
      next c hc =>
        have eq : s=c := beq_iff_eq.mp ok
        subst s
        exact known _ (List.mem_of_getElem? hc) nd
      next => contradiction

def unpackFive (w : Nat) : List Nat :=
  [w%2048,(w>>>11)%2048,(w>>>22)%2048,(w>>>33)%2048,(w>>>44)%2048]

def checkList (f : List Nat → Nat → Bool) : List (List Nat) → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | s::ss,h::hs => f s h && checkList f ss hs

lemma checkList_sound {f : List Nat → Nat → Bool} {Q : List Nat → Prop}
    (good : ∀ s h, f s h=true → Q s) : ∀ ss hs,checkList f ss hs=true → ∀ s∈ss,Q s := by
  intro ss; induction ss with
  | nil => simp
  | cons x xs ih =>
    intro hs ok s mem
    cases hs with
    | nil => contradiction
    | cons h rest =>
      simp only [checkList,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl | hm
      · exact good _ _ ok.1
      · exact ih rest ok.2 s hm

lemma closeNode {full goal k : Nat} {tags : List Tag} {next : List (List Nat)} {s : List Nat}
    (valid : ∀t∈tags,TagValid goal t) (known : ∀c∈next, Closed full goal k c)
    (ng : s≠[goal]) (words : List Nat)
    (checked : checkList (checkHint goal k tags next) (rawKids full k s) (words.flatMap unpackFive) = true) :
    Closed full goal (k+1) s := by
  intro nd liveS
  obtain ⟨c,hc,cn,cr⟩ := (next_or_goal nd liveS).resolve_left ng
  have every := checkList_sound (Q:=Closed full goal k) (fun _ _ result => fromHint valid known result)
    _ _ checked
  exact every c hc cn cr

end Raw
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def usable (k : Nat) (ws : List Nat) :=
  (Nat.ble ws.length (k+1)) && (Nat.beq (ncuts false ws) M60)

def allInputs (k : Nat) (av : List Nat) := av.sublists.filter (usable k)

lemma fromInputs {k : Nat} {av : List Nat} (nd : av.Nodup)
    (no : ∀s∈allInputs k av, s.Nodup → ¬ live bopP uopP M60 k s.toFinset) :
    ¬ build bopP uopP M60 k av.toFinset := by
  intro hb
  obtain ⟨S,hS,hlive⟩ := compress hb
  let s := av.filter (fun v => decide (v∈S))
  have sub : s ∈ av.sublists := List.mem_sublists.mpr List.filter_sublist
  have distinct : s.Nodup := nd.filter _
  have eq : s.toFinset = S := by
    ext x; simp only [s,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (hS h),h⟩⟩
  have active : live bopP uopP M60 k s.toFinset := eq ▸ hlive
  have size := live_card active
  rw [List.toFinset_card_of_nodup distinct] at size
  have coverage := ncuts0_of_live distinct active (Or.inl (show NT=false from rfl))
  have ok : usable k s = true := by simp [usable,Nat.ble_eq,size,coverage]
  exact no s (List.mem_filter.mpr ⟨sub,ok⟩) distinct active

def proofChildren (r : Nat) (av : List Nat) :=
  (allInputs (r+2) av).flatMap (kidsL (r+1))

lemma fromChildren {r : Nat} {av : List Nat} (nd : av.Nodup)
    (ng : M60 ∉ av)
    (result : (proofChildren r av).all (fun c => !(nopt (r+1) c)) = true) :
    ¬ build bopP uopP M60 (r+2) av.toFinset := by
  apply fromInputs nd
  intro s hs distinct liveS
  have sub := List.mem_sublists.mp (List.mem_filter.mp hs).1
  have ns : s ≠ [M60] := by intro eq; apply ng; exact sub.subset (eq ▸ List.mem_cons_self)
  obtain ⟨c,hc,hnd,hnext⟩ := step_kidsL distinct liveS ns
  have mem : c∈proofChildren r av := List.mem_flatMap.mpr ⟨s,hs,hc⟩
  have none := List.all_eq_true.mp result c mem
  rw [nopt_complete _ c hnd hnext] at none
  exact Bool.noConfusion none

end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def whole : Nat := 68719476735
def target : Nat := 11806251060
def tag0 : Tag := ⟨15036055566,6,[15032385536,3670016,4296015876,4298637316,8592031752,2148007938,14]⟩
def tag1 : Tag := ⟨203889,6,[133152,66576,200704,201744,49,3136,4161]⟩
def tag2 : Tag := ⟨64440241980,8,[60,15728640,64424509440,34368129056,8592032264,4296016132,17195598864,3840]⟩
def tag3 : Tag := ⟨64440241980,9,[60,15728640,64424509440,34368129056,8592032264,4296016132,17184064528,3840]⟩
def tag4 : Tag := ⟨11814088704,6,[11811160064,2883584,1074008064,1076629504,8592064512,2148016128,45056]⟩
def tag5 : Tag := ⟨15978300,8,[15728640,60,245760,8521760,4260880,1065220,2133768,2133820]⟩
def tag6 : Tag := ⟨203889,5,[133152,66576,200704,201744,3136,4209]⟩
def tag7 : Tag := ⟨31146233885,9,[7602176,118784,29,8592064520,17184129040,4296032260,1074008065,31138512896]⟩
def tag8 : Tag := ⟨16110120975,8,[16106127360,3932160,61440,4296032260,8592064520,2148016130,1074008079,1074065423]⟩
def tag9 : Tag := ⟨46182349504,8,[46170898432,11272192,2752,1074008128,8592065024,2148016256,34368305152,34368305856]⟩
def tag10 : Tag := ⟨46182349504,9,[46170898432,11272192,176128,34368260096,1074008128,8592065024,2148016256,2752]⟩
def tag11 : Tag := ⟨31146233885,8,[7602176,29,118784,8592064520,17187536912,17187536925,1074008065,4296032260,31138512896]⟩
def tag12 : Tag := ⟨16110120975,7,[16106127360,3932160,4296077316,16107237380,8592064520,2148016130,1074008079]⟩
def tag13 : Tag := ⟨16110120975,8,[16106127360,3932160,15,1074008065,8592064520,2148016130,4296077316,4296077327]⟩
def tag14 : Tag := ⟨46182349504,8,[46170898432,11272192,176128,34368260096,1074008128,1085018176,8592065024,2148018880]⟩
def tag15 : Tag := ⟨203889,4,[133152,66576,202784,3136,4209]⟩
def tag16 : Tag := ⟨64440241980,8,[60,15728640,64424509440,34368129056,4296016132,17184064528,8592035592,8605667080]⟩
def tag17 : Tag := ⟨203889,5,[66576,202784,49,3136,4161]⟩
def tag18 : Tag := ⟨14114165,9,[13893632,53,217088,8521760,4260880,266305,1065220,3392]⟩
def tag19 : Tag := ⟨61218463296,8,[233472,14942208,61203283968,34368260096,1074008128,17184130048,8592068160,61205417536]⟩
def tag20 : Tag := ⟨45108169344,6,[45097156608,11010048,34368129024,34370750464,8592032256,2148008064,2688]⟩
def tag21 : Tag := ⟨46182349504,8,[46170898432,11272192,176128,34368260096,1074008128,8592065024,2158764160,2752]⟩
def tag22 : Tag := ⟨61218459705,7,[14942208,233472,8592064520,17194876944,34368258080,1074008121,1088688185,61203283968]⟩
def tag23 : Tag := ⟨31146233885,8,[7602176,118784,8592064520,17184129040,4296032260,1074008093,1081348125,31138512896]⟩
def tag24 : Tag := ⟨64440241980,8,[60,15728640,64424509440,34368129056,8592032264,4296016132,17195598864,17195601680]⟩
def tag25 : Tag := ⟨14114165,6,[8521760,13960208,266357,1265924,14112020,3392]⟩
def tag26 : Tag := ⟨14114165,5,[8607776,13960208,266357,9656612,3392]⟩
def tag27 : Tag := ⟨14114165,7,[53,8521760,266305,13960208,1265924,3392]⟩
def tag28 : Tag := ⟨61218459705,9,[14942208,57,233472,8592064520,17184129040,1074008065,61211803680]⟩
def tag29 : Tag := ⟨14114165,8,[13893632,53,8521760,4260880,266305,1265924,3392]⟩
def tag30 : Tag := ⟨14114165,8,[53,217088,8521760,266305,13960208,1065220,3392]⟩
def tag31 : Tag := ⟨14114165,7,[217088,8521760,13960208,266357,1065220,3392]⟩
def tag32 : Tag := ⟨14114165,7,[13893632,8521760,4260880,266357,1265924,3392]⟩
def tag33 : Tag := ⟨14114165,6,[13893632,8607776,4260880,266357,9656612,3392]⟩
def tag34 : Tag := ⟨14114165,6,[53,8607776,266305,13960208,9656612,3392]⟩
def tag35 : Tag := ⟨64440241980,8,[60,64424509440,34368129056,8592032264,4296016132,17195598864,15732480]⟩
def tag36 : Tag := ⟨14114165,6,[13893632,8607776,13960208,14113840,266357,1065220,3392]⟩
def tag37 : Tag := ⟨14114165,7,[13893632,53,8607776,4260880,266305,9656612,3392]⟩
def tag38 : Tag := ⟨61218459705,8,[14942208,233472,57,8592064520,17194876944,17195044880,34368258080,1074008065,61203283968]⟩
def tag39 : Tag := ⟨46182349504,7,[46170898432,11272192,176128,34368260096,1074008128,8592067264,10740083392]⟩
def tag40 : Tag := ⟨15978300,9,[15728640,60,245760,8521760,4260880,1065220,2130440,15732480]⟩
def tag41 : Tag := ⟨46182349504,8,[46170898432,11272192,2752,1074008128,34368260096,34371143680,8592065024,2148184192]⟩
def tag42 : Tag := ⟨46182349504,8,[46170898432,11272192,2752,1074008128,8592065024,2158764160,34368305152]⟩
def tag43 : Tag := ⟨14114165,8,[13893632,217088,8521760,4260880,266357,1065220,3392]⟩
def tag44 : Tag := ⟨14114165,6,[217088,8521760,13960208,266357,13964405,1065220,3392]⟩
def tag45 : Tag := ⟨64440241980,7,[60,15728640,64424509440,34368129056,8592032264,4296016132,17195598864,17195601724]⟩
def tag46 : Tag := ⟨61218463296,8,[233472,14942208,61203283968,34368260096,1074008128,17194877952,8592068160]⟩
def tag47 : Tag := ⟨14114165,5,[8521760,13960208,266357,13964405,1265924,3392]⟩
def tag48 : Tag := ⟨46182349504,8,[46170898432,11272192,176128,34368260096,1074008128,1085018176,2148016256,8592067264]⟩
def tag49 : Tag := ⟨64440241980,8,[60,15728640,64424509440,34368129056,8592032264,4296016132,17195598864,3900]⟩
def tag50 : Tag := ⟨46182346795,8,[46170898432,11272192,176128,34368258080,8592064520,2158764034,1074008107]⟩
def tag51 : Tag := ⟨15978300,8,[15728640,60,8521760,4260880,1294596,2133768]⟩
def tag52 : Tag := ⟨15978300,6,[15728640,60,8636448,15795216,9685284,2130440,15798032]⟩
def tag53 : Tag := ⟨61218459705,8,[14942208,233472,8592064569,17194876944,34368258080,1074008065,61203283968]⟩
def tag54 : Tag := ⟨61218459705,8,[14942208,57,8592265224,17194876944,1074008065,34368258080,61203283968]⟩
def tag55 : Tag := ⟨31146233885,9,[7602176,29,118784,8592064520,17184129040,1074008065,31139577860]⟩
def tag56 : Tag := ⟨61218459705,8,[14942208,57,233472,8592064520,17194876944,1074008065,61211803680]⟩
def tag57 : Tag := ⟨14114165,7,[13893632,8607776,4260880,266357,1065220,3392]⟩
def tag58 : Tag := ⟨14114165,7,[53,8607776,266305,13960208,1065220,3392]⟩
def tag59 : Tag := ⟨31146233885,7,[7602176,8592064520,17184129040,4296134660,4302688260,1074008093,31138512896]⟩
def tag60 : Tag := ⟨14114165,5,[8607776,13960208,266357,13964405,1065220,3392]⟩
def tag61 : Tag := ⟨64440241980,9,[60,15728640,64424509440,34368129056,8592032264,4296016132,17184064528,3900]⟩
def tag62 : Tag := ⟨61218459705,9,[14942208,233472,8592064569,17184129040,34368258080,1074008065,61203283968]⟩
def tag63 : Tag := ⟨61218459705,9,[14942208,57,8592265224,17184129040,1074008065,34368258080,61203283968]⟩
def tag64 : Tag := ⟨14114165,8,[13893632,53,8607776,4260880,266305,1065220,3392]⟩
def tag65 : Tag := ⟨61218459705,9,[14942208,233472,57,8592064520,17184129040,34368258080,61203550209]⟩
def tag66 : Tag := ⟨31146233885,8,[7602176,29,8592064520,17184129040,1074008065,4296134660,4302688260,31138512896]⟩
def tag67 : Tag := ⟨15978300,6,[15728640,60,15795216,15977520,9685284,2130440,3840]⟩
def tag68 : Tag := ⟨61218459705,9,[14942208,233472,57,8592064520,34368258080,1074008065,61207543824]⟩
def tag69 : Tag := ⟨14114165,9,[13893632,53,217088,8521760,4260880,1065220,269633]⟩
def tag70 : Tag := ⟨14114165,9,[53,13893632,217088,8521760,266305,1065220,4263248]⟩
def tag71 : Tag := ⟨15978300,8,[15728640,60,8521760,4260880,1294596,2130440,15732480]⟩
def tag72 : Tag := ⟨14114165,9,[13893632,53,217088,8521760,4260880,266305,1068356]⟩
def tag73 : Tag := ⟨46182346795,8,[46170898432,11272192,176128,34368258080,8592064520,2148016130,1074008107,1074180139]⟩
def tag74 : Tag := ⟨31146233885,8,[7602176,29,118784,8592064520,17187536912,1074008065,31139577860]⟩
def tag75 : Tag := ⟨64440241980,7,[60,64424509440,34368129056,8592032264,4296016132,17195598864,17195598908,15732480]⟩
def tag76 : Tag := ⟨16110120975,7,[16106127360,3932160,1074008079,8592064520,2148016130,4296077316,1074065423]⟩
def tag77 : Tag := ⟨64440241980,7,[60,64424509440,34368129056,8592032264,4296016132,17195598864,17195598908,17195601680]⟩
def tag78 : Tag := ⟨45108166698,6,[34368127008,8592031752,45097156608,45099253768,11010048,42,2148007938]⟩
def tag79 : Tag := ⟨14114165,8,[13893632,53,217088,8521760,13960208,1065220,269633]⟩
def tag80 : Tag := ⟨15978300,8,[15728640,60,8636448,4260880,1065220,2130440,15732480]⟩
def tag81 : Tag := ⟨15978300,7,[15728640,60,8636448,4260880,9685284,2130440,15732480]⟩
def tag82 : Tag := ⟨14114165,8,[53,13893632,217088,8521760,266305,13960208,1068356]⟩
def tag83 : Tag := ⟨61218459705,8,[14942208,233472,57,8592064520,17194876944,34368258080,61203550209]⟩
def tag84 : Tag := ⟨14114165,5,[13893632,8607776,13960208,266357,9656612,269685]⟩
def tag85 : Tag := ⟨61218459705,8,[14942208,57,8592064520,17184129040,1074008065,34368360480,34374914080,61203283968]⟩
def tag86 : Tag := ⟨61218463296,7,[61203283968,34368362496,8592065024,1074008128,17194877952,14945856]⟩
def tag87 : Tag := ⟨31146233885,8,[7602176,118784,29,8592064520,17187536912,17187590160,4296032260,1074008065,31138512896]⟩
def tag88 : Tag := ⟨46182346795,7,[46170898432,11272192,176128,34368258080,8592064520,2158764034,1074008107,1085018155]⟩
def tag89 : Tag := ⟨61218459705,7,[14942208,57,8592064520,17194876944,1074008065,34368360480,34374914080,61203283968]⟩
def tag90 : Tag := ⟨31146233885,7,[7602176,29,8592064520,17187536912,1074008065,4296134660,4302688260,31138512896]⟩
def tag91 : Tag := ⟨61218459705,7,[14942208,8592064520,17184129040,34368360480,34374914080,1074008121,61203283968]⟩
def tag92 : Tag := ⟨16110120975,8,[16106127360,3932160,15,1074008065,8592064520,2151424002,4296077316]⟩
def tag93 : Tag := ⟨61218459705,5,[8592064520,17194876944,34368360480,18268622905,35442364473,61203283968]⟩
def tag94 : Tag := ⟨46182346795,8,[46170898432,11272192,176128,34368258080,1074008065,8592064520,2158764034,43]⟩
def tag95 : Tag := ⟨26850201600,6,[8592064512,1074008064,102400,1074106368,6553600,26843545600,17184129024]⟩
def tag96 : Tag := ⟨61218459705,6,[14942208,8592064520,17194876944,34368360480,34374914080,1074008121,61203283968]⟩
def tag97 : Tag := ⟨61218459705,6,[14942208,8592064520,17194876944,1074008121,1088688185,34368360480,61203283968]⟩
def tag98 : Tag := ⟨31146233885,6,[7602176,8592064520,17187536912,4296134660,4302688260,1074008093,31138512896]⟩
def tag99 : Tag := ⟨14114165,8,[13893632,53,8607776,4260880,1065220,269633]⟩
def tag100 : Tag := ⟨14114165,8,[53,13893632,8607776,266305,1065220,4263248]⟩
def tag101 : Tag := ⟨14114165,7,[13893632,53,8607776,13960208,1065220,269633]⟩
def tag102 : Tag := ⟨46182349504,8,[46170898432,11272192,1074008128,34368260096,8592067264,2148184192]⟩
def tag103 : Tag := ⟨14114165,7,[13893632,53,8607776,4260880,9656612,269633]⟩
def tag104 : Tag := ⟨14114165,7,[53,13893632,8607776,266305,9656612,4263248]⟩
def tag105 : Tag := ⟨61218463296,9,[233472,14942208,61203283968,34368260096,8592065024,1074008128,17184130048,3648]⟩
def tag106 : Tag := ⟨14114165,6,[13893632,53,8607776,13960208,9656612,269633]⟩
def tag107 : Tag := ⟨61218459705,6,[69632,8592064520,17194876944,34368258080,1074008121,18268622905,61203283968]⟩
def tag108 : Tag := ⟨31146233885,6,[69632,8592064520,17187536912,4296032260,1074008093,18261282845,31138512896]⟩
def tag109 : Tag := ⟨61218459705,8,[14942208,233472,8592064520,17184129040,34368258080,1074008121,1088688185,61203283968]⟩
def tag110 : Tag := ⟨61218463296,6,[8458240,61203283968,34368362496,8592065024,1074008128,17194877952,3648]⟩
def tag111 : Tag := ⟨14114165,6,[13893632,53,8607776,4260880,266357,9656612,269685]⟩
def tag112 : Tag := ⟨16110120975,7,[16106127360,3932160,61440,4296032260,8592064520,2151424002,1074008079,1077678095]⟩
def tag113 : Tag := ⟨14114165,4,[8607776,13960208,266357,9656612,13966709]⟩
def tag114 : Tag := ⟨61218459705,7,[14942208,8592064520,17184129040,1074008121,1088688185,34368360480,61203283968]⟩
def tag115 : Tag := ⟨30072111132,5,[8592031752,4296015876,28,4296015900,30064771072,17187209232]⟩
def tag116 : Tag := ⟨30072111132,6,[8592031752,4296015876,28,4296015900,7340032,30064771072,17184063504]⟩
def catalogue : List Tag := [tag0,tag1,tag2,tag3,tag4,tag5,tag6,tag7,tag8,tag9,tag10,tag11,tag12,tag13,tag14,tag15,tag16,tag17,tag18,tag19,tag20,tag21,tag22,tag23,tag24,tag25,tag26,tag27,tag28,tag29,tag30,tag31,tag32,tag33,tag34,tag35,tag36,tag37,tag38,tag39,tag40,tag41,tag42,tag43,tag44,tag45,tag46,tag47,tag48,tag49,tag50,tag51,tag52,tag53,tag54,tag55,tag56,tag57,tag58,tag59,tag60,tag61,tag62,tag63,tag64,tag65,tag66,tag67,tag68,tag69,tag70,tag71,tag72,tag73,tag74,tag75,tag76,tag77,tag78,tag79,tag80,tag81,tag82,tag83,tag84,tag85,tag86,tag87,tag88,tag89,tag90,tag91,tag92,tag93,tag94,tag95,tag96,tag97,tag98,tag99,tag100,tag101,tag102,tag103,tag104,tag105,tag106,tag107,tag108,tag109,tag110,tag111,tag112,tag113,tag114,tag115,tag116]
def n0_0 : List Nat := [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040,67645734912]
def l0 : List (List Nat) := [n0_0]
def n1_0 : List Nat := [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17464886288,34905131040,67645734912]
def n1_1 : List Nat := [63,4032,258048,16515072,1056964608,1090785345,2197561474,4363141380,8726282760,17452565520,34905131040,67645734912]
def n1_2 : List Nat := [63,4032,258048,1056964608,1090785345,2181570690,4363141380,8726282760,17464886288,34905131040,67645734912]
def n1_3 : List Nat := [63,4032,258048,1056964608,1090785345,2197561474,4363141380,8726282760,17452565520,34905131040,67645734912]
def n1_4 : List Nat := [63,4032,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520,34905258016,67645734912]
def n1_5 : List Nat := [63,4032,16515072,1056964608,1090785345,2181570690,4363383044,8726282760,17452565520,34905131040,67645734912]
def n1_6 : List Nat := [63,4032,16515072,1056964608,1090785345,2181820546,4363141380,8726282760,17452565520,34905131040,67645734912]
def n1_7 : List Nat := [63,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726286280,17452565520,34905131040,67645734912]
def n1_8 : List Nat := [63,258048,16515072,1056964608,1090785345,2181574594,4363141380,8726282760,17452565520,34905131040,67645734912]
def n1_9 : List Nat := [4032,258048,16515072,1056964608,1090785345,2181570751,4363141380,8726282760,17452565520,34905131040,67645734912]
def n1_10 : List Nat := [4032,258048,16515072,1056964608,1090785407,2181570690,4363141380,8726282760,17452565520,34905131040,67645734912]
def l1 : List (List Nat) := [n1_0,n1_1,n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_8,n1_9,n1_10]
def n2_0 : List Nat := [63,4032,258048,1056964608,1090785345,2197561474,4363141380,8726282760,17464886288,34905131040,67645734912]
def n2_1 : List Nat := [63,4032,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17464886288,34905258016,67645734912]
def n2_2 : List Nat := [63,4032,16515072,1056964608,1090785345,2181570690,4363383044,8726282760,17464886288,34905131040,67645734912]
def n2_3 : List Nat := [63,4032,16515072,1056964608,1090785345,2181570690,8726282760,17452565520,34905258016,39268383012,67645734912]
def n2_4 : List Nat := [63,4032,1056964608,1090785345,2181570690,4363141380,8726282760,17464886288,34905258016,67645734912]
def n2_5 : List Nat := [63,4032,1056964608,1090785345,2181570690,4363383044,8726282760,17464886288,34905131040,67645734912]
def n2_6 : List Nat := [63,258048,16515072,1056964608,1090785345,2181574594,4363141380,8726282760,17464886288,34905131040,67645734912]
def n2_7 : List Nat := [63,258048,16515072,1056964608,1090785345,2197561474,4363141380,8726286280,17452565520,34905131040,67645734912]
def n2_8 : List Nat := [63,258048,16515072,1056964608,1090785345,4363141380,8726286280,10907856842,17452565520,34905131040,67645734912]
def n2_9 : List Nat := [63,258048,1056964608,1090785345,2181574594,4363141380,8726282760,17464886288,34905131040,67645734912]
def n2_10 : List Nat := [63,16515072,1056964608,1090785345,2181574594,4363383044,8726282760,17452565520,34905131040,67645734912]
def n2_11 : List Nat := [4032,258048,16515072,1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,34905131040,67645734912]
def n2_12 : List Nat := [4032,258048,1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,34905131040,67645734912]
def n2_13 : List Nat := [4032,16515072,1056964608,1090785407,2181570690,4363141380,8726282760,17452565520,34905258016,67645734912]
def n2_14 : List Nat := [4032,16515072,1056964608,1090785407,2181570690,4363383044,8726282760,17452565520,34905131040,67645734912]
def n2_15 : List Nat := [258048,16515072,1056964608,1090785345,2181570751,4363141380,8726286280,17452565520,34905131040,67645734912]
def n2_16 : List Nat := [258048,16515072,1056964608,1090785407,2181570690,4363141380,8726286280,17452565520,34905131040,67645734912]
def n2_17 : List Nat := [258048,16515072,1056964608,1090785407,2181574594,4363141380,8726282760,17452565520,34905131040,67645734912]
def l2 : List (List Nat) := [n2_0,n2_1,n2_2,n2_3,n2_4,n2_5,n2_6,n2_7,n2_8,n2_9,n2_10,n2_11,n2_12,n2_13,n2_14,n2_15,n2_16,n2_17]
def n3_0 : List Nat := [63,4032,16515072,1056964608,1090785345,2181570690,8726282760,17464886288,34905258016,39268383012,67645734912]
def n3_1 : List Nat := [63,4032,1056964608,1090785345,2181570690,8726282760,17464886288,34905258016,39268383012,67645734912]
def n3_2 : List Nat := [63,16515072,1056964608,1090785345,2181574594,4363383044,8726282760,17464886288,34905131040,67645734912]
def n3_3 : List Nat := [63,1056964608,1090785345,2181574594,4363383044,8726282760,17464886288,34905131040,67645734912]
def n3_4 : List Nat := [4032,258048,16515072,1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,18555409535,34905131040,67645734912]
def n3_5 : List Nat := [4032,258048,1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,18555409535,34905131040,67645734912]
def n3_6 : List Nat := [4032,16515072,1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,34905258016,67645734912]
def n3_7 : List Nat := [4032,16515072,1056964608,1090785407,2181570690,4363383044,8726282760,17464886288,34905131040,67645734912]
def n3_8 : List Nat := [4032,16515072,1056964608,1090785407,2181570690,8726282760,17452565520,34905258016,39268383012,67645734912]
def n3_9 : List Nat := [4032,1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,34905258016,67645734912]
def n3_10 : List Nat := [4032,1056964608,1090785407,2181570690,4363383044,8726282760,17464886288,34905131040,67645734912]
def n3_11 : List Nat := [258048,16515072,1056964608,1090785407,2181574594,4363141380,8726282760,17464886288,34905131040,67645734912]
def n3_12 : List Nat := [258048,16515072,1056964608,1090785407,4363141380,8726286280,10907856842,17452565520,34905131040,67645734912]
def n3_13 : List Nat := [258048,1056964608,1090785407,2181574594,4363141380,8726282760,17464886288,34905131040,67645734912]
def n3_14 : List Nat := [16515072,1056964608,1090785407,2181574594,4363383044,8726282760,17452565520,34905131040,67645734912]
def l3 : List (List Nat) := [n3_0,n3_1,n3_2,n3_3,n3_4,n3_5,n3_6,n3_7,n3_8,n3_9,n3_10,n3_11,n3_12,n3_13,n3_14]
def n4_0 : List Nat := [4032,16515072,1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,18555409535,34905258016,67645734912]
def n4_1 : List Nat := [4032,16515072,1056964608,1090785407,2181570690,4363383044,8726282760,17464886288,18555409535,34905131040,67645734912]
def n4_2 : List Nat := [4032,16515072,1056964608,1090785407,2181570690,8726282760,17464886288,34905258016,39268383012,67645734912]
def n4_3 : List Nat := [4032,1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,18555409535,34905258016,67645734912]
def n4_4 : List Nat := [4032,1056964608,1090785407,2181570690,4363383044,8726282760,17464886288,18555409535,34905131040,67645734912]
def n4_5 : List Nat := [4032,1056964608,1090785407,2181570690,8726282760,17464886288,34905258016,39268383012,67645734912]
def n4_6 : List Nat := [258048,1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,18555409535,18555412479,34905131040,67645734912]
def n4_7 : List Nat := [16515072,1056964608,1090785407,2181574594,4363383044,8726282760,17464886288,34905131040,67645734912]
def n4_8 : List Nat := [1056964608,1090785407,2181574594,4363383044,8726282760,17464886288,34905131040,67645734912]
def l4 : List (List Nat) := [n4_0,n4_1,n4_2,n4_3,n4_4,n4_5,n4_6,n4_7,n4_8]
def n5_0 : List Nat := [4032,1056964608,1090785407,2181570690,8726282760,17464886288,18555409535,34905258016,39268383012,67645734912]
def n5_1 : List Nat := [1056964608,1090785407,2181570690,4363141380,8726282760,17464886288,18555409535,18555412479,34905258016,67645734912]
def n5_2 : List Nat := [1056964608,1090785407,2181570690,4363383044,8726282760,17464886288,18555409535,18555412479,34905131040,67645734912]
def l5 : List (List Nat) := [n5_0,n5_1,n5_2]
def l6 : List (List Nat) := []
def b0_0 : List Nat := [1524095253008464,11401167934501296,22859675001737382,22800162174960915,1418538659665295,22987615301174394,2715545261088019,22870529354646801,23901330130614352,10362490255381786,2710434208055376,22800161994605844,1840755090235572,7708930608415837,23508781118292381,22810635089425687,24024468239018397,20164198288366871,22863448319230365,22803021058688275,7276745231744344,22934821559659271,7266810393574690,22810697036117264,7083196810633396,19759732626352530,10526434777414063,22810635269868819,7610959385647690,20164361495347645,22863413951103408,22803184267445523,7610988176645514,22863928829510407,7601061928410402,22804509286880528,24939261992476852,19865552032414995,22860147678812622,22805728453324049,11410897601092232,24887519855527034,11400355336719635,22823321873073425,13363613073281672,2534517182544647,22987538489180808,22805040146523418,11938698368809805,7832350752060527,15210810693944197,22806899625493776,1277782322092933,22860364007538760,15206309194927024,22825445936233744,17919981572620432,3168145114125587,18676472170972000,22824750151365904,1277797589045693,21431127752175688,11788002206980543,22803330749539600,23954099630434749,1284862097560851,23122792914914428,22862128704949521,20963456731949237,19660072211225767,1329893990763642,22876218065057041,1277809776173460,22987005415801949,13687984082160930,22933124673813786,20963437976939271,7145920489985191,2542870353969745,22986687628616976,23303187635300532,5467870487]
def b1_0 : List Nat := [1524095253008464,22976800577728944,22824490629630115,22800162174960913,1418530065536400,22976800573523066,2715545261082787,22817752796513553,23743000456214608,10362490217598234,2710434208055376,22800161994605850,1840755090235572,7708930570667101,22828297929392541,22810617909556497,24200390099462557,20164198288364827,22828298298491293,22803021058688273,7276719424200034,23004520288938759,7266810393562385,23004331358373136,7083196827410612,19759732626352530,10478502929795503,22810618089999633,7610959385647690,20164361495347645,10478502929793456,22803184267445521,7610970959025543,22846259334054663,7601061928406289,22822101472924944,24886485434343604,19865552032423186,22824963306719694,22810607536172305,20171791797639835,22829208319855738,22817684079545617,22828209545878801,13645090772096194,3168145118890759,23000266389882128,22828211207634193,15210785077586365,20168072347976977,15861704552907616,22806895119189265,13645089291668400,22825445923422983,15200886299593679,22824964891393296,18676445572604084,22824750139125009,7838368723929982,22820896712574225,2544417812910527,2534517177706640,7900438479803035,22803300320406800,1295376169080163,13640606826094665,20161882764119313,22826944332860689,20963439552080053,19660072211221671,1329893990763642,22817684379026705,7118387407909454,19651095729592724,22828212193626184,22827528444216593,3230514442180755,19657134453438647,21437518212270855,22800710819415313,2544504322961814,19976886172288093,3176189202566417,22828211929498896]
def b1_1 : List Nat := [1524121022834768,23170340398215600,22824490629630118,22852938733094161,1418538659687746,23170340389815418,2715545261082790,22817752796513553,23901330130614352,10362490217598245,2710434208098384,22923307296916773,1840780860039348,7708930570667101,22828263590631837,22828210095600913,24024494008822173,20164198300949783,22828263590627741,22820613244732689,7276719424191832,22934821563853575,7266810393562385,22933936827708695,7083256940175540,19759732655712658,10531288090446255,22828210276044049,7610985155451466,20164361507930557,10531288090446256,22820776453489937,7610970959027564,22863928833704711,7601061928406289,22822101472924947,23549505064771764,19865552044997907,22824963306719694,22828208312151313,1277783990131355,13006978891155528,22827532951260433,22828209696947473,24868905466232976,3168145118932241,22929897645706513,22828211207634193,15210793667520957,20168072352171281,15861704552909664,22824487305233681,13645089291668400,22825445927617287,15200886299593679,22824990661203217,18676454162538676,22824750143319313,7838368723929982,22820892628086033,7874850177826888,2534517181906114,7900438479805086,22820892506451219,1277783983037777,1284862088826952,20171112556563580,22828209696947473,2562012928573584,3168145118589073,20250161677110394,22828211442629905,1330559907458141,10384463267781828,22926090446605030,22817688460084497,2597197936364871,3220947445764243,13643542394604743,22827532837797137,2544469963223446,20029688504419421,3176189202566417,22828211912664337]
def b1_2 : List Nat := [1524095253008464,15207075890246064,1411197742650642,22845812701433104,2878667808297040,12843624106892570,1407993663490202,22817755707376916,1418598902453573,2534517176959565,1410828375478426,22871534830200080,7276791729416296,15312680538401206,7269397092140306,22810625609864464,25027222844985757,1267261317354779,22981668690755997,22803023970233620,2544507398124286,11510912926935184,22994534105931048,22803022443484432,16072894713108911,11580697557373841,7603648706675274,22803188772865296,1277789628568147,22846843449606216,7606406075684122,22846053185893648,10320155389493392,3168145121628749,23004142841135536,22838630771750160,15210785077586365,20168072347976978,15861713142842208,22806895119189265,13486759617270704,22843038109467390,15200886299593679,22842557081632016,18676445572604084,22842342325169426,7838368723929982,22838488898618642,2544426402845119,2534517177706640,7900438479803026,22803300320406800,1295382179517098,13640606826094665,20161882764119342,22844536518905105,20963448142014645,19660072211223719,1329893990763642,22817684379026705,7118464679572046,19651095742175636,13275729897228360,22827528444216593,3230763512535187,19657057185970359,13908060903344894,22800710819415313,2544504322961814,19972960572179549,3176189202625190,23000397167392016]
def b1_3 : List Nat := [1524121022834768,15207075894440368,1411197742652691,22863410720165139,2931444365410384,12685294512190088,1407993663490202,22817755669628197,1418667570473717,2534517265039949,1410828375500954,22924311388333335,7276860448893032,15312680550984118,7269397092146451,22863410745343251,11516432551788957,1267261338403470,23175156954859933,22820616118529303,2544472988048123,22934357732550800,22924165361745189,22926167745795351,16072860353370543,11422367895559057,7603648706681418,22820778870146323,1277798229930582,12901374233509960,7606328766274853,22863540072746257,10320181159297168,3168145125823053,22929846080936368,22856222957794579,15210793667520957,11405308284568851,15861721732778848,22824487305233681,13328429942873008,22860630299706101,15200886299593679,22860175041680657,18676454162538676,22859934523796755,7834778131270526,22856074911411473,7874867357696072,2534517190294722,7900438479805086,22820892506451219,1277801234210129,1284862087807048,11410201817680600,22823588236602641,2562010839810192,3168145202475153,14866952747518600,22822636573967639,1330557944523430,10384463267781828,22926090446645990,22817688460084503,2597198007708999,3220947517067411,13326882970320071,22827532837797137,2544469963223446,20029688504419421,3176189202601250,22933911057818897]
def b1_4 : List Nat := [2931470136559696,15207075919770248,1411197742652691,22863413473219856,3406450569498704,13001953785548057,1407993663496346,22870532303258900,1418585568757955,2534517176959565,1410828375466138,22958542277489936,11516499976185960,15312680569733774,7199028331185427,22810636906634512,7206338365215129,1267261319728407,7223990685303193,22802989648235796,2544469201697179,22934615401220240,22924165361730841,22802988083746064,16178413469637039,7832350761720727,11405468763718360,22857820757312787,1277799250383689,13006884413128776,11410201817696984,23105063288814881,24939262898372752,3168145152462214,12917803848336008,23104369013896549,15210785077586365,20168072347976979,15861721732776800,22806895119189267,13645106471541680,22860630295511815,15200886299597775,22808223117464848,16072802038030516,22859934510910739,7838368723934078,22856081084663059,2544434992779711,3168145113411728,7830069735621275,22803300320406800,1295389867678163,13640606834483273,20232260102430032,22809317933950227,20963456731949237,19660072219614375,1329893990767738,22876218065057049,7118376019533896,19651095763370388,23936588554215496,22964486373940505,3230505852313780,19657134717679799,21437518212303623,22800710819415329,2544409816904086,22963056674112605,3176189202582115,23929346306503952]
def b1_5 : List Nat := [2931470136561744,15207075923964552,1411154792979731,22863413477416208,1506477296832592,7601152669691162,1407993663490202,22817755745125658,1418593705709655,2534517176959560,1410828375466138,22870607117077776,11516508566120552,15312680594881166,7269354142467347,22810633284994320,25044815031030173,1267261321551133,7269336962597277,22803024007982365,2544524574911811,10278858608404624,23029718477997338,22803022443484432,16178465009244591,7744346873437079,11405468763718360,22822636385223955,1277781617631965,10525269476786248,11410201817813720,22823382153624849,24956855084417168,3168145156658567,12972719883190920,22822894037185821,15210785077576120,20168072347976979,15861721732776800,22806895119189265,13645106341518225,22860424137081607,15200886299593655,22808223117464848,16776489479807156,22859934510992659,7838368723929982,22805202902074643,7874867332530248,2534517190294722,7900438479798942,22803257370723600,1277797669050832,1284862084632648,23316306961407100,22862128704949521,20963456731949237,19660072211225767,1273294899154042,23310295871151376,10284969507455048,3167217442247240,23031643562868808,22817688460084509,2597434951944654,3220947483512979,13643542394629319,22827532837797137,2544409833681302,22980623090353245,3176189202584160,23039558688531728]
def b1_6 : List Nat := [2931495906429008,15207076053987976,1411094663437587,22863409813753104,1524069481414736,13001953785328048,1407993663490202,22817755745125668,1418667571662158,2534517176959553,1410828375498906,22924311388333328,11516577285597288,15312680569651854,7269294012925203,22810633280797968,7276707124707741,1267261319735734,23531951166620061,22803024007982359,2544472989154678,10261257832425616,22924165361730873,22803022443484432,16178413469637039,7621141441584023,11403612511568600,22822633390048531,1277798800077398,13006884400545864,11410201817680600,22823588312104209,10478485969862800,3168145286744659,14872676428972680,22822894037185815,15210785077561777,7603540660520211,15861721732776800,22806895119189267,13645089165843346,22860114899436295,15200886299593619,22808223117464848,16143170782208180,22859934510918931,11739024253815678,22855970926200080,7874867357696072,2534517190294722,7900438479798942,22803197241167120,1277801234210129,1284862083170376,7606483385097340,22863540097924368,2562001343905936,3168145125822609,20250161677107632,22820781147653395,1330574218422734,10384463267781828,22926090446643942,22817688460084503,2597198007325802,3220947517067411,13643542394617031,22827532586016017,2544409833681302,23532474848281693,3176189202601250,22933910344396048]
def b1_7 : List Nat := [2931573239152726,15207075961713288,1411197742654741,22898615067127056,25132783154483280,13001953796205859,1407993663490202,22817754226787604,1418550726666320,2534517176959565,1410802605662362,22871534830200080,10531303197960296,16069513972986590,10314752968918293,22803185832658192,24605010459611568,1267261329943840,23145000294973872,22803185698401568,2544546622531997,10366836718534800,7601371317043786,22810667523038480,16178396419803598,7832350753336215,11405468763718360,22822636385223957,1277781743526651,13006884400545864,11403285934672600,23086569159423249,13486749783457936,3168145314936126,14872676428972680,22822894037185815,15210785077586365,20168072347976981,15861738912645984,22806895119189265,7276717943598000,22894912724468125,15200886299601766,22807913888134416,18676445572604084,22895118883302677,7838368723929982,22891265456751893,7874841584396701,2534517198683330,7900438479798942,22803300320406800,1295410545382570,7269125921693769,25005156821664890,22897313077038357,20963473911818421,19660072211229863,1270185342831738,23134374010707216,7118413190296142,19651095742167444,22897712624601160,22803021360825617,3178141623556243,3220947441563828,7275169528199581,22891141016681745,2544409833681302,21085735058965597,3176189202574613,22898615016580368]
def b1_8 : List Nat := [2931461570003030,15207075940741768,1411197742652691,22863413494199568,1418516365109328,13001953802093854,1407993663490202,22817755745125652,1418633211868494,2534517176959565,1410785425793178,22871534830200080,10531380507371624,16069513918460638,10314752968918291,22803185832658192,7276707204360605,1267261319786909,23056928014369200,22803187216778515,2544438629408079,10366836718534800,7601371317043786,22810667514645776,16178379239934414,7832350753332119,11405468763718360,22822633310317843,1277832825782926,13006884400545864,11410201817680600,22823588312104209,25027223828594832,3168145173443979,14868963773678216,22822894037185815,15210785077586365,7269125916919059,15316363835376480,22806895119189267,13645089140677516,22860063359828743,15200886299593613,22807295404307728,18676445572604084,22859934511213843,7832072167656318,22856077000174864,7874867357696072,2534517190294722,7900438479798942,22803300320406800,1277801233847394,1284862083131464,7272231770569852,22933908842102032,2562001264214160,3168145143754897,7267128376329338,22820617938857239,1330608448137647,10384463267781828,22926090446611174,22817688460084500,2597198007313508,3220947500290195,13643542394617031,22827532560837905,2544409833681302,19818479188477021,3176189202593058,22933911057818896]
def b1_9 : List Nat := [11516449731228061,15312680569651854,7269397092146451,22863413464706323,1418517761130576,1267261338445904,22976073912846749,22820616194026772,2544472989154708,2657722626271376,22924165361739034,22873390285446420,10531321749379503,16069513918460638,10314752968924435,22855962390791443,1524070957088848,1267261319774294,22976125477620144,22820779402822931,2544438629408079,2763327277990032,7601371317049930,22863443166366995,16178379239934414,7832350753332119,11405468763720408,22822631912932627,1278674611810470,1601676055429192,11410201817680600,22823588312104209,2878670188609680,3168145156657315,14867107441838728,22822894037185815,15210793663326653,1408067528492307,15210810693946208,22824487305233683,13645089291672496,22860011824415495,15200886299593607,22860999675598097,18676454162538676,22859934523796755,7829210322733950,22856077000174867,7874867357696072,2534517190294722,7900438479805086,22820892502256915,2720360489477212,1267261310816995,1414032421081168,23127422888590609,2544442042116176,7072751462699152,3467207596613712,22817757489956119,1330701565878376,10384463267781828,22926090446611174,22817688455890196,2597198007686471,3220947483512979,13643533804682439,22827532535659793,2544444193419670,22987117085099100,3176180612650274,22933911057818897]
def b1_10 : List Nat := [11516423961424285,15312680573846158,7266260369310995,22951867478869264,25167960333341085,1267261321551128,22976065318715805,22803024007982356,2544481683948949,2640121833515152,22941757547775256,22803021537072400,10531330339314095,16069513918460638,10309708554994963,22855960884327696,7628550926750128,1267261319777555,22986559286968752,22803187216778515,2544434942613939,10366836718534800,7601371317043786,22810679839593744,16178379239934414,1408067529382807,11401163184833240,22857820757312807,1277798445093513,13006884413128776,11410201817690840,22910621529169174,25080000386728080,3168145148265872,14872676428972680,22910854967407896,15210785076838480,20168072360559891,15228402884182880,22806895119189267,13645106471541680,22859702582575879,15200886299597667,22808223117464848,18676445572604084,22859934511213843,1417219286801278,22856077000174867,1277804957603994,13634636857114696,7874171579703376,22800162778940731,1418576804479120,3168145112203666,1416970178707653,23556835151922448,13645107324667977,2552117968100103,20250161677114494,22863412994587923,1330577087327325,10384463288753348,22943682632655590,22870465018217748,2597235873861734,3220947475124371,13643542394619079,22915493768019222,2544409833681302,22941710686651485,3176189202579630,22942019957986576]
def b2_0 : List Nat := [1524155382573136,15207075890246064,1411197742648593,22845812747408658,2878667808297040,13001953777098021,1407993663490202,22817755745125649,1418521471429957,2534517265039949,1410828375480474,22994680132511003,7276714420004968,15312680546789814,7269397092142353,22845812705525010,23426342504878493,1267261313158427,22828298126526877,22820616194026769,2544421378252094,23004331356514448,22994534105931048,22996536489973019,16072808813762991,11739027235965841,7603648706679370,22820780958909714,1277781038633555,22846585755762760,7606483385093393,22828211891746065,10320172569362576,3168145117434445,23004142509789616,22821038585705746,15210793667520957,20168072352171281,15861704552909664,22824487305233681,13645089291668400,22825445927617287,15200886299593679,22824964891393297,18676454162538676,22824750143319313,7838368723929982,22820892628086033,7874850177826888,2534517181906114,11735225648843197,22838515121628434,24270767569168829,1267261313158418,20196456953056378,22826914475660561,2544421377161991,2552117959315600,20162192152759422,22826953073863953,19661618399231143,21463116661642333,1267874650425419,22823415737120017,1277784023146900,22828838950159453,21428520159317265,22823723115781393,13645090459596983,20962529632599133,2534821585259714,22998082694984977,19978272911845520,19652023442508911,22828298017474740,1297]
def b2_1 : List Nat := [2878693578426448,15207075919764761,1411197742650642,22845812697226512,2878676398231632,13001953781292313,1407993663496346,22870532303258900,1418585568757955,2534517176959565,1410828375476378,22958542277489936,23426409928255592,15312680586382619,7199028331185426,22810628333481232,7206338365215129,1267261315534107,7224025045041561,22802989648235796,2544503561443739,23004331310368912,22994534105931048,22802988083746064,16178447829375407,7832350757524375,22840389772281104,22845812029773074,1277792577195322,13006978903744584,23109007927987481,23109822112611617,10478488687845556,19976886246132307,15854384016067873,22806900263027984,15861695807476576,1267261316541714,16618177323107168,22806898069224722,2544428617601999,22842557073129616,15201195688235927,22807321169923344,7839676277232510,1267261315607674,7874171579699646,22803296238732562,3177746020991120,3168145113405620,7838119615824317,22838674430270736,13645098734733385,2534517187873543,20232260102427770,22809317933950226,20963448142014645,19660072215418023,1329893990765690,22870460937159961,1277850360640078,7110718931484852,1276232656801157,22969086848455956,2597335041605776,3168145184929939,21516816260563719,23105202162253089,2544558485617831,7145920483590324,2542870354147917,23103793488141584,8138723265013940,5508068457]
def b2_2 : List Nat := [2878693578428496,15207075886210330,1411154792975633,22845812701422864,1506477296832592,7601152661302554,1407993663490202,22817755745125658,1418516396298327,2534517176959560,1410828375478426,22870607117077776,23426341208778856,15312680544406813,7269354142467345,22810624695059728,24904077542674845,1267261313158429,7269336962597277,22803024007982365,2544421378256190,10278858608404624,23029718478023976,22803022443484432,16178361930029487,7744346873432983,22840389772281104,22828211253794065,1277783983033708,10472467150178376,22827532951260522,22828209696947473,14911719571038388,19976886178868047,15854341045390609,22806900258833680,15861695807476576,1267261312347409,16072810835772256,22806898069224721,2544419927002039,22824964887085200,15201195688233879,22807664763194640,7839667687295870,1267261311413370,7741180639478427,22820910109949202,2544409191415952,3168145121794192,7750158664630721,22821056474416400,1295366943293512,13640606826094665,20161882764119313,22826944332860689,20963439552080053,19660072211221671,1273294899154042,22817714661907728,10285003867193416,3167217404498504,23031643562868808,22817688460084509,2544417875642830,2587319511421072,21516816260565767,22823727185542417,2544421046664359,7145920483590324,2542870353996369,22822292741621008,23795768844544180,5442669853]
def b2_3 : List Nat := [2931435776821328,15207075919770248,1411197742646544,22810611145272592,1506503066636368,13634636852931865,1541730418073680,22800162778940697,1418508085002384,22958538368385428,2715545261080661,22958490284868884,11516499976185960,15312680540375694,7199028331185424,22810611107478800,7206338365215129,13637462904327440,7241522745999769,22802987001087248,23039309525845368,7110718933992720,22800091893498265,22802991833468176,16178353340094895,7832350749131671,11405468763718360,23104111361934608,11411018218066653,13640263294796994,11400974114032351,22810611598243088,12906207644524948,1267261307809125,12813462458114696,23104369013896464,15210785077586365,20168072347976976,15861695962973024,22806898069224720,2544411337065399,22808223104565392,15203120773104634,22807321161534736,16072802037809224,22807157952777488,7838368723927934,22803317923904784,7118378527654032,22803301071640980,11734606871560637,22803295936595216,8226685306726845,13640606820506896,20232260102458677,22809318873933072,1277774780804223,1284862084632648,23460619607452796,23108389028687137,7118378980645011,23460894924618132,13634562964358343,23460864032136464,20963575415892743,7108485622142119,10372932608491664,22800710366283024,2544409817592397,22804726999712861,7116839816036963,22810928234056976,19872745263392840,5593738345]
def b2_4 : List Nat := [15210815995562064,7829215431398240,22845873317249104,22835349487256850,2720347072284835,1267261323399898,1413955111657552,22959483299175700,2544407682377808,7072751458504848,1514474551410768,22958700826412313,7206342093386598,11581316030843325,7205049875334418,22838176251694352,7223930549059656,13479133246706394,7236970080666009,22802987001087259,3177826070327950,7075517382056116,7591880492089753,22807214512008475,15210784924144480,22842402454307962,15200267522315141,22842771830048016,17163517573985022,2534517187181842,16178372567139168,22806895572395282,15738550710997905,20164473173832978,7846733755748797,22838502295993618,2544409212387472,3168145121775760,7830069735621266,22803300320406800,1295381277741523,13640606830288969,20161882764121418,22844536518905106,3195323036311732,20962529637562549,20170244851537170,22958452150263058,10390556983459912,3167217438347854,24878823097532488,22870465018217753,2544487820217074,2587319578529936,13477161455997694,23830326162078992,13909108774333182,3167835947316391,10365286799147152,22800714749478247,3178226824477283,19865552030114909,2773454]
def b2_5 : List Nat := [15210815995564112,7741254501176160,22845881911378000,22817757301212434,2720346745131093,1267261310816688,1413955111669840,22976147776257297,2544407682367568,7072751462699152,1567251122126928,22976293012456724,7276710837564262,7744346867427768,7275418636289298,22845812713997584,7276707123970120,13479167644199350,23281045242151325,22803021360825629,3177843250053704,7075517382060212,7591880492089757,22807214491026717,15210784924144480,22842402454307962,15200267522313093,22842505542012176,16741305108919038,2534517182938386,16178372567139168,22806895572395282,15738550878770105,20164473169638674,11576277197164989,22838437359011088,2544426402845119,2534517177696400,7900438479803026,22803257370723600,1277789079114192,1284862084632648,23281122589316220,22826909968925969,3195340232886417,20962529637562549,20170244851535122,22800094801839377,1278002195734603,10278858624483472,1268183888147018,23039417451848976,8138731401963592,2534517290988649,13476877849627842,23038677790080299,13908971335379710,3167835880207527,10435655543324816,22800714749478173,3177960523922016,23035581491946589,2681694]
def b2_6 : List Nat := [2878676421935190,15207075886210334,1411197742648593,22845812718208272,1418516365109328,13001953818871070,1407993663490202,22817755745125649,1418521471415621,2534517176959565,1410785425807514,22871534830200080,10478492280088680,16069513910066450,10314752968918289,22803185832658192,7276707204360605,1267261315592605,22828220972302768,22803187216778513,2544421378233670,10366836718534800,7601371317045834,22810701874384144,16178362060065230,7832350753328023,22840389772281104,22828208177868049,1277784024976691,13006978891155528,22827532951260433,22828209696947473,7311895199850676,19976886178863519,15854384016035089,22806900258833680,15316338038598045,1267261312283921,15984849884578656,22806898069224721,2544419750841229,22824887577673872,15201195688233870,22808592476351760,7276717733874558,20164473164523933,7846733755748797,22820910109949201,2544409212387472,3168145121794192,7838119615824321,22828211153081616,1295363868868680,13637497269772361,22823725752156573,22996535407314193,3177825356253329,3185745890365620,7275805183367581,22820772247338257,1277778857435211,10384463267774608,22996459190782691,22817688460084497,2544421377877092,2587319511421072,21516816260565767,22823727185542417,2544421046529125,7145920483590324,2542870353992273,22828211169867024,23795768844544180,5442669851]
def b2_7 : List Nat := [2931573239152726,15207075886216483,1411197742648593,22898615066957077,2931444366430288,13001953777104163,1407993663490202,22817754226787601,1418550726666320,2534517256651341,1410802605693082,22924311388333335,10531268838221928,16069513910072608,10314752968920337,22891146762880277,10531270214013360,1267261311726880,22828340946176432,22820777884445969,2544546622531997,10366836785643664,7601371317045834,22933812825349399,16178362060065230,7832350753328023,22893166330415867,22823619721839889,7276719423036131,13640503747185053,13424075509107451,22829010751452433,14911725925408948,19976886178855759,15854384016035089,22824492444878097,15861704397411168,1267261312347409,16618168733174624,22824488736189713,2544419587263334,22824990661083280,15201195688233882,22826184662396177,7839667687295870,20164473168718970,7846733755746749,22891258297773329,2544452172648895,3168145134383248,7838119615834561,22828211455218961,1295375533228104,7269125921693769,23087608542825594,22826909968925969,3177739456907409,3185745894559924,22827300909780095,22826914051976465,1330555401332808,10384463267781828,22926090446605030,22817688460084497,2544421378024620,2587319534938256,13635491130471178,22926166826794263,7593375064844701,7145920488373347,2542870353984081,22828211220223249,23303196225235124,5442669847]
def b2_8 : List Nat := [2931573239152726,15207075961713288,1411197742656789,22898615067118869,1277779187800218,13634636894863432,1418550726658128,22817757301212437,1418550726666320,2534517256651341,1410802605693082,22924311388333335,10531303197960296,16069513972986590,10314752968928533,22891146762880277,23707817559081032,13637660541787424,7716649321400752,22820780958909728,2544546624373174,10366836785643664,7601371317076554,22933812825349399,16178396419803598,7832350753336215,11405468763720408,22822631879361813,11410880756914904,13639567442986257,11409583342420622,23086571411764497,13486758373392528,3168145277187390,14872676428974728,22822894037185815,15210793667520957,1267261329048853,15984884244319072,22824490255269137,15210827898989414,22894912728663162,15200886299601766,22895256342918417,18676454162538676,22895118904274197,7846733755747198,22891259816176917,7839700172188095,20164473185496186,11788002206984637,22891291679761685,19749575755753917,13634568119168098,1330710034548808,22817688581719331,10390685838729289,7110719012549198,1276232656796951,22828245521212689,2597247284183184,3168145278351507,22924191144131335,22823727185542423,2544455754382431,2552117984481424,20162192152837246,22932506190130455,19661618399456533,7145920506614877,2542870353984081,22898614273783057,23303196225235124,5459455255]
def b2_9 : List Nat := [15210798839070806,7829215431398240,22845916283699280,22817754226787602,2720424033579088,1267261310816986,1413955111657552,23057159468756241,2544407682377808,6984790536671376,3467207596605520,23046661756634388,10320159023336337,7832239078527634,7603373749076400,22838421610097936,24921669806211144,13479330808657170,23338394094961072,22803184569582866,3177745682164298,7198722812117172,8137289929098523,22807214512008466,7276709018112864,22842136166334877,15200267522315110,22824870406284560,16002433295053566,2534517182852370,16020042854990688,22806895572395282,15738551331755045,7269125921174802,7838368723927485,22838488898618642,2544426402845119,2534517177706640,7900438479803026,22803300320406800,1277789993112234,1284862083131464,7272154461166716,23004380627727632,2562095753494672,3168145160532113,7267128376329338,22820617938857243,1330642807876015,2533898705853636,12847366351128648,22881070597580062,13275649726933064,2534517182534756,13476877849627842,23003493417991470,13908971335379710,3167835880207461,10435655543324816,22800714749478171,3177986587308710,23000397119857757,2677598]
def b2_10 : List Nat := [15210902254272678,7741254505372512,22863508473938000,22817754226787603,2720449803382864,1267261310816688,1414032421087312,23046516537212177,2544407682367568,6984790507311248,1567251122126928,23046661756634388,7751708454992791,11739559806550456,11403285934676616,23966180944672017,10531271117783112,21432854593847894,12936917027424904,22805039995454737,3177843205619080,7304327468433588,11937254560295649,22807214491026705,7276709018114912,22859728352379293,15200267522317158,22860054782567696,16002433295072007,2534517182852371,16020051444925280,22806895572395280,15738550878772153,7269125921174803,7750407772733880,22805202902074643,7874867332530248,2534517190294722,7900438479798942,22803257370723600,1277797668688336,1284862083131464,7272231770689949,23321031424359696,2562001264214160,3168145168920721,7267128376329338,22820617938857245,1278020868565423,21463116655248135,1267874650482763,23033207684482320,7118376019533896,19651095779928468,8137246979426376,23034855118118189,13645193538812087,19800878417984605,10435655543327938,22800714749478160,3177840264819296,23039550041728093,2682157]
def b2_11 : List Nat := [23426333913493917,15312680565388568,7266260369310994,22951764399654160,25062407217074589,1267261317354776,22905696574538141,22803024007982356,2544464348890430,2640121833515152,22941757547791656,22803021537072400,10478536601311663,16069513914260754,10309708554994962,22838368698283280,7628550926750128,1267261315583250,22916181923496368,22803187216778514,2544426352677299,10366836718534800,7601371317047882,22810679835385104,16178370649999822,1408067525186455,23187902052205840,22845812029773078,1277792577172802,13006978903744584,22915493881492758,22916213576842518,14911719571038388,19976886199829327,15851247158998294,22842084635116816,15228377109877600,1267261316467986,16618177323107168,22806898069224722,2544428164617059,22842557073129616,15201195688235927,22808592480546064,1418528371020670,20162050810610810,2715545261084835,22905713726735636,7874874413955152,10362490236828866,2710434208055376,22800161994605961,1418576984907956,19651370600793181,20196456953065576,22845844832664850,2562021518508176,3185745898762385,22844893095826559,22844506238020882,1277821807108171,10384463280357520,22943682632659683,22870465018217748,2544459315720294,2587319532392592,21516816260576007,22911688115764502,2544463996337319,7145920483590324,2542870353986129,22906525639341328,3705492381821108,5461415192]
def b2_12 : List Nat := [15316336147018141,1408067516797798,23662177762705821,22803025564069144,1277792577176978,1372865963026504,7272154461152538,22951612659528976,2649962194436240,3168145148297366,7267171346973976,22943917574814992,1418512884861841,1513672171212880,7609670250828208,22838382372424976,25044815108522056,13479330808648978,7663752491598256,22803184569582866,3177745682164298,22846877809344692,8137289929098520,22807212980339986,15210802104013664,22842093216662650,15200267522315105,22842771830048016,15263561481188094,2534517186960658,16178372567139168,22806895572395282,15738551331755045,20161337847706898,2877371076612176,22871167769826578,1418593673822280,21431127755621118,1412434693290431,24947043265185040,3177726379593808,19651164476156084,1839182744420432,22844519036898607,2544430092925703,2552117963509904,20250161677112446,22845812218608914,1330568497392733,2533898726825156,12847366351134792,22881044827776282,1805570195777608,2534517202171162,13476877849638082,22950716859858223,13909014285052670,3167835901179047,10435655543324816,22800714749478168,3177993063332014,22942019924370525,2670802]
def b2_13 : List Nat := [15316408906052238,1408067516799846,23873283995238809,22802991204322584,1277797438374297,1372865963018312,7201863009608090,22943746535251216,2649962177659024,3168145114710166,7196802602796312,22943917574814992,1418538658872215,2921734249824336,11409583342434952,22857830152555795,12818281073360968,21432854354772707,11459173047401096,22805039995454751,3177800234982798,10525269472592052,11937254560455390,22807212980339999,15210810693950304,22859685402707066,15200267522317153,22860364020286736,15263561481206535,2534517191154963,17920007990707040,22806895572395280,15738550710999953,20161337851901203,3405136783775824,22871167807575315,1418585083887688,21428963092103943,1412434693343427,22941534056121616,1524060891418704,19651164475928756,1839182744420432,22862111222943049,2562030977956615,3168145126977681,20250161677108346,22863412994587923,1330577087327325,10384463301336260,1268183888077542,22970010780345616,1805570195777608,2587319542691097,13635491130295050,23812733976034576,20963558236023559,3167835939804327,10365286799147152,22800714749478160,3177795495182510,19863387366597725,2771154]
def b2_14 : List Nat := [15316443228041870,1408067516799846,23873283995238813,22803025564069148,1277801171314067,1372865963026504,7272231770579357,23021992268143888,2649962194436240,3168145114714262,7267171346973980,23014286318992656,1418538658872215,2921734249824336,11409583342611080,22857830186110227,10531296887586888,21432854564487766,11459173047382664,22805039995454742,3177817423242639,14906917798559924,11937254560293601,22807212980339990,15210810693950304,22859685402707066,15200267522317153,22860097732250896,15263561481206535,2534517191154963,17920007990707040,22806895572395280,15738550878772153,20161337851901203,1505180237994064,23152642142557459,1418679573168200,21428035379168007,1412391743619159,22976718428210448,1576837449551952,19651164492712116,1839182744420432,22809317480744240,13645107324667977,2552117968077575,20250161677114494,22863412994587923,1277800529194077,21463116655248135,1267874650488907,22980431126349072,7118376019533896,19651095775732116,1804101443166280,22982078559984924,13645184948877495,20962529653570653,10435655543338178,22800714749478160,3177812675055790,23012388668548189,2678994]
def b2_15 : List Nat := [16072938362434134,11739027252751249,7603648706685514,22820776487060757,1277909201498198,1496071399112776,7603373749110051,23084712214719761,2773141936177296,3168145180348573,22924277085413808,22891407329883415,7839669393603479,11739559810744765,11400424089758344,23139291622618385,1612032793264200,7269125920833627,11511949618088584,22822632181499168,3178141573257379,3502559861162164,11937254560283469,22824798108118289,1418554015001440,22894861189054544,15200267522321248,22825179656586513,15316346628532637,2534517199549717,17286706321984352,22824487758439700,15738585691499557,1408067520165141,7838368723935677,22891265456751893,7874875944135069,2534517198683330,7900438479809182,22820892502256917,2720377614820444,1267261310816995,1410922864777296,22888124489303313,2544442042116176,7019974942314640,3467207596613712,22817757489956119,1277813338595432,21463116659442077,13058472583698507,22881036237841684,21051395958562888,2534517183655084,13687984082166173,22876499812394304,7276767253739703,19689363886369884,10435655543335343,22818306931328276,3177774452143278,22933996929655900,2665749]
def b2_16 : List Nat := [16072938362434134,1408067516803985,7600563468927562,22803188772865304,1277814718923185,23092524168872008,7603373749110051,23084686444915984,10320155389493392,3168145113240141,22943742791549360,22891407329883408,1418555847130007,2921734249824336,11409583342434952,22893014558199061,12818281073360968,7269125941805795,11459173047382664,22805039995454752,3177797978288894,14907845511495860,11937254560285517,22807212980339989,15210827873823584,22894869774795898,15200267522321249,22877956214719760,15263561480464797,2534517199543573,17286706321982304,22806895572395280,15738551331761189,20161337860289813,7838368723935312,22871167807575317,1418670983233608,21427975249625501,1412434693236816,22941534056121616,3177726379587664,19651164476156084,1839182744420432,22897295595031829,13645081547172253,2552117976664839,20250161677118590,22898614546545941,1277817709063261,21463116655247773,13058472583698507,22881044827776276,1805570195777608,2534517197976748,13687984082157981,22806131068216600,7276775843674295,19759732647324765,10435655543335343,22800714749478160,3177769725161646,22942019924370525,2664658]
def b2_17 : List Nat := [16072826693284438,1408067516799889,7600563468927562,22803185698401555,1277797537212829,22864512945061960,7606483385097502,22855991742536976,10320155389493392,3168145113240141,22943725603291568,22856222957794576,1418538658872215,2921734249824336,11403285934699144,23209673865055507,12818281073360968,21432854342189795,11459173047382664,22805039995454742,3177800234993042,7304327468433588,11937254560285517,22807212980339990,7276734787918688,22859685402706333,15200267522317153,22860054782567696,15263561481206535,2534517191154963,16020051444925280,22806895572395280,15738551331757093,7266265481344275,1417219286800464,22871167807575335,1418628033560648,21431127755621127,1412434693315007,22941534056121616,3177726379583568,19651164476156084,1839182744420432,22803021058688315,7276830465869897,13640606820395783,7266810393607483,22950089635171600,3195323036311732,20955846692104373,7591828952488349,22905675592129831,7118413190296142,19651095742169492,1804058493493320,22946894187896086,13645150589139127,19800878438956125,10435655543338178,22800714749478160,3177795494817966,22942019924370525,2670802]
def b3_0 : List Nat := [22959203285518416,1418511064432803,22810688913310141,22958533270294608,1531210631381077,1412434690751769,7107931002929296,2709932269021264,1407993661149923,22811344841664616,7206340298224929,22810611550046653,22802988114629017,7233904998926745,7196441647570192,22810722994521412,1270152373773584,7206338365521992,16175114934753711,11745122514234640,23108389150687899,21437750652243258,7118524998237473,22810757509448084,13006978901229640,7839806136745232,15210784923331005,22807216270857056,16737593883900805,15200886298885392,7110717352739735,1274485443169120,16072802244952136,20164471480157054,2537119600736701,11735225647098000,22803298432885140,1272367183708605,7838119614081096,13640603345125843,2560711645758753,20164117237330065,1267260700822655,20962155130145914,20170244851567783,2587319177871504,21521902426956551,13634562964208929,19657134128126027,2543742328584967,10373508131750292,13005685562425416,10750067309052493,7116839814634607,19651095796337769,11283321800776]
def b3_1 : List Nat := [15210781635823696,7829215423005536,22810688928383056,22870533859345680,1418585107384405,22958555565032190,1412434693245015,22959126242166032,1506468705378384,12843624098344217,1407993663496346,22958700826412313,7206342084997990,11581316030843325,7205049875334416,22802991833468176,7241522736525721,2534517177637630,23719887350825369,22810611107294480,1277771666727316,12845814534144072,7591880492089753,22807214512008464,15210784924140384,22807218082219130,15206231847764869,22807647579127056,16178355154223248,7110718933220624,16072802245837664,22806895119189264,15738550710993809,20164473165444368,7874171579695549,22803296238732560,7118378477322384,22803301071622548,11576277197160893,22803295936595216,8226685306726845,13640606820506896,20161882764152114,23407486472326433,20259743499854228,1267261308665138,20196456953054330,23109969887182130,2544558183476317,2587319578529936,13479086540821246,22809984184499472,1330549721546824,19657057282433099,13908060903377662,22800711758939425,1277772423666253,12847360736788552,2542870353969741,23402860650896656,19872712296163732,19651095725446249,13274209478811720,1330]
def b3_2 : List Nat := [15210790573895843,7741254496979808,22845916258533456,22817754226787602,2720449803382864,1267261310816688,1414032421087312,22817818118634769,2544407682367568,6984790549254288,1567251122126928,22817963338056980,7751708446604183,11739723016470968,22820614677499154,22828529715092753,10478497281753160,21437750585283155,22823725752159505,22810606424139025,19978277796772255,7744346873433199,15210793514075013,22806896550145296,1277782192065382,22824870397804616,15206309194926988,22824878992026896,16020025479823504,3168145118098705,16776498445321056,22824750142977296,7751696261114269,1267261315597434,7741180639478427,22820910109949202,2544409191415952,3168145121794192,7750158664630721,22821055736218896,1295363868868680,13637497423456329,22823725752156573,23471524430513425,3178057284487313,3185745890365620,7275805183371677,22820772247338257,1330546812139592,2533898705853636,10314039995965512,22800092343977233,1277887110750612,19777591103865949,21428520159316430,22823723115781393,13645090459596983,19800878417984605,2534821585259714,23033267067073808,10707182276503696,19652023441097830,22828315197341876,1297]
def b3_3 : List Nat := [1418530064630624,23057975451222456,1410922864743698,23046456407655697,1277779187171482,13476307195297864,1541773367740496,22800162757969182,1418628344086672,3167363428155789,1839182744428633,22807214491026718,7276709018112864,22842136166334877,15200267522315110,22842462592328976,16002433295053566,2534517182852370,16020042854990688,22806895572395282,15738550878770105,7269125921174802,7750407772733880,22805125592663314,7874858742595656,2534517186100418,11576895974441400,22803330749539602,8173908727622072,1267261315646562,7266200210407837,22803023970233654,2544644824494846,2552118113003664,20162192152835198,23031719934668048,7593375064996253,13476238535261277,1329893990760520,22870460937159979,1278098827002440,7110718931484852,1276232656809245,23278435401889041,2597197602652304,3220947554791571,13485212682480839,22823856068146449,7153560693612688,19651714253752726,10705723934146704,22801023987197227,11247842552670]
def b3_4 : List Nat := [2710523152619933,7266243155915165,23594669757990208,16066778677760180,1270358649700506,10310259798017414,8139728285959440,24357430234502039,3173255797479496,15207071094111055,15259086459388769,3174018972432528,2710597457933349,2720506113740872,13634571996549300,3194034546051216,13001244278975655,1795023146468628,3226032354400400,2536762910259975,19660067524350126,430260]
def b3_5 : List Nat := [15312676834881949,2712744940066068,7275418636329114,1267261493519646,7276740078629277,23580112403098366,2640118129393808,23594674565213533,22871388803849492,19759728922316986,2720367397079471,7611130538250394,23155038090416560,24931838778818993,7606406075688228,2534513568194995,22804512336138672,7611130539746576,23163481994141876,2713169936938260,15210819283069082,22877275777389408,16614445631554401,15206231847044372,2534515380101987,15858459230387040,15210819283070224,22878959402590388,2716881506792485,2877371074270330,1267256517906586,21428608665179412,23157839781029058,3168140322967706,3132736651187476,20196456950764637,2534517362932487,20170524240153722,20172160528274706,20962529019013301,1329262705700156,1267874647923908,22881011837215450,7107867089978644,1276232656789908,2534512171458662,21433863108861122,13487128237708566,19657056831518903,2540065835758334,22873331074367668,19968626415298704,3177727730159790,22809072758202548,19652023437945949,1809339289780]
def b3_6 : List Nat := [15316408634754355,1408067516797798,23662177762705817,22802991204322584,1277788848439705,1372865963018312,7201863009608090,22943746535251216,2649962177659024,3168145148297366,7196802602796312,22943917574814992,1418530064743319,2868931923050576,22844506360053105,22845812722226450,13011797854535752,21437750618671843,23070016356810015,22810606424139039,19978398404352595,1408067579739247,15210802104009605,22806899625493778,1277790761030497,22842771821494344,15206309194929072,22842110404926736,16178355154223248,3168145122311442,16072819425706848,22842342333216016,2878676398231632,13001953781292154,1407993663496346,22870532303258905,1418637108187331,2534517176959565,1410828375697562,22940950091445520,1840720241682512,1284862145414237,23070016356783228,22844502154970386,3177748046842001,3185745890365620,22844893095826559,22844506238020882,1277847576911947,10384463280357520,1268183888087779,22969959240738064,1805570195777608,2534517214754073,13635207524056258,22806131068216607,13645210718681271,20962529691319389,2534821585288386,23437852986357008,3072173533227152,19652023498929263,3704057988939956,1311]
def b3_7 : List Nat := [15316391417144627,1408067516797798,23662177762705821,22803025564069148,1277792577185164,1372865963026504,7272231770579357,22916215813567760,2649962194436240,3168145165074582,7267171346973980,22908733202726160,1418530064743319,2868931923050576,22844506360034598,22845812684494098,10478523064139848,21437750606271059,22911686682391830,22810606424139030,19978320743136079,1408067541972079,15210802104009605,22806899625493778,1277790761030497,22842505533521992,15206309194929041,22842110404926736,16178355154223248,3168145122311442,16776507035255648,22842342333216016,1506485886767184,10310349316336762,1407993663529114,22870532303258916,1418559345791063,2534517176959560,1410828375699610,23011344605433104,1840720241682512,1267261331686493,20196456953054330,22845844832664850,2562021518508176,3185745898762385,22844893095826559,22844506238020882,1330546812139592,2533898726825156,10314039995965512,22800092343977238,1277878516621716,19862459670217821,21428520159326310,22911684046003478,13645133409269943,20962529653570653,2534821585269954,23015674881029392,3072173533227152,19652023461180527,3705595587231924,1302]
def b3_8 : List Nat := [15316340190769806,1408067516793702,24752893297459609,22802991204322576,7206338365522329,22803009013336839,7196441649381787,22810606298248464,7118381155648796,1267261307144596,7195874436875536,22803180086459664,1418512876485527,2921734249824336,11409583342621320,23068936385088799,11463777239569032,2534517241043719,22811633821188744,22805041086506256,1277773027695325,13006884413128776,11937254560269016,22807212980339999,15210784924140384,22806908844573818,15206309194924897,22806926024449296,17919981572620432,7110718933423376,16072802245837664,22806895119189264,15738550710993809,20161337839318288,1505180237996112,22870532303258929,1418791274025047,2534517176959565,1410845555327130,22800209012763920,1277942396557466,19651164928901192,1839182744420432,23074775179476273,7118380540922001,23389907705909652,20161263986836607,23389876804275472,19661738792533159,2587319569994845,13637416215151370,22809984180305168,1330549759295560,19657134587650123,21437518212299527,22800711758939423,1277772423529037,13058466952544328,2542870353969741,22800973198357776,19872712296163732,19651095725444201,1804101443166280,1329]
def b3_9 : List Nat := [1418512884773734,1408067514976336,7205049875350849,22838176239111440,1383324782313544,13479133246705742,7236970080666009,22802987001087256,3177800299491478,3273749770584244,7591880492089753,22807212980339992,15210802104013664,22842093216662650,15200267522315105,22842771830048016,15263561481188094,2534517186960658,16178372567139168,22806895572395282,15738550710997905,20161337847706898,2877371076612176,22871167769826578,1418585083887688,21428963092103934,1412434693300419,24911858893096208,1524060891418704,19651164475928756,1839182744420432,22844519036898612,2544430113897223,2552117963509904,20162192152761470,22844545259908368,19661626993360039,21463116665836637,1267874650441803,22964075916064020,7118376019533896,19651095763374484,1805613271654472,23073819048838425,3178038494009491,3220947441545396,13485212682527943,23070146949592351,7153560693612688,19651714350213526,3070790679953552,22801023987197236,11442675992786]
def b3_10 : List Nat := [1418512884773734,1408067514984528,7275418636313921,22845812709813520,1383324799090760,13479167640004686,23245860870062493,22803021360825628,3177834659229846,3273749770592436,7591880492089757,22807212980339996,15210802104013664,22842093216662650,15200267522315105,22842505542012176,15263561481188094,2534517186960658,16178372567139168,22806895572395282,15738550878770105,20161337847706898,1505180237992016,23152642142557458,1418679573168200,21428035379167998,1412391743604823,24929451079140624,1576837449551952,19651164492712116,1839182744420432,22809317480744233,13645098734733385,2534517187889927,20232260102427770,22844545259908370,19661626993360039,13476238431867997,1329893990760520,22870460937159977,1277987157852744,7110718931484852,1276232656807196,23011460255003924,2597240552325264,3220947546402963,13485212682478791,22911817275192598,7153560693612688,19651714249558422,3070790679953552,22801023987197225,11236517929170]
def b3_11 : List Nat := [16072818091922003,1408067516797841,7600563468927562,22803185698401554,1277788947278237,22846860629475400,7606483385095446,22838399552298256,10320155389493392,3168145121628749,22943725603291568,22838630771750160,1418530064743319,2868931923050576,22838206863553822,22916353227332882,13011797854535752,21437750606082787,22911686682391830,22810606424139030,19978320725473695,1408067541972079,15210802104009605,22806896550145298,1277790761030497,22842462583849032,15206309194929036,22842110404926736,16020025479823504,3168145122293010,18676463581037408,22842342333216016,1418524955043920,13001953865008250,1407993663496346,22870532303258902,1418560855740863,2534517176959565,1410785425813658,22941903574377744,1840720241682512,1267261331686493,20196456953053597,22803024007982358,2544464347806471,2552118045894800,20162192152802430,22943759004445968,7593383654930845,21463116681149533,1267874650435659,22911376667342100,1277809780367764,19774498739995741,21428520159326310,22911684046003478,13645133409269943,19800878438956125,2534821585269954,22945306136851728,3072173533227152,19652023461180518,3705561227493556,1302]
def b3_12 : List Nat := [16072938362434134,1408067537775505,7600563468937802,22908737383712032,7611099883570499,23084690173690631,7609670250856883,23084673035767062,10320292828446864,3168145180349005,23207625582248368,22891407329883424,1418555847130007,2921734270795856,11400355336764040,22911282803295510,11463699930329736,20166216988777223,11428601461781128,22910593111721248,3178064266261246,14907845536661684,11937254560316237,22895173910562069,1277816526646112,22895239162953800,15206309194935180,22894886975642901,15228420059550560,2534517199539477,16020068624804704,22894856502617365,15738594281434149,13001953795372309,1407993663500442,24471421233300771,1418550726666320,20161338236109946,1412434693236816,23486891823498531,3177889588344912,19651164539070644,1839182744430672,22905647955854613,1277933476452427,20196462105347194,13058472583698505,23145056467461411,1805578785712200,2534517197976676,23486831708945159,23210751347238199,13645279840811191,19695273778887773,20161882764127509,23495447402548519,3195520604807348,22898615083333813,20170244851543317,23209188927517973,3072216482900112,19652023456986214,3705690076522676,1301]
def b3_13 : List Nat := [1418512884861841,1513672171212880,7603373749080496,22838378660424976,25009630736433224,13479330808657170,7663752491598256,22803184569582866,3177745682164298,7198722812117172,8137289929098520,22807212980339986,7276726197982048,22842093216661917,15200267522315105,22842462592328976,15263561481188094,2534517186960658,16020042854990688,22806895572395282,15738551331755045,7266265477149970,1417219286798416,22871167769826598,1418628033560648,21431127755621118,1412434693290431,23047087172388112,3177726379583568,19651164476156084,1839182744420432,22803021058688303,7276830465869897,13482199836584702,7266810393605423,23196380239793446,3195323036311732,20955846692104373,7591828952486301,22905675592129830,10390556983459912,7110718991553102,1276232656790808,22905907117765908,2597240552325264,3220947571568787,13485212682470599,22911816998368534,7153560693612688,19651714232781206,3070713370542224,22801023987197231,11202158182610]
def b3_14 : List Nat := [1418538658872215,2921734249824336,11403285934699144,23842992604597523,10531296887586888,21432854564487766,11459173047382664,22805039995454742,3177834611500429,7304327468433588,11937254560293601,22807212980339990,7276734787918688,22859685402706333,15200267522317153,22860054782567696,15263561481206535,2534517191154963,16020051444925280,22806895572395280,15738550878772153,7266265481344275,1417219286800464,24172988933133643,1419134839701576,21428035379168007,1412391743619159,23011902800299280,1576837449541712,19651164492712116,1839182744420432,22803021058688304,7277213930113097,13640606820395783,7266810393625904,23020458379349264,3195323036311732,20955846708881589,7591828952488349,22800094839588144,1278045145407563,10278858607706256,1268183888093770,23021816675869968,1805570195777608,2587319555273828,21516816260588298,22911688115764508,7153616739839077,19651714199226774,3070713370542224,22801023987197212,11236517929170]
def b4_0 : List Nat := [7196527589799259,7233902074806681,3178114306060432,2868853030615226,21433630868636794,2718948722582279,16607645731062624,15858454381665031,2716879882134368,21428605754331299,3132732721124644,20161891352983625,19660703183250554,1277807409905739,2534151266541640,3220919487434899,2536762910259975,19660067524350126,430260]
def b4_1 : List Nat := [7266896333976923,23647446013986078,3178114322837648,2868853030615226,21432393918006394,2718949779546887,16062287963685728,15858454381665031,2716880049906528,21428605754331299,3132732721124644,2552107177756744,19660703185228922,23156350838265928,1795023146467400,3226032354400400,2536762910259975,19660067524350126,430260]
def b4_2 : List Nat := [15312680603125094,1410888502510864,7205049875505232,13637459185795481,2536810690173337,23715555908044944,7110718933992732,1383323368833433,7591880490272846,1408067516021655,20172611669794064,23074622923144314,13640606884959426,24499457224385823,22870460637676831,19976886173506275,15207388609152287,15209496433067280,13640605014459233,2540727701281632,16178355386384528,22807319348552084,16069087864177553,15738550630518032,20161375689232464,1531210631381077,1412434690751682,7107931002929296,2709932550039632,1407993661149923,19651365502642256,2544539446818920,20232260102115472,23073247726444948,1294073948423295,23073591514095689,2534516549938269,7113900978117826,21526510067792276,1320061449158728,20958955464834244,2536745730446503,1267258343725645,2538337362667664,3070790677595229,19871277777086868,1795026137007391,210025]
def b4_3 : List Nat := [2710524955145062,7206509092327833,7206372723444858,1372862241980488,7233904961178010,7196441647569662,22802992155898006,3178745110849945,7196802602803380,2710521310812591,15207075900228485,15228411473233018,22877954380021832,15259850218402736,15200886298713364,22807216501859223,3174020645847941,16072836604690612,20161971809198974,2710601617184922,22870460635337434,21437745789923482,2720504189795660,24437093359210898,19652001468180634,13643805735667890,20161882764239623,22844506374441105,3176443242861690,20250161676800180,19660072458468519,1267286757497978,12853465789382800,22870465788290324,7107862392356936,1276232657021332,2534512171458662,21433863108861122,13487265676662047,3220945217364148,13904411551593671,2534821584221351,19651714282729878,7073558199365776,23064902850085266,19660072206658653,3695909942961424,431209]
def b4_4 : List Nat := [2710524955145062,7276877836505501,23637478268005498,1372862258757704,13479165366692253,7266810393656062,22803026515636374,3178753700784541,7267171346981044,2710521310812591,15207075900228485,15228411473233018,22877688092049480,15259850218402705,15200886298713364,22807216501859223,3174020645847941,16776524214239412,20161971809198974,2710601617184922,23151935612047946,21437745789923482,2720504189795647,22871388801257874,19652001468180634,1294073948422322,23632966309896265,2552117323923600,20170494718497918,20250161676801343,19660072403942567,1320035641607290,1267874647923908,23162623648932426,1267261390341412,22873313885962420,19862454521751624,2596514493136998,21438471807168659,3220945219746558,13904411551593671,2534821584221351,19651714215621014,7073558199365776,22871388803596690,19660072206658653,3695909942961424,431380]
def b4_5 : List Nat := [1418512876385126,1408067514976336,7205049875334500,22802991833468176,7241522736525721,2534517177637630,23715555909861785,22810611107292432,1277771666727316,1372865964834888,7591880492089753,22807212980339984,15210784924140384,22806908844573818,15206231847764833,22806926024449296,16178355154223248,7110718933220624,16072802245837664,22806895119189264,15738550710993809,20161337839318288,1505180237996112,22870532265510186,1418731144482903,2534517176959565,1410845555566746,22800209012763920,1277942396539034,19651164924706888,1839182744420432,23074715049934122,2562133187657872,7110719042744465,20259966860952698,22809317480744208,20963654287640649,19660072269993127,21428520159345786,23263450457480479,21526379301216660,1267261308812586,21463111536509694,23069940480734506,2544539510586134,23983214486126996,2533893570331213,22804535648087316,3072173533227152,19653947690415215,23266572724896148,22870465018217744,11356323661926]
def b4_6 : List Nat := [7621129221231505,2537013226780744,7269122294016586,15200973532967092,13483723712039776,15207392128303971,15736529001054621,2709815772387482,2710743486545090,2552107177756850,3194031473677434,12842914604575911,7107863369630996,21428545926672456,13477189681736446,3062279025492758,22879441500086668,3695907066144948]
def b4_7 : List Nat := [1418530064743319,2868931923050576,22838206863553822,22916353227332882,10478523064139848,21437750606271059,22911686682391830,22810606424139030,19978320742250911,1408067541972079,15210802104009605,22806896550145298,1277790761030497,22842462583849032,15206309194929036,22842110404926736,16020025479823504,3168145122293010,16776507035255648,22842342333216016,1418524955043920,10310349400212602,1407993663647898,22870532303258969,1418559345791063,2534517176959560,1410785425813658,23011344605433104,1840720241682512,1267261331686493,7266200210407837,22803024007982374,2544464347806471,2552118045894800,20162192152802430,23014127748623632,7593383654930845,13634568121580637,1329893990760520,22870460937159958,1277823949095496,7110718931484852,1276232656807196,22905907117765908,2597240552325264,3220947466729619,13643542394614983,22915493491059990,7153560693612688,19651714249558422,3070713370542224,22801023987197206,11184978321618]
def b4_8 : List Nat := [15210785076838480,7269125925307666,15228394294248288,22806895119189266,13486768056210316,22842110396531454,15200886299595619,22842479772202256,16776489479807156,22842342324948242,1410922864743294,23187193208145170,1278440612450458,13476307446956104,1540983093764176,22800162757969193,1418628344086672,3167363428155789,1416970178715737,23240175803122960,1295363868868680,13479167681947721,23245860870062493,23190049453802790,3177919845533841,3185745890365620,7275805183369629,23190208154270994,1330546812121160,2533898806516932,10314039995965512,22800092343977257,1277878516621716,19774498739995741,21428520159338598,23245858271436054,13486855274477751,19798000810849373,2534821585269526,23015674881029392,3072173533227152,19652023540872294,3705595587231924,1308]
def b5_0 : List Nat := [7198718021653350,7196493187176857,1372810683917697,15224666256101807,15858454381665022,16062288164070240,21428606136013694,1267966071329527,2552107177971866,1276526106760314,2587292986587209,1277144581272770,23152557100101707,7108738416037960,19660067073422623,876477630868]
def b5_1 : List Nat := [1274071314268314,16168459563430832,3174016908723077,2710597457933201,2715721520173128,13634571996549300,7205052964178064,19660703183249817,1277807372157003,1270108030910873,13486077667213414,13477187223869849,3062279025492758,24709028848705932,3695907066136756]
def b5_2 : List Nat := [1274071314268314,16168459563430801,3174016925500293,2710597457933241,2715721520173128,1284848803434676,20170489880412935,19660703185228189,24686871024130120,7107861940070472,21428545926672456,13477189681736446,3062279025492758,22879441500086668,3695907066144948]
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15
namespace Raw

def movable (places : List Nat) (top : Nat) (dst : List Nat) (w : Nat) : Bool :=
  let v := selectWord places w
  v==0 || v==top || dst.contains v

lemma selectLower {srcFull srcGoal dstFull dstGoal k : Nat} {src dst : List Nat}
    (places : List Nat) (geometry : 2^places.length-1 = dstFull)
    (targetEq : selectWord places srcGoal = dstGoal)
    (proper : dstGoal≠0 ∧ dstGoal≠dstFull)
    (covers : src.all (movable places dstFull dst) = true)
    (no : NoBuild dstFull dstGoal k dst) : NoBuild srcFull srcGoal k src := by
  let u := selectSlice places
  have tt : u.top = dstFull := geometry
  have gg : clipped u srcGoal = dstGoal := targetEq
  have nonconstant : ¬constantOn u srcGoal := by
    unfold constantOn
    rw [gg,tt]
    exact fun h => h.elim proper.1 proper.2
  apply liftNoBuild (u:=u) nonconstant (by simpa only [tt,gg] using no) (Nat.le_refl k)
  intro w hw
  have cv := List.all_eq_true.mp covers w (List.mem_toFinset.mp hw)
  simp only [movable,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at cv
  unfold coveredBy constantOn
  rw [tt]
  change (selectWord places w = 0 ∨ selectWord places w = dstFull) ∨ selectWord places w ∈ dst.toFinset
  simpa using cv

def picked (goal : Nat) (xs : List Nat) (ps : List (Nat × Nat)) (v : Nat) : Bool :=
  ps.any fun (p,n) => rawSep goal p n && xs.all (fun w => w==v || !(rawSep w p n))

lemma startNeeded {full goal k : Nat} {xs : List Nat} (ps : List (Nat × Nat))
    (all : xs.all (picked goal xs ps) = true)
    {s : Finset Nat} (subset : s⊆xs.toFinset) (h : live (pairOn full) emptyOn goal k s) : s=xs.toFinset := by
  apply Finset.Subset.antisymm subset
  intro v hv
  have act := List.all_eq_true.mp all v (List.mem_toFinset.mp hv)
  obtain ⟨⟨p,n⟩,_,both⟩ := List.any_eq_true.mp act
  simp only [Bool.and_eq_true] at both
  obtain ⟨w,hw,sp⟩ := someSeparator both.1 h
  have same := List.all_eq_true.mp both.2 w (List.mem_toFinset.mp (subset hw))
  have eq : w=v := by simpa [sp] using same
  exact eq ▸ hw

lemma noFullBuild (h : Closed whole target 14 n0_0) (ps : List (Nat × Nat))
    (required : n0_0.all (picked target n0_0 ps) = true) : NoBuild whole target 14 n0_0 := by
  intro can
  obtain ⟨s,hS,run⟩ := compress can
  have eq := startNeeded ps required hS run
  exact h (by decide +kernel) (eq ▸ run)

end Raw
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def sample0 : List Nat := [1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,5,7,8,0,5,7,8,0,5,7,8,0,5,7,8,0,5,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
def sample1 : List Nat := [2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,9,9,9,9,9,9,9,9,9,12,12,12,12,12,12,12,12,12,12,0,1,7,8,10,11,13,14,15,0,1,7,8,10,11,13,14,15,0,1,7,8,10,11,13,14,15,0,1,7,8,10,11,13,14,15,0,1,7,8,10,11,13,14,15,0,1,7,8,10,11,13,14,15,0,1,7,8,10,11,13,14,15,15]
def sample2 : List Nat := [0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,9,9,9,9,9,9,9,9,12,12,12,12,12,12,12,12,1,7,8,10,11,13,14,15,1,7,8,10,11,13,14,15,1,7,8,10,11,13,14,15,1,7,8,10,11,13,14,15,1,7,8,10,11,13,14,15,1,7,8,10,11,13,14,15,1,7,8,10,11,13,14,15,1,7,8,10,11,13,14,15]
def sample3 : List Nat := [0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,5,5,5,5,5,5,5,5,7,7,7,7,7,7,7,7,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,12,12,12,12,12,12,12,12,1,4,6,8,11,13,14,15,1,4,6,8,11,13,14,15,1,4,6,8,11,13,14,15,1,4,6,8,11,13,14,15,1,4,6,8,11,13,14,15,1,4,6,8,11,13,14,15,1,4,6,8,11,13,14,15,1,4,6,8,11,13,14,15]
def sample4 : List Nat := [0,0,0,0,0,0,0,2,2,2,2,2,2,2,3,3,3,3,3,3,3,4,4,4,4,4,4,4,5,5,5,5,5,5,5,7,7,7,7,7,7,7,9,9,9,9,9,9,9,10,10,10,10,10,10,10,12,12,12,12,12,12,12,12,1,6,8,11,13,14,15,1,6,8,11,13,14,15,1,6,8,11,13,14,15,1,6,8,11,13,14,15,1,6,8,11,13,14,15,1,6,8,11,13,14,15,1,6,8,11,13,14,15,1,6,8,11,13,14,15,1,6,8,11,13,14,15,15]
def grid0 : List Nat := [3,21,33,2,20,32,4,22,34]
def grid1 : List Nat := [5,0,4,2,23,18,22,20,17,12,16,14,11,6,10,8]
def grid2 : List Nat := [5,3,2,4,23,21,20,22,35,33,32,34,11,9,8,10]
def grid3 : List Nat := [15,21,33,12,18,30,16,22,34]
def grid4 : List Nat := [17,5,11,16,4,10,12,0,6]
def grid5 : List Nat := [17,15,12,16,23,21,18,22,35,33,30,34,11,9,6,10]
def grid6 : List Nat := [21,22,18,20,3,4,0,2,15,16,12,14,33,34,30,32]
def grid7 : List Nat := [21,22,18,23,3,4,0,5,15,16,12,17,33,34,30,35]
def grid8 : List Nat := [21,22,20,18,15,16,14,12,3,4,2,0,33,34,32,30]
def grid9 : List Nat := [21,22,23,18,15,16,17,12,3,4,5,0,33,34,35,30]
def grid10 : List Nat := [23,22,18,20,5,4,0,2,17,16,12,14,11,10,6,8]
def grid11 : List Nat := [23,22,20,21,5,4,2,3,17,16,14,15,11,10,8,9]
def grid12 : List Nat := [30,32,33,31,18,20,21,19,0,2,3,1,12,14,15,13]
def grid13 : List Nat := [30,33,31,18,21,19,12,15,13]
def grid14 : List Nat := [30,35,33,31,18,23,21,19,6,11,9,7,12,17,15,13]
def grid15 : List Nat := [32,30,33,31,20,18,21,19,14,12,15,13,2,0,3,1]
def grid16 : List Nat := [32,33,31,20,21,19,2,3,1]
def grid17 : List Nat := [35,23,5,33,21,3,31,19,1]
def grid18 : List Nat := [35,30,33,31,23,18,21,19,17,12,15,13,5,0,3,1]
def grid19 : List Nat := [35,30,33,31,23,18,21,19,17,12,15,13,11,6,9,7]
def grid20 : List Nat := [35,33,31,23,21,19,11,9,7]
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def TagEvidence := ∀ t∈catalogue,TagValid target t
lemma cond6 (_ : TagEvidence) : ∀ s∈l6,Closed whole target 8 s := by simp [l6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v5_0 (v : TagEvidence) : Closed whole target 9 n5_0 :=
  closeNode v (cond6 v) (by decide +kernel) b5_0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v5_1 (v : TagEvidence) : Closed whole target 9 n5_1 :=
  closeNode v (cond6 v) (by decide +kernel) b5_1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v5_2 (v : TagEvidence) : Closed whole target 9 n5_2 :=
  closeNode v (cond6 v) (by decide +kernel) b5_2 (by decide +kernel)
lemma cond5 (v : TagEvidence) : ∀ s∈l5, Closed whole target 9 s := by
  intro s h
  simp only [l5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact v5_0 v
  · exact v5_1 v
  · exact v5_2 v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4_0 (v : TagEvidence) : Closed whole target 10 n4_0 :=
  closeNode v (cond5 v) (by decide +kernel) b4_0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4_1 (v : TagEvidence) : Closed whole target 10 n4_1 :=
  closeNode v (cond5 v) (by decide +kernel) b4_1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4_2 (v : TagEvidence) : Closed whole target 10 n4_2 :=
  closeNode v (cond5 v) (by decide +kernel) b4_2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4_3 (v : TagEvidence) : Closed whole target 10 n4_3 :=
  closeNode v (cond5 v) (by decide +kernel) b4_3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4_4 (v : TagEvidence) : Closed whole target 10 n4_4 :=
  closeNode v (cond5 v) (by decide +kernel) b4_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4_5 (v : TagEvidence) : Closed whole target 10 n4_5 :=
  closeNode v (cond5 v) (by decide +kernel) b4_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4_6 (v : TagEvidence) : Closed whole target 10 n4_6 :=
  closeNode v (cond5 v) (by decide +kernel) b4_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4_7 (v : TagEvidence) : Closed whole target 10 n4_7 :=
  closeNode v (cond5 v) (by decide +kernel) b4_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4_8 (v : TagEvidence) : Closed whole target 10 n4_8 :=
  closeNode v (cond5 v) (by decide +kernel) b4_8 (by decide +kernel)
lemma cond4 (v : TagEvidence) : ∀ s∈l4, Closed whole target 10 s := by
  intro s h
  simp only [l4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact v4_0 v
  · exact v4_1 v
  · exact v4_2 v
  · exact v4_3 v
  · exact v4_4 v
  · exact v4_5 v
  · exact v4_6 v
  · exact v4_7 v
  · exact v4_8 v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_0 (v : TagEvidence) : Closed whole target 11 n3_0 :=
  closeNode v (cond4 v) (by decide +kernel) b3_0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_1 (v : TagEvidence) : Closed whole target 11 n3_1 :=
  closeNode v (cond4 v) (by decide +kernel) b3_1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_2 (v : TagEvidence) : Closed whole target 11 n3_2 :=
  closeNode v (cond4 v) (by decide +kernel) b3_2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_3 (v : TagEvidence) : Closed whole target 11 n3_3 :=
  closeNode v (cond4 v) (by decide +kernel) b3_3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_4 (v : TagEvidence) : Closed whole target 11 n3_4 :=
  closeNode v (cond4 v) (by decide +kernel) b3_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_5 (v : TagEvidence) : Closed whole target 11 n3_5 :=
  closeNode v (cond4 v) (by decide +kernel) b3_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_6 (v : TagEvidence) : Closed whole target 11 n3_6 :=
  closeNode v (cond4 v) (by decide +kernel) b3_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_7 (v : TagEvidence) : Closed whole target 11 n3_7 :=
  closeNode v (cond4 v) (by decide +kernel) b3_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_8 (v : TagEvidence) : Closed whole target 11 n3_8 :=
  closeNode v (cond4 v) (by decide +kernel) b3_8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_9 (v : TagEvidence) : Closed whole target 11 n3_9 :=
  closeNode v (cond4 v) (by decide +kernel) b3_9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_10 (v : TagEvidence) : Closed whole target 11 n3_10 :=
  closeNode v (cond4 v) (by decide +kernel) b3_10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_11 (v : TagEvidence) : Closed whole target 11 n3_11 :=
  closeNode v (cond4 v) (by decide +kernel) b3_11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_12 (v : TagEvidence) : Closed whole target 11 n3_12 :=
  closeNode v (cond4 v) (by decide +kernel) b3_12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_13 (v : TagEvidence) : Closed whole target 11 n3_13 :=
  closeNode v (cond4 v) (by decide +kernel) b3_13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3_14 (v : TagEvidence) : Closed whole target 11 n3_14 :=
  closeNode v (cond4 v) (by decide +kernel) b3_14 (by decide +kernel)
lemma cond3 (v : TagEvidence) : ∀ s∈l3, Closed whole target 11 s := by
  intro s h
  simp only [l3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact v3_0 v
  · exact v3_1 v
  · exact v3_2 v
  · exact v3_3 v
  · exact v3_4 v
  · exact v3_5 v
  · exact v3_6 v
  · exact v3_7 v
  · exact v3_8 v
  · exact v3_9 v
  · exact v3_10 v
  · exact v3_11 v
  · exact v3_12 v
  · exact v3_13 v
  · exact v3_14 v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_0 (v : TagEvidence) : Closed whole target 12 n2_0 :=
  closeNode v (cond3 v) (by decide +kernel) b2_0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_1 (v : TagEvidence) : Closed whole target 12 n2_1 :=
  closeNode v (cond3 v) (by decide +kernel) b2_1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_2 (v : TagEvidence) : Closed whole target 12 n2_2 :=
  closeNode v (cond3 v) (by decide +kernel) b2_2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_3 (v : TagEvidence) : Closed whole target 12 n2_3 :=
  closeNode v (cond3 v) (by decide +kernel) b2_3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_4 (v : TagEvidence) : Closed whole target 12 n2_4 :=
  closeNode v (cond3 v) (by decide +kernel) b2_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_5 (v : TagEvidence) : Closed whole target 12 n2_5 :=
  closeNode v (cond3 v) (by decide +kernel) b2_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_6 (v : TagEvidence) : Closed whole target 12 n2_6 :=
  closeNode v (cond3 v) (by decide +kernel) b2_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_7 (v : TagEvidence) : Closed whole target 12 n2_7 :=
  closeNode v (cond3 v) (by decide +kernel) b2_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_8 (v : TagEvidence) : Closed whole target 12 n2_8 :=
  closeNode v (cond3 v) (by decide +kernel) b2_8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_9 (v : TagEvidence) : Closed whole target 12 n2_9 :=
  closeNode v (cond3 v) (by decide +kernel) b2_9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_10 (v : TagEvidence) : Closed whole target 12 n2_10 :=
  closeNode v (cond3 v) (by decide +kernel) b2_10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_11 (v : TagEvidence) : Closed whole target 12 n2_11 :=
  closeNode v (cond3 v) (by decide +kernel) b2_11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_12 (v : TagEvidence) : Closed whole target 12 n2_12 :=
  closeNode v (cond3 v) (by decide +kernel) b2_12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_13 (v : TagEvidence) : Closed whole target 12 n2_13 :=
  closeNode v (cond3 v) (by decide +kernel) b2_13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_14 (v : TagEvidence) : Closed whole target 12 n2_14 :=
  closeNode v (cond3 v) (by decide +kernel) b2_14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_15 (v : TagEvidence) : Closed whole target 12 n2_15 :=
  closeNode v (cond3 v) (by decide +kernel) b2_15 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_16 (v : TagEvidence) : Closed whole target 12 n2_16 :=
  closeNode v (cond3 v) (by decide +kernel) b2_16 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v2_17 (v : TagEvidence) : Closed whole target 12 n2_17 :=
  closeNode v (cond3 v) (by decide +kernel) b2_17 (by decide +kernel)
lemma cond2 (v : TagEvidence) : ∀ s∈l2, Closed whole target 12 s := by
  intro s h
  simp only [l2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact v2_0 v
  · exact v2_1 v
  · exact v2_2 v
  · exact v2_3 v
  · exact v2_4 v
  · exact v2_5 v
  · exact v2_6 v
  · exact v2_7 v
  · exact v2_8 v
  · exact v2_9 v
  · exact v2_10 v
  · exact v2_11 v
  · exact v2_12 v
  · exact v2_13 v
  · exact v2_14 v
  · exact v2_15 v
  · exact v2_16 v
  · exact v2_17 v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_0 (v : TagEvidence) : Closed whole target 13 n1_0 :=
  closeNode v (cond2 v) (by decide +kernel) b1_0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_1 (v : TagEvidence) : Closed whole target 13 n1_1 :=
  closeNode v (cond2 v) (by decide +kernel) b1_1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_2 (v : TagEvidence) : Closed whole target 13 n1_2 :=
  closeNode v (cond2 v) (by decide +kernel) b1_2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_3 (v : TagEvidence) : Closed whole target 13 n1_3 :=
  closeNode v (cond2 v) (by decide +kernel) b1_3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_4 (v : TagEvidence) : Closed whole target 13 n1_4 :=
  closeNode v (cond2 v) (by decide +kernel) b1_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_5 (v : TagEvidence) : Closed whole target 13 n1_5 :=
  closeNode v (cond2 v) (by decide +kernel) b1_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_6 (v : TagEvidence) : Closed whole target 13 n1_6 :=
  closeNode v (cond2 v) (by decide +kernel) b1_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_7 (v : TagEvidence) : Closed whole target 13 n1_7 :=
  closeNode v (cond2 v) (by decide +kernel) b1_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_8 (v : TagEvidence) : Closed whole target 13 n1_8 :=
  closeNode v (cond2 v) (by decide +kernel) b1_8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_9 (v : TagEvidence) : Closed whole target 13 n1_9 :=
  closeNode v (cond2 v) (by decide +kernel) b1_9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v1_10 (v : TagEvidence) : Closed whole target 13 n1_10 :=
  closeNode v (cond2 v) (by decide +kernel) b1_10 (by decide +kernel)
lemma cond1 (v : TagEvidence) : ∀ s∈l1, Closed whole target 13 s := by
  intro s h
  simp only [l1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact v1_0 v
  · exact v1_1 v
  · exact v1_2 v
  · exact v1_3 v
  · exact v1_4 v
  · exact v1_5 v
  · exact v1_6 v
  · exact v1_7 v
  · exact v1_8 v
  · exact v1_9 v
  · exact v1_10 v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v0_0 (v : TagEvidence) : Closed whole target 14 n0_0 :=
  closeNode v (cond1 v) (by decide +kernel) b0_0 (by decide +kernel)
lemma cond0 (v : TagEvidence) : ∀ s∈l0, Closed whole target 14 s := by
  intro s h
  simp only [l0,List.mem_cons,List.not_mem_nil,or_false] at h
  exact h ▸ v0_0 v
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def allPoints : List Nat := [66,69,0,78,10,11,79,80,64,82,83,1,2,70,85,86,17,65,3,73,19,9,89,21,4,23,24,25,26,27,71,5,91,29,92,93]
def neededPoints : List (Nat × Nat) := [(2,8),(11,17),(12,0),(18,0),(24,0),(12,13),(31,30),(2,0),(21,19),(4,0),(5,0),(31,1)]
theorem globalBudget (root : Raw.Closed Raw.whole Raw.target 14 Raw.n0_0) : ¬ build bopP uopP M60 14 inputCodes.toFinset :=
  Raw.selectLower allPoints (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Raw.noFullBuild root neededPoints (by decide +kernel))
theorem exactLower (root : Raw.Closed Raw.whole Raw.target 14 Raw.n0_0) (C : Circuit) (hF : Monotone2 C) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (11806251060 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have gatesOk : ∀ g ∈ C.gates, okGateN g := by
    intro g hg
    have hop := (hF g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with ha | ho
    · exact ⟨by simp [ha], (hF g hg).2, by simp [ha]⟩
    · exact ⟨by simp [ho], (hF g hg).2, by simp [ho]⟩
  have hinv : ∀ i, inAvail inputCodes.toFinset (beh sampleInputs i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp codesCover i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond inputWidth (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates sampleInputs) C.output = M60 := by
    rw [← sampleTarget, beh, stepAll_eq, List.map_map]
    congr 1; unfold sampleInputs; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates gatesOk 12 sampleInputs inputCodes.toFinset inputWidth sampleCount hinv C.output hfin) hs
  exact globalBudget root hb
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

structure Smaller where
  positions : List Nat
  top : Nat
  cap : Nat
  allowed : List Nat

def smallerValid (t : Smaller) : Prop :=
  t.top=2^t.positions.length-1 ∧
  selectWord t.positions M60≠0 ∧ selectWord t.positions M60≠t.top ∧
  NoBuild t.top (selectWord t.positions M60) t.cap t.allowed

def deadSmall (t : Smaller) (w : Nat) : Bool :=
  let v := selectWord t.positions w
  v==0 || v==t.top

def smallPass (k : Nat) (s : List Nat) (t : Smaller) :=
  Nat.ble k (t.cap + (s.filter (deadSmall t)).length) &&
    s.all (Raw.movable t.positions t.top t.allowed)

lemma smallPass_sound {k : Nat} {s : List Nat} {t : Smaller} (nd : s.Nodup)
    (valid : smallerValid t) (ok : smallPass k s t=true) :
    ¬live bopP uopP M60 k s.toFinset := by
  intro h
  obtain ⟨same,lo,hi,lw⟩ := valid
  have hsrc : live (pairOn M2) emptyOn M60 k s.toFinset := h
  let u := selectSlice t.positions
  have tt : u.top=t.top := same.symm
  have cut : ¬constantOn u M60 := by
    unfold constantOn
    rw [tt]
    exact fun hh => hh.elim lo hi
  simp only [smallPass,Bool.and_eq_true,Nat.ble_eq] at ok
  have cover : ∀v∈s.toFinset,coveredBy u v t.allowed.toFinset := by
    intro v hv
    have cv := List.all_eq_true.mp ok.2 v (List.mem_toFinset.mp hv)
    simp only [Raw.movable,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at cv
    unfold coveredBy constantOn
    rw [tt]
    simpa only [clipped,u,selectSlice,List.mem_toFinset] using cv
  have card : deadCount u s.toFinset=(s.filter (deadSmall t)).length := by
    have eq : s.toFinset.filter (constantOn u)=(s.filter (deadSmall t)).toFinset := by
      ext v; rw [Finset.mem_filter]; simp only [List.mem_toFinset,List.mem_filter,constantOn,tt,
        clipped,u,selectSlice,deadSmall,Bool.or_eq_true,beq_iff_eq,← same]
    rw [deadCount,eq,List.toFinset_card_of_nodup (nd.filter _)]
  have result := projectLive cut hsrc t.allowed.toFinset cover
  rw [card,tt] at result
  exact lw (build_mono result (Nat.sub_le_of_le_add ok.1))

def guided (k : Nat) (tags : List Smaller) (p : List Nat × Nat) : Bool :=
  if p.2=0 then !(nopt k p.1) else
    match tags[p.2-1]? with
    | some t => smallPass k p.1 t
    | none => false

lemma guided_sound {k : Nat} {s : List Nat} {h : Nat} {tags : List Smaller}
    (all : ∀t∈tags,smallerValid t) (nd:s.Nodup) (ok : guided k tags (s,h)=true) :
    ¬live bopP uopP M60 k s.toFinset := by
  unfold guided at ok
  split at ok
  · intro run
    rw [nopt_complete k s nd run] at ok
    exact Bool.noConfusion ok
  · split at ok
    next t he => exact smallPass_sound nd (all _ (List.mem_of_getElem? he)) ok
    next => contradiction

lemma zipCovers {α β : Type} {a:α} : ∀ (xs : List α) (ys : List β), xs.length ≤ ys.length →
    a∈xs → ∃ b,(a,b)∈xs.zip ys := by
  intro xs; induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys h ha
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      rcases List.mem_cons.mp ha with rfl|mem
      · exact ⟨y,by simp⟩
      · obtain ⟨b,hb⟩ := ih ys h mem
        exact ⟨b,by simp [hb]⟩

lemma fromGuided {r : Nat} {av : List Nat} {tags : List Smaller}
    (all : ∀t∈tags,smallerValid t) (hs : List Nat) (nd : av.Nodup) (ng : M60∉av)
    (lengths : (proofChildren r av).length≤hs.length)
    (clear : ((proofChildren r av).zip hs).all (guided (r+1) tags)=true) :
    ¬build bopP uopP M60 (r+2) av.toFinset := by
  apply fromInputs nd
  intro s mem sn run
  have sub := List.mem_sublists.mp (List.mem_filter.mp mem).1
  have ns : s≠[M60] := by intro eq; exact ng (sub.subset (eq ▸ List.mem_cons_self))
  obtain ⟨c,hc,nc,cl⟩ := step_kidsL sn run ns
  have next : c∈proofChildren r av := List.mem_flatMap.mpr ⟨s,mem,hc⟩
  obtain ⟨v,hv⟩ := zipCovers _ _ lengths next
  exact guided_sound all nc (List.all_eq_true.mp clear _ hv) cl

lemma directInput {av : List Nat} {k : Nat} (nd : av.Nodup)
    (clear : (allInputs k av).all (fun s => !(nopt k s))=true) : ¬build bopP uopP M60 k av.toFinset := by
  apply fromInputs nd
  intro s hs sn run
  have nope := List.all_eq_true.mp clear s hs
  rw [nopt_complete _ _ sn run] at nope
  exact Bool.noConfusion nope

end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

structure Mini where
  top : Nat
  goal : Nat
  cap : Nat
  signals : List Nat

def Mini.proved (m : Mini) := NoBuild m.top m.goal m.cap m.signals

structure CertifiedSmall where
  data : Smaller
  correct : smallerValid data

def registerSmall (ps : List Nat) (m : Mini) (known : m.proved)
    (tests : (Nat.beq m.top (2^ps.length-1) && Nat.beq (selectWord ps M60) m.goal &&
      !(Nat.beq m.goal 0) && !(Nat.beq m.goal m.top)) = true) : CertifiedSmall := by
  refine ⟨⟨ps,m.top,m.cap,m.signals⟩,?_⟩
  simp only [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true'] at tests
  rcases tests with ⟨⟨⟨geom,eq⟩,lo⟩,hi⟩
  have lo2 : m.goal ≠ 0 := fun h => by simp [h] at lo
  have hi2 : m.goal ≠ m.top := fun h => by simp [h] at hi
  exact ⟨geom,eq ▸ lo2,eq ▸ hi2,eq ▸ known⟩

lemma projectedRegister (xs : List CertifiedSmall) :
    ∀ t∈xs.map CertifiedSmall.data, smallerValid t := by
  intro t ht
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
  exact p.correct

end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15
def mp0 : List Nat := [0,0,0,0,0,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,5,6,7,8,1,5,6,7,8,1,5,6,7,8,1,5,6,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
def mp1 : List Nat := [0,0,0,0,0,2,2,2,2,2,4,4,4,4,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,3,5,7,8,1,3,5,7,8,1,3,5,7,8,1,3,5,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
def mp2 : List Nat := [1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,5,7,8,0,5,7,8,0,5,7,8,0,5,7,8,0,5,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
def mp3 : List Nat := [1,1,1,2,2,2,3,3,3,5,5,5,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0,4,8,0,4,8,0,4,8,0,4,8,0,4,8,0,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
def mp4 : List Nat := [0,0,0,0,0,0,0,2,2,2,2,2,2,2,3,3,3,3,3,3,3,4,4,4,4,4,4,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,5,7,8,9,10,11,1,5,7,8,9,10,11,1,5,7,8,9,10,11,1,5,7,8,9,10,11,1,5,7,8,9,10,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
def mp5 : List Nat := [1,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,4,4,4,4,4,4,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,5,7,8,9,10,11,0,5,7,8,9,10,11,0,5,7,8,9,10,11,0,5,7,8,9,10,11,0,5,7,8,9,10,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
def mp6 : List Nat := [1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,5,5,5,5,5,5,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0,4,8,9,10,11,0,4,8,9,10,11,0,4,8,9,10,11,0,4,8,9,10,11,0,4,8,9,10,11,0,4,8,9,10,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
def mp7 : List Nat := [0,0,0,0,0,0,1,1,1,1,1,1,3,3,3,3,3,3,5,5,5,5,5,5,6,6,6,6,6,6,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2,4,7,9,10,11,2,4,7,9,10,11,2,4,7,9,10,11,2,4,7,9,10,11,2,4,7,9,10,11,2,4,7,9,10,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
def mp8 : List Nat := [1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,5,5,5,5,5,6,6,6,6,6,7,7,7,7,7,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0,4,8,10,11,0,4,8,10,11,0,4,8,10,11,0,4,8,10,11,0,4,8,10,11,0,4,8,10,11,0,4,8,10,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
def mw0 : List Nat := [(4581294080 * 2^48 + 255),(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976648960),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 240),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976645120)]
def mc0 := proofChildren 4 mw0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv0 : mc0.all (fun c => !(nopt 5 c))=true := by
  change (mc0.drop 0).all (fun c => !(nopt 5 c))=true
  iterate 8
    apply all_next _ _ _ 2
    · decide +kernel
  decide +kernel
lemma mk0 : ¬build bopP uopP M60 6 mw0.toFinset := fromChildren (r:=4) (by decide +kernel) (by decide +kernel) mv0
def mini0 : Mini := ⟨511,94,6,[7,56,73,146,292,448]⟩
lemma mm0 : mini0.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk0
def mw1 : List Nat := [(2454257664 * 2^48 + 63),(4908515328 * 2^48 + 4032),(2454257664 * 2^48 + 29120),(4908580863 * 2^48 + 281474976677895),((4294967295 * 2^48 + 281467613872128) * 2^48 + 3640),((4294967295 * 2^48 + 281467613937663) * 2^48 + 281474976706560)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk1 : ¬build bopP uopP M60 6 mw1.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini1 : Mini := ⟨511,238,6,[7,56,73,146,292,448]⟩
lemma mm1 : mini1.proved := Raw.selectLower mp3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk1
def mw2 : List Nat := [(4581294080 * 2^48 + 255),(4581359615 * 2^48 + 281474976648960),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 65520),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976645120)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk2 : ¬build bopP uopP M60 5 mw2.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini2 : Mini := ⟨511,94,5,[7,73,146,316,448]⟩
lemma mm2 : mini2.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk2
def mw3 : List Nat := [(2216755200 * 2^48 + 1023),(13300531200 * 2^48 + 31744),(4433575935 * 2^48 + 281474976677919),(19950796800 * 2^48 + 31744),((4294967295 * 2^48 + 281450592337920) * 2^48 + 992),((4294967295 * 2^48 + 281459459424255) * 2^48 + 281474976677888)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk3 : ¬build bopP uopP M60 5 mw3.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini3 : Mini := ⟨511,85,5,[7,56,73,146,292,448]⟩
lemma mm3 : mini3.proved := Raw.selectLower mp1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk3
def mw4 : List Nat := [(17730707193856 * 2^48 + 16383),(35461414387712 * 2^48 + 268419072),(212768486391807 * 2^48 + 281474708275200),(283691315167231 * 2^48 + 281474710356095),(656036166172672 * 2^48 + 266338304),((4294967292 * 2^48 + 186172425502720) * 2^48 + 16256)]
def mc4 := proofChildren 4 mw4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv4 : mc4.all (fun c => !(nopt 5 c))=true := by
  change (mc4.drop 0).all (fun c => !(nopt 5 c))=true
  iterate 9
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk4 : ¬build bopP uopP M60 6 mw4.toFinset := fromChildren (r:=4) (by decide +kernel) (by decide +kernel) mv4
def mini4 : Mini := ⟨4095,93,6,[7,56,448,585,1170,2340]⟩
lemma mm4 : mini4.proved := Raw.selectLower mp4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk4
def mw5 : List Nat := [(2454257664 * 2^48 + 63),(2454257664 * 2^48 + 29120),(4908580863 * 2^48 + 281474976681927),((4294967295 * 2^48 + 281467613872128) * 2^48 + 3640),((4294967295 * 2^48 + 281467613937663) * 2^48 + 281474976706560)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk5 : ¬build bopP uopP M60 5 mw5.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini5 : Mini := ⟨511,238,5,[7,73,186,292,448]⟩
lemma mm5 : mini5.proved := Raw.selectLower mp3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk5
def mw6 : List Nat := [(4581294080 * 2^48 + 255),(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976648960),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281470395416575) * 2^48 + 281474976645360)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk6 : ¬build bopP uopP M60 5 mw6.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini6 : Mini := ⟨511,94,5,[7,56,73,146,484]⟩
lemma mm6 : mini6.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk6
def mw7 : List Nat := [(4581294080 * 2^48 + 255),(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976648960),((4294967295 * 2^48 + 281452070174720) * 2^48 + 240),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976706575)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk7 : ¬build bopP uopP M60 5 mw7.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini7 : Mini := ⟨511,94,5,[7,56,73,292,466]⟩
lemma mm7 : mini7.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk7
def mw8 : List Nat := [(4581294080 * 2^48 + 255),(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976648960),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 240),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976645120)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk8 : ¬build bopP uopP M60 5 mw8.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini8 : Mini := ⟨511,94,5,[7,56,73,146,292,448]⟩
lemma mm8 : mini8.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk8
def mw9 : List Nat := [(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976649215),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 240),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976645120)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk9 : ¬build bopP uopP M60 5 mw9.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini9 : Mini := ⟨511,94,5,[56,79,146,292,448]⟩
lemma mm9 : mini9.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk9
def mw10 : List Nat := [(4581294080 * 2^48 + 255),(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976648960),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 65520),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976645120)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk10 : ¬build bopP uopP M60 5 mw10.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini10 : Mini := ⟨511,94,5,[7,56,73,146,316,448]⟩
lemma mm10 : mini10.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk10
def mw11 : List Nat := [(2216755200 * 2^48 + 1023),(13300531200 * 2^48 + 31744),(4433575935 * 2^48 + 281474976677919),(19950796800 * 2^48 + 31744),((4294967295 * 2^48 + 281468326445055) * 2^48 + 281474976678880)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk11 : ¬build bopP uopP M60 5 mw11.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini11 : Mini := ⟨511,85,5,[7,56,73,146,484]⟩
lemma mm11 : mini11.proved := Raw.selectLower mp1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk11
def mw12 : List Nat := [(72638703665152 * 2^48 + 1023),(145277407330304 * 2^48 + 1047552),(290554814660608 * 2^48 + 1072693248),(72638703730687 * 2^48 + 281473935506432),(726387036651520 * 2^48 + 1040187423),((4294967295 * 2^48 + 63558865715199) * 2^48 + 281473903985632)]
def mc12 := proofChildren 5 mw12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv12 : mc12.all (fun c => !(nopt 6 c))=true := by
  change (mc12.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 15
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk12 : ¬build bopP uopP M60 7 mw12.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv12
def mini12 : Mini := ⟨4095,750,7,[7,56,448,585,1170,3876]⟩
lemma mm12 : mini12.proved := Raw.selectLower mp8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk12
def mw13 : List Nat := [(71485708369920 * 2^48 + 262143),(428914250219520 * 2^48 + 1073479680),(142971416805375 * 2^48 + 281473902968895),(571885666959360 * 2^48 + 16519104),(1215257042288640 * 2^48 + 1056964608),((4294967295 * 2^48 + 67017851600895) * 2^48 + 281473903226880)]
def mc13 := proofChildren 5 mw13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv13 : mc13.all (fun c => !(nopt 6 c))=true := by
  change (mc13.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 15
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk13 : ¬build bopP uopP M60 7 mw13.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv13
def mini13 : Mini := ⟨4095,363,7,[15,240,273,546,1092,3976]⟩
lemma mm13 : mini13.proved := Raw.selectLower mp7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk13
def mw14 : List Nat := [(2216755200 * 2^48 + 1023),(8867020800 * 2^48 + 31775),(19950862335 * 2^48 + 281474976677888),((4294967295 * 2^48 + 281446158893055) * 2^48 + 281474976710624)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk14 : ¬build bopP uopP M60 4 mw14.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini14 : Mini := ⟨511,29,4,[7,73,146,316]⟩
lemma mm14 : mini14.proved := Raw.selectLower mp0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk14
def mw15 : List Nat := [(2454257664 * 2^48 + 63),(4908515328 * 2^48 + 4032),(2454257664 * 2^48 + 29120),(4908580863 * 2^48 + 281474976677895),((4294967295 * 2^48 + 281467613937663) * 2^48 + 281474976710200)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk15 : ¬build bopP uopP M60 5 mw15.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini15 : Mini := ⟨511,238,5,[7,56,73,146,484]⟩
lemma mm15 : mini15.proved := Raw.selectLower mp3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk15
def mw16 : List Nat := [(4433575935 * 2^48 + 281474976709632),(8867020800 * 2^48 + 31775),(19950862335 * 2^48 + 281474976678911),((4294967295 * 2^48 + 281446158827520) * 2^48 + 992)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk16 : ¬build bopP uopP M60 4 mw16.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini16 : Mini := ⟨511,29,4,[56,73,151,292]⟩
lemma mm16 : mini16.proved := Raw.selectLower mp0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk16
def mw17 : List Nat := [(71485708369920 * 2^48 + 4095),(142971416739840 * 2^48 + 16773120),(285942833545215 * 2^48 + 281474959933440),(643371375329280 * 2^48 + 1057222656),((4294967289 * 2^48 + 40210710921216) * 2^48 + 16519104),((4294967294 * 2^48 + 205521411571711) * 2^48 + 281473902968895)]
def mc17 := proofChildren 5 mw17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv17 : mc17.all (fun c => !(nopt 6 c))=true := by
  change (mc17.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 14
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk17 : ¬build bopP uopP M60 7 mw17.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv17
def mini17 : Mini := ⟨4095,238,7,[7,56,448,585,2340,3730]⟩
lemma mm17 : mini17.proved := Raw.selectLower mp6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk17
def mw18 : List Nat := [(2454257664 * 2^48 + 63),(4908515328 * 2^48 + 4032),(2454257664 * 2^48 + 29120),(4908580863 * 2^48 + 281474976677895),((4294967295 * 2^48 + 281467613872128) * 2^48 + 3640),((4294967295 * 2^48 + 281467613937663) * 2^48 + 281474976706560)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk18 : ¬build bopP uopP M60 5 mw18.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini18 : Mini := ⟨511,238,5,[7,56,73,146,292,448]⟩
lemma mm18 : mini18.proved := Raw.selectLower mp3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk18
def mw19 : List Nat := [(142971416805375 * 2^48 + 281473902968895),(571885666959360 * 2^48 + 16519104),(1215257042288640 * 2^48 + 1057226751),((4294967289 * 2^48 + 183182127661056) * 2^48 + 1073737728),((4294967294 * 2^48 + 62549994831871) * 2^48 + 281473902968832)]
def mc19 := proofChildren 4 mw19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv19 : mc19.all (fun c => !(nopt 5 c))=true := by
  change (mc19.drop 0).all (fun c => !(nopt 5 c))=true
  iterate 11
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk19 : ¬build bopP uopP M60 6 mw19.toFinset := fromChildren (r:=4) (by decide +kernel) (by decide +kernel) mv19
def mini19 : Mini := ⟨4095,363,6,[273,546,1103,2296,3840]⟩
lemma mm19 : mini19.proved := Raw.selectLower mp7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk19
def mw20 : List Nat := [(71485708369920 * 2^48 + 4095),(142971416739840 * 2^48 + 16773120),(285942833545215 * 2^48 + 281474959933440),(1286742750724095 * 2^48 + 281473902968895),((4294967289 * 2^48 + 40210710921216) * 2^48 + 16519104),((4294967294 * 2^48 + 134035703136256) * 2^48 + 1057222656)]
def mc20 := proofChildren 5 mw20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv20 : mc20.all (fun c => !(nopt 6 c))=true := by
  change (mc20.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 14
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk20 : ¬build bopP uopP M60 7 mw20.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv20
def mini20 : Mini := ⟨4095,238,7,[7,56,448,1170,2340,3657]⟩
lemma mm20 : mini20.proved := Raw.selectLower mp6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk20
def mw21 : List Nat := [(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976649215),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281470395416575) * 2^48 + 281474976645360)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk21 : ¬build bopP uopP M60 4 mw21.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini21 : Mini := ⟨511,94,4,[56,79,146,484]⟩
lemma mm21 : mini21.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk21
def mw22 : List Nat := [(4581359615 * 2^48 + 281474976649215),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 65520),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976645120)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk22 : ¬build bopP uopP M60 4 mw22.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini22 : Mini := ⟨511,94,4,[79,146,316,448]⟩
lemma mm22 : mini22.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk22
def mw23 : List Nat := [(17730707193856 * 2^48 + 16383),(35461414387712 * 2^48 + 268419072),(283691315167231 * 2^48 + 281474710356095),(797881823789055 * 2^48 + 281474974613504),((4294967295 * 2^48 + 192821440675840) * 2^48 + 16256)]
def mc23 := proofChildren 4 mw23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv23 : mc23.all (fun c => !(nopt 5 c))=true := by
  change (mc23.drop 0).all (fun c => !(nopt 5 c))=true
  iterate 11
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk23 : ¬build bopP uopP M60 6 mw23.toFinset := fromChildren (r:=4) (by decide +kernel) (by decide +kernel) mv23
def mini23 : Mini := ⟨4095,93,6,[7,56,585,1490,3876]⟩
lemma mm23 : mini23.proved := Raw.selectLower mp4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk23
def mw24 : List Nat := [(17730707193856 * 2^48 + 16383),(35461414387712 * 2^48 + 268419072),(283691315167231 * 2^48 + 281474710356095),(797881823789055 * 2^48 + 281474974613504),((4294967295 * 2^48 + 192821440675840) * 2^48 + 16256)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk24 : ¬build bopP uopP M60 5 mw24.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini24 : Mini := ⟨4095,93,5,[7,56,585,1490,3876]⟩
lemma mm24 : mini24.proved := Raw.selectLower mp4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk24
def mw25 : List Nat := [(71485708369920 * 2^48 + 4095),(142971416739840 * 2^48 + 16773120),(285942833545215 * 2^48 + 281474959933440),(643371375329280 * 2^48 + 1057222656),(1286742750724095 * 2^48 + 281473902968895),((4294967295 * 2^48 + 67017851535360) * 2^48 + 16519104)]
def mc25 := proofChildren 5 mw25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv25 : mc25.all (fun c => !(nopt 6 c))=true := by
  change (mc25.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 14
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk25 : ¬build bopP uopP M60 7 mw25.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv25
def mini25 : Mini := ⟨4095,238,7,[7,56,448,585,1170,3876]⟩
lemma mm25 : mini25.proved := Raw.selectLower mp6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk25
def mw26 : List Nat := [(13300531200 * 2^48 + 31744),(4433575935 * 2^48 + 281474976677919),(19950796800 * 2^48 + 32767),((4294967295 * 2^48 + 281450592337920) * 2^48 + 992),((4294967295 * 2^48 + 281459459424255) * 2^48 + 281474976677888)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk26 : ¬build bopP uopP M60 4 mw26.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini26 : Mini := ⟨511,85,4,[56,73,151,292,448]⟩
lemma mm26 : mini26.proved := Raw.selectLower mp1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk26
def mw27 : List Nat := [(4581294080 * 2^48 + 255),(4581359615 * 2^48 + 281474976648960),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 65520),((4294967295 * 2^48 + 281470395416575) * 2^48 + 281474976710400)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk27 : ¬build bopP uopP M60 5 mw27.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini27 : Mini := ⟨511,94,5,[7,73,146,316,504]⟩
lemma mm27 : mini27.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk27
def mw28 : List Nat := [(17730707193856 * 2^48 + 16383),(35461414387712 * 2^48 + 268419072),(212768486391807 * 2^48 + 281474708275200),(301422022361087 * 2^48 + 281474710355968),(638305458978816 * 2^48 + 266338431),((4294967295 * 2^48 + 192821440675840) * 2^48 + 268435328)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk28 : ¬build bopP uopP M60 6 mw28.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini28 : Mini := ⟨4095,94,6,[7,56,448,585,1170,3900]⟩
lemma mm28 : mini28.proved := Raw.selectLower mp5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk28
def mw29 : List Nat := [(17730707193856 * 2^48 + 16383),(35461414387712 * 2^48 + 268419072),(283691315167231 * 2^48 + 281474710356095),(797881823789055 * 2^48 + 281474974613504),((4294967292 * 2^48 + 186172425502720) * 2^48 + 16256)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk29 : ¬build bopP uopP M60 5 mw29.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini29 : Mini := ⟨4095,93,5,[7,56,585,1490,2340]⟩
lemma mm29 : mini29.proved := Raw.selectLower mp4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk29
def mw30 : List Nat := [(71485708369920 * 2^48 + 4095),(142971416739840 * 2^48 + 16773120),(285942833545215 * 2^48 + 281474959933440),(643371375329280 * 2^48 + 1057226751),((4294967289 * 2^48 + 40210710921216) * 2^48 + 16519104),((4294967294 * 2^48 + 205521411571711) * 2^48 + 281473902968895)]
def mc30 := proofChildren 5 mw30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv30 : mc30.all (fun c => !(nopt 6 c))=true := by
  change (mc30.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 15
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk30 : ¬build bopP uopP M60 7 mw30.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv30
def mini30 : Mini := ⟨4095,238,7,[7,56,448,591,2340,3730]⟩
lemma mm30 : mini30.proved := Raw.selectLower mp6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk30
def mw31 : List Nat := [(2454257664 * 2^48 + 29183),(4908580863 * 2^48 + 281474976681927),((4294967295 * 2^48 + 281467613872128) * 2^48 + 3640),((4294967295 * 2^48 + 281467613937663) * 2^48 + 281474976706560)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk31 : ¬build bopP uopP M60 4 mw31.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini31 : Mini := ⟨511,238,4,[79,186,292,448]⟩
lemma mm31 : mini31.proved := Raw.selectLower mp3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk31
def mw32 : List Nat := [(71485708369920 * 2^48 + 262143),(428914250219520 * 2^48 + 1073479680),(142971416805375 * 2^48 + 281473902968895),(571885666959360 * 2^48 + 16519104),(1215257042288640 * 2^48 + 1057226751),((4294967295 * 2^48 + 67017851600895) * 2^48 + 281473903226880)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk32 : ¬build bopP uopP M60 6 mw32.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini32 : Mini := ⟨4095,363,6,[15,240,273,546,1103,3976]⟩
lemma mm32 : mini32.proved := Raw.selectLower mp7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk32
def mw33 : List Nat := [(2216755200 * 2^48 + 1023),(8867020800 * 2^48 + 31775),(19950862335 * 2^48 + 281474976677888),((4294967295 * 2^48 + 281446158893055) * 2^48 + 281474976710624),((4294967295 * 2^48 + 281468326379520) * 2^48 + 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk33 : ¬build bopP uopP M60 4 mw33.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini33 : Mini := ⟨511,29,4,[7,73,146,316,448]⟩
lemma mm33 : mini33.proved := Raw.selectLower mp0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk33
def mw34 : List Nat := [(71485708369920 * 2^48 + 262143),(142971416805375 * 2^48 + 281473902968895),(571885666959360 * 2^48 + 16519104),(1215257042288640 * 2^48 + 1056964608),((4294967289 * 2^48 + 183182127661056) * 2^48 + 1073737728),((4294967294 * 2^48 + 134035703201791) * 2^48 + 281474959933440)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk34 : ¬build bopP uopP M60 6 mw34.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini34 : Mini := ⟨4095,363,6,[15,273,546,1092,2296,3908]⟩
lemma mm34 : mini34.proved := Raw.selectLower mp7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk34
def mw35 : List Nat := [(2216755200 * 2^48 + 1023),(8867020800 * 2^48 + 31775),(19950862335 * 2^48 + 281474976677888),((4294967295 * 2^48 + 281446158893055) * 2^48 + 281474976710624)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk35 : ¬build bopP uopP M60 3 mw35.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini35 : Mini := ⟨511,29,3,[7,73,146,316]⟩
lemma mm35 : mini35.proved := Raw.selectLower mp0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk35
def mw36 : List Nat := [(145277407330304 * 2^48 + 1047552),(290554814660608 * 2^48 + 1072693248),(72638703730687 * 2^48 + 281473935507455),(726387036651520 * 2^48 + 1040187423),((4294967295 * 2^48 + 63558865715199) * 2^48 + 281473903985632)]
def mc36 := proofChildren 4 mw36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv36 : mc36.all (fun c => !(nopt 5 c))=true := by
  change (mc36.drop 0).all (fun c => !(nopt 5 c))=true
  iterate 10
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk36 : ¬build bopP uopP M60 6 mw36.toFinset := fromChildren (r:=4) (by decide +kernel) (by decide +kernel) mv36
def mini36 : Mini := ⟨4095,750,6,[56,448,591,1170,3876]⟩
lemma mm36 : mini36.proved := Raw.selectLower mp8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk36
def mw37 : List Nat := [(4581294080 * 2^48 + 255),(65535 * 2^48 + 281474976645120),(4581359615 * 2^48 + 281474976648960),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 65520)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk37 : ¬build bopP uopP M60 5 mw37.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini37 : Mini := ⟨511,94,5,[7,64,73,146,316]⟩
lemma mm37 : mini37.proved := Raw.selectLower mp2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk37
def mw38 : List Nat := [(2216755200 * 2^48 + 1023),(13300596735 * 2^48 + 281474976709663),(19950796800 * 2^48 + 31744),((4294967295 * 2^48 + 281450592337920) * 2^48 + 992),((4294967295 * 2^48 + 281459459424255) * 2^48 + 281474976677888)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk38 : ¬build bopP uopP M60 4 mw38.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini38 : Mini := ⟨511,85,4,[7,121,146,292,448]⟩
lemma mm38 : mini38.proved := Raw.selectLower mp1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk38
def mw39 : List Nat := [(17730707193856 * 2^48 + 16383),(35461414387712 * 2^48 + 268419072),(301422022361087 * 2^48 + 281474710355968),(780151116595199 * 2^48 + 281474974613631),((4294967295 * 2^48 + 192821440675840) * 2^48 + 16256)]
def mc39 := proofChildren 4 mw39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv39 : mc39.all (fun c => !(nopt 5 c))=true := by
  change (mc39.drop 0).all (fun c => !(nopt 5 c))=true
  iterate 11
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk39 : ¬build bopP uopP M60 6 mw39.toFinset := fromChildren (r:=4) (by decide +kernel) (by decide +kernel) mv39
def mini39 : Mini := ⟨4095,94,6,[7,56,585,1490,3876]⟩
lemma mm39 : mini39.proved := Raw.selectLower mp5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk39
def mw40 : List Nat := [(71485708369920 * 2^48 + 4095),(142971416739840 * 2^48 + 16773120),(285942833545215 * 2^48 + 281474959933440),(643371375329280 * 2^48 + 1057222656),((4294967289 * 2^48 + 40210710921216) * 2^48 + 16519104),((4294967294 * 2^48 + 205521411571711) * 2^48 + 281473919742015)]
def mc40 := proofChildren 5 mw40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv40 : mc40.all (fun c => !(nopt 6 c))=true := by
  change (mc40.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 14
    apply all_next _ _ _ 2
    · decide +kernel
  decide +kernel
lemma mk40 : ¬build bopP uopP M60 7 mw40.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv40
def mini40 : Mini := ⟨4095,238,7,[7,56,448,585,2340,3770]⟩
lemma mm40 : mini40.proved := Raw.selectLower mp6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk40
def mw41 : List Nat := [(17730707193856 * 2^48 + 16383),(35461414387712 * 2^48 + 268419072),(212768486391807 * 2^48 + 281474708275200),(638305458978816 * 2^48 + 266338431),((4294967292 * 2^48 + 186172425502720) * 2^48 + 268435328),((4294967295 * 2^48 + 33245075996671) * 2^48 + 281474710355968)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk41 : ¬build bopP uopP M60 6 mw41.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini41 : Mini := ⟨4095,94,6,[7,56,448,1170,2364,3657]⟩
lemma mm41 : mini41.proved := Raw.selectLower mp5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk41
def mw42 : List Nat := [(2216755200 * 2^48 + 1023),(4433575935 * 2^48 + 281474976709632),(8867020800 * 2^48 + 31775),(19950862335 * 2^48 + 281474976677888),((4294967295 * 2^48 + 281446158827520) * 2^48 + 992)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk42 : ¬build bopP uopP M60 4 mw42.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini42 : Mini := ⟨511,29,4,[7,56,73,146,292]⟩
lemma mm42 : mini42.proved := Raw.selectLower mp0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk42
def mw43 : List Nat := [(71485708369920 * 2^48 + 4095),(142971416739840 * 2^48 + 16773120),(285942833545215 * 2^48 + 281474959933440),(1286742750724095 * 2^48 + 281473902968895),((4294967289 * 2^48 + 40210710921216) * 2^48 + 16519104),((4294967294 * 2^48 + 134035703136256) * 2^48 + 1057226751)]
def mc43 := proofChildren 5 mw43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv43 : mc43.all (fun c => !(nopt 6 c))=true := by
  change (mc43.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 14
    apply all_next _ _ _ 2
    · decide +kernel
  decide +kernel
lemma mk43 : ¬build bopP uopP M60 7 mw43.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv43
def mini43 : Mini := ⟨4095,238,7,[7,56,448,1170,2340,3663]⟩
lemma mm43 : mini43.proved := Raw.selectLower mp6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk43
def mw44 : List Nat := [(2216755200 * 2^48 + 1023),(4433575935 * 2^48 + 281474976709632),(8867020800 * 2^48 + 31775),(19950862335 * 2^48 + 281474976678911),((4294967295 * 2^48 + 281472759889920) * 2^48 + 992)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk44 : ¬build bopP uopP M60 4 mw44.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini44 : Mini := ⟨511,29,4,[7,56,73,151,484]⟩
lemma mm44 : mini44.proved := Raw.selectLower mp0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk44
def mw45 : List Nat := [(2454257664 * 2^48 + 63),(2454257664 * 2^48 + 29120),(4908580863 * 2^48 + 281474976681927),((4294967295 * 2^48 + 281467613937663) * 2^48 + 281474976710200)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk45 : ¬build bopP uopP M60 4 mw45.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini45 : Mini := ⟨511,238,4,[7,73,186,484]⟩
lemma mm45 : mini45.proved := Raw.selectLower mp3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk45
def mw46 : List Nat := [(2216755200 * 2^48 + 1023),(8867020800 * 2^48 + 31775),(19950862335 * 2^48 + 281474976677888),((4294967295 * 2^48 + 281446158893055) * 2^48 + 281474976710624),((4294967295 * 2^48 + 281472759955455) * 2^48 + 281474976709632)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk46 : ¬build bopP uopP M60 4 mw46.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini46 : Mini := ⟨511,29,4,[7,73,146,316,504]⟩
lemma mm46 : mini46.proved := Raw.selectLower mp0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk46
def mw47 : List Nat := [(71485708369920 * 2^48 + 4095),(142971416739840 * 2^48 + 16773120),(285942833545215 * 2^48 + 281474959933440),(643371375329280 * 2^48 + 1057222656),((4294967289 * 2^48 + 40210710986751) * 2^48 + 281474976452544),((4294967294 * 2^48 + 205521411571711) * 2^48 + 281473902968895)]
def mc47 := proofChildren 5 mw47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv47 : mc47.all (fun c => !(nopt 6 c))=true := by
  change (mc47.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 15
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk47 : ¬build bopP uopP M60 7 mw47.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv47
def mini47 : Mini := ⟨4095,238,7,[7,56,448,585,2532,3730]⟩
lemma mm47 : mini47.proved := Raw.selectLower mp6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk47
def mw48 : List Nat := [(17730707193856 * 2^48 + 16383),(35461414387712 * 2^48 + 268419072),(212768486391807 * 2^48 + 281474708275200),(656036166172672 * 2^48 + 266338304),((4294967292 * 2^48 + 186172425502720) * 2^48 + 16256),((4294967295 * 2^48 + 15514368802815) * 2^48 + 281474710356095)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mk48 : ¬build bopP uopP M60 6 mw48.toFinset := directInput (by decide +kernel) (by decide +kernel)
def mini48 : Mini := ⟨4095,93,6,[7,56,448,1170,2340,3657]⟩
lemma mm48 : mini48.proved := Raw.selectLower mp4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk48
def mw49 : List Nat := [(72638703665152 * 2^48 + 1023),(145277407330304 * 2^48 + 1047552),(290554814660608 * 2^48 + 1072693248),(72638703730687 * 2^48 + 281473935506432),(726387036651520 * 2^48 + 1040187423),((4294967295 * 2^48 + 63558865715199) * 2^48 + 281473903985632),((4294967295 * 2^48 + 208836273045503) * 2^48 + 281474944173055)]
def mc49 := proofChildren 5 mw49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv49 : mc49.all (fun c => !(nopt 6 c))=true := by
  change (mc49.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 25
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk49 : ¬build bopP uopP M60 7 mw49.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv49
def mini49 : Mini := ⟨4095,750,7,[7,56,448,585,1170,3876,4022]⟩
lemma mm49 : mini49.proved := Raw.selectLower mp8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk49
def mw50 : List Nat := [(72638703665152 * 2^48 + 1023),(145277407330304 * 2^48 + 1047552),(290554814660608 * 2^48 + 1072693248),(72638703730687 * 2^48 + 281473935506432),((4294967293 * 2^48 + 45399189749760) * 2^48 + 1016800),((4294967294 * 2^48 + 199756435095551) * 2^48 + 281474943156255)]
def mc50 := proofChildren 5 mw50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv50 : mc50.all (fun c => !(nopt 6 c))=true := by
  change (mc50.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 15
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk50 : ¬build bopP uopP M60 7 mw50.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv50
def mini50 : Mini := ⟨4095,750,7,[7,56,448,585,2340,3730]⟩
lemma mm50 : mini50.proved := Raw.selectLower mp8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk50
def mw51 : List Nat := [(71485708369920 * 2^48 + 4095),(142971416739840 * 2^48 + 16773120),(285942833545215 * 2^48 + 281474959933440),(643371375329280 * 2^48 + 1057226751),(1286742750724095 * 2^48 + 281473902968895),((4294967295 * 2^48 + 67017851535360) * 2^48 + 16519104)]
def mc51 := proofChildren 5 mw51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv51 : mc51.all (fun c => !(nopt 6 c))=true := by
  change (mc51.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 15
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk51 : ¬build bopP uopP M60 7 mw51.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv51
def mini51 : Mini := ⟨4095,238,7,[7,56,448,591,1170,3876]⟩
lemma mm51 : mini51.proved := Raw.selectLower mp6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk51
def mw52 : List Nat := [(145277407330304 * 2^48 + 1047552),(290554814660608 * 2^48 + 1072693248),(65535 * 2^48 + 281473902969824),(72638703730687 * 2^48 + 281473935507455),(726387036651520 * 2^48 + 1040187423),((4294967295 * 2^48 + 63558865715199) * 2^48 + 281473903985632)]
def mc52 := proofChildren 4 mw52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv52 : mc52.all (fun c => !(nopt 5 c))=true := by
  change (mc52.drop 0).all (fun c => !(nopt 5 c))=true
  iterate 17
    apply all_next _ _ _ 2
    · decide +kernel
  decide +kernel
lemma mk52 : ¬build bopP uopP M60 6 mw52.toFinset := fromChildren (r:=4) (by decide +kernel) (by decide +kernel) mv52
def mini52 : Mini := ⟨4095,750,6,[56,448,516,591,1170,3876]⟩
lemma mm52 : mini52.proved := Raw.selectLower mp8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk52
def mw53 : List Nat := [(428914250219520 * 2^48 + 1073479680),(142971416805375 * 2^48 + 281473902968895),(571885666959360 * 2^48 + 16519104),(1215257042288640 * 2^48 + 1057226751),((4294967289 * 2^48 + 183182127726591) * 2^48 + 281473903226943),((4294967294 * 2^48 + 62549994831871) * 2^48 + 281473902968832)]
def mc53 := proofChildren 4 mw53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv53 : mc53.all (fun c => !(nopt 5 c))=true := by
  change (mc53.drop 0).all (fun c => !(nopt 5 c))=true
  iterate 8
    apply all_next _ _ _ 2
    · decide +kernel
  decide +kernel
lemma mk53 : ¬build bopP uopP M60 6 mw53.toFinset := fromChildren (r:=4) (by decide +kernel) (by decide +kernel) mv53
def mini53 : Mini := ⟨4095,363,6,[240,273,546,1103,2457,3840]⟩
lemma mm53 : mini53.proved := Raw.selectLower mp7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk53
def mw54 : List Nat := [(72638703665152 * 2^48 + 1023),(145277407330304 * 2^48 + 1047552),(217916110995456 * 2^48 + 1048575),(290554814660608 * 2^48 + 1072693248),(72638703730687 * 2^48 + 281473935506432),(726387036651520 * 2^48 + 1040187423),((4294967295 * 2^48 + 63558865715199) * 2^48 + 281473903985632)]
def mc54 := proofChildren 5 mw54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv54 : mc54.all (fun c => !(nopt 6 c))=true := by
  change (mc54.drop 0).all (fun c => !(nopt 6 c))=true
  iterate 25
    apply all_next _ _ _ 2
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  decide +kernel
lemma mk54 : ¬build bopP uopP M60 7 mw54.toFinset := fromChildren (r:=5) (by decide +kernel) (by decide +kernel) mv54
def mini54 : Mini := ⟨4095,750,7,[7,56,63,448,585,1170,3876]⟩
lemma mm54 : mini54.proved := Raw.selectLower mp8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mk54
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15
def entries : List CertifiedSmall := [
  registerSmall [24,66,56,32,48,69,40,67,70,65,68,71] mini48 mm48 (by decide +kernel),
  registerSmall [8,64,16,40,32,65,70,69,71] mini33 mm33 (by decide +kernel),
  registerSmall [64,8,16,32,40,65,48,67,68] mini2 mm2 (by decide +kernel),
  registerSmall [0,64,16,66,48,68,56,69,71] mini3 mm3 (by decide +kernel),
  registerSmall [64,0,16,32,24,65,48,66,68] mini2 mm2 (by decide +kernel),
  registerSmall [0,64,8,66,48,67,56,69,70] mini3 mm3 (by decide +kernel),
  registerSmall [64,0,16,32,24,65,48,66,68] mini37 mm37 (by decide +kernel),
  registerSmall [8,64,16,40,32,65,70,69,71] mini14 mm14 (by decide +kernel),
  registerSmall [24,66,56,32,48,69,65,68,71] mini42 mm42 (by decide +kernel),
  registerSmall [64,0,16,32,24,65,48,66,68] mini27 mm27 (by decide +kernel),
  registerSmall [64,8,16,32,40,65,48,67,68] mini10 mm10 (by decide +kernel),
  registerSmall [64,0,16,32,24,65,48,66,68] mini10 mm10 (by decide +kernel),
  registerSmall [64,8,16,32,40,65,48,67,68,69,70,71] mini41 mm41 (by decide +kernel),
  registerSmall [0,64,8,66,48,67,56,69,70] mini11 mm11 (by decide +kernel),
  registerSmall [0,64,16,66,48,68,56,69,71] mini11 mm11 (by decide +kernel),
  registerSmall [64,0,9,18,36,66,54,71,72] mini2 mm2 (by decide +kernel),
  registerSmall [0,65,9,36,27,66,71,70,72] mini33 mm33 (by decide +kernel),
  registerSmall [27,36,66,18,65,0,9,64,45,68,69,67] mini19 mm19 (by decide +kernel),
  registerSmall [18,67,54,27,45,70,36,68,71,66,69,72] mini48 mm48 (by decide +kernel),
  registerSmall [65,0,9,27,36,66,45,68,69] mini2 mm2 (by decide +kernel),
  registerSmall [0,64,9,36,18,66,68,67,69] mini33 mm33 (by decide +kernel),
  registerSmall [18,36,66,27,64,0,9,65,54,71,72,70] mini19 mm19 (by decide +kernel),
  registerSmall [27,66,18,65,9,64,45,69,67] mini26 mm26 (by decide +kernel),
  registerSmall [18,66,27,64,9,65,54,72,70] mini26 mm26 (by decide +kernel),
  registerSmall [0,64,9,36,18,66,68,67,69] mini14 mm14 (by decide +kernel),
  registerSmall [0,65,9,36,27,66,71,70,72] mini14 mm14 (by decide +kernel),
  registerSmall [65,0,9,27,36,66,45,68,69] mini10 mm10 (by decide +kernel),
  registerSmall [64,0,9,18,36,66,54,71,72] mini10 mm10 (by decide +kernel),
  registerSmall [18,67,54,27,45,70,66,69,72] mini42 mm42 (by decide +kernel),
  registerSmall [65,0,9,27,36,66,45,68,69] mini27 mm27 (by decide +kernel),
  registerSmall [64,0,9,18,36,66,54,71,72] mini27 mm27 (by decide +kernel),
  registerSmall [27,36,66,18,65,0,9,64,45,68,69,67] mini32 mm32 (by decide +kernel),
  registerSmall [64,0,9,18,36,66,54,71,72,67,68,69] mini28 mm28 (by decide +kernel),
  registerSmall [18,36,66,27,64,0,9,65,54,71,72,70] mini32 mm32 (by decide +kernel),
  registerSmall [65,0,9,27,36,66,45,68,69,70,71,72] mini28 mm28 (by decide +kernel),
  registerSmall [14,64,7,35,28,65,70,68,69] mini33 mm33 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67] mini45 mm45 (by decide +kernel),
  registerSmall [0,7,64,14,66,49,42,67,56,69,68,70] mini19 mm19 (by decide +kernel),
  registerSmall [66,42,49,21,28,65,56,68,69] mini2 mm2 (by decide +kernel),
  registerSmall [21,28,65,35,66,42,49,67,56,68,69,70] mini19 mm19 (by decide +kernel),
  registerSmall [66,49,42,0,7,64,56,69,68] mini8 mm8 (by decide +kernel),
  registerSmall [64,7,0,28,65,21,42,49,66] mini5 mm5 (by decide +kernel),
  registerSmall [0,7,64,14,66,49,42,67,56,69,68,70] mini34 mm34 (by decide +kernel),
  registerSmall [65,0,9,27,36,66,45,68,69,70,71,72] mini41 mm41 (by decide +kernel),
  registerSmall [18,67,54,27,45,70,66,69,72] mini14 mm14 (by decide +kernel),
  registerSmall [16,64,8,32,24,66,71,69,70] mini33 mm33 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68] mini45 mm45 (by decide +kernel),
  registerSmall [0,16,64,8,65,32,24,66,56,71,69,70] mini19 mm19 (by decide +kernel),
  registerSmall [40,67,48,69,56,70,24,65,66] mini11 mm11 (by decide +kernel),
  registerSmall [65,32,24,0,16,64,56,71,69] mini8 mm8 (by decide +kernel),
  registerSmall [67,48,40,0,8,64,56,70,69] mini8 mm8 (by decide +kernel),
  registerSmall [64,8,0,40,48,67,24,66,65] mini7 mm7 (by decide +kernel),
  registerSmall [0,16,64,8,65,32,24,66,56,71,69,70] mini34 mm34 (by decide +kernel),
  registerSmall [24,66,32,40,48,68,69,70,71] mini33 mm33 (by decide +kernel),
  registerSmall [67,48,40,0,8,64,56,70,69] mini2 mm2 (by decide +kernel),
  registerSmall [24,65,32,69,56,71,40,67,68] mini11 mm11 (by decide +kernel),
  registerSmall [0,64,8,65,24,66,56,69,70] mini26 mm26 (by decide +kernel),
  registerSmall [24,66,32,40,48,68,69,70,71] mini14 mm14 (by decide +kernel),
  registerSmall [64,8,0,40,48,67,24,66,65] mini9 mm9 (by decide +kernel),
  registerSmall [65,32,24,0,16,64,56,71,69] mini10 mm10 (by decide +kernel),
  registerSmall [67,48,40,0,8,64,56,70,69] mini10 mm10 (by decide +kernel),
  registerSmall [24,66,32,40,48,68,69,70,71] mini35 mm35 (by decide +kernel),
  registerSmall [8,64,16,40,32,65,70,69,71] mini35 mm35 (by decide +kernel),
  registerSmall [64,8,16,32,40,65,48,67,68] mini8 mm8 (by decide +kernel),
  registerSmall [64,8,16,32,40,65,48,67,68] mini0 mm0 (by decide +kernel),
  registerSmall [64,0,16,32,24,65,48,66,68] mini8 mm8 (by decide +kernel),
  registerSmall [64,0,16,32,24,65,48,66,68] mini0 mm0 (by decide +kernel),
  registerSmall [24,66,56,32,48,69,40,67,70,65,68,71] mini4 mm4 (by decide +kernel),
  registerSmall [0,24,66,56,64,32,48,69,16,65,68,71] mini13 mm13 (by decide +kernel),
  registerSmall [24,66,56,32,48,69,65,68,71] mini33 mm33 (by decide +kernel),
  registerSmall [24,66,56,32,48,69,65,68,71] mini14 mm14 (by decide +kernel),
  registerSmall [0,24,66,56,64,32,48,69,16,65,68,71] mini19 mm19 (by decide +kernel),
  registerSmall [0,24,66,56,64,32,48,69,16,65,68,71] mini34 mm34 (by decide +kernel),
  registerSmall [65,32,24,0,16,64,56,71,69] mini2 mm2 (by decide +kernel),
  registerSmall [0,64,16,67,40,68,56,69,71] mini26 mm26 (by decide +kernel),
  registerSmall [64,24,40,8,66,48,16,32,68,0,65,67] mini36 mm36 (by decide +kernel),
  registerSmall [64,16,0,24,32,65,40,68,67] mini9 mm9 (by decide +kernel),
  registerSmall [0,8,64,16,67,48,40,68,56,70,69,71] mini19 mm19 (by decide +kernel),
  registerSmall [40,67,48,69,56,70,24,65,66] mini3 mm3 (by decide +kernel),
  registerSmall [16,64,8,32,24,66,71,69,70] mini16 mm16 (by decide +kernel),
  registerSmall [24,65,32,69,56,71,40,67,68] mini3 mm3 (by decide +kernel),
  registerSmall [65,32,24,0,16,64,56,71,69] mini27 mm27 (by decide +kernel),
  registerSmall [24,66,32,40,48,68,69,70,71] mini42 mm42 (by decide +kernel),
  registerSmall [0,16,64,8,65,32,24,66,56,71,69,70] mini32 mm32 (by decide +kernel),
  registerSmall [0,8,64,16,67,48,40,68,56,70,69,71] mini32 mm32 (by decide +kernel),
  registerSmall [8,64,16,48,40,68,70,69,71] mini16 mm16 (by decide +kernel),
  registerSmall [67,48,40,0,8,64,56,70,69] mini27 mm27 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67] mini31 mm31 (by decide +kernel),
  registerSmall [21,65,35,66,49,67,56,69,70] mini26 mm26 (by decide +kernel),
  registerSmall [0,64,14,66,42,67,56,68,70] mini26 mm26 (by decide +kernel),
  registerSmall [64,7,0,28,65,21,42,49,66] mini31 mm31 (by decide +kernel),
  registerSmall [66,42,49,21,28,65,56,68,69] mini22 mm22 (by decide +kernel),
  registerSmall [0,64,14,66,42,67,56,68,70] mini38 mm38 (by decide +kernel),
  registerSmall [64,7,0,28,65,21,42,49,66] mini45 mm45 (by decide +kernel),
  registerSmall [66,42,49,21,28,65,56,68,69] mini9 mm9 (by decide +kernel),
  registerSmall [66,49,42,0,7,64,56,69,68] mini9 mm9 (by decide +kernel),
  registerSmall [7,64,14,49,42,67,69,68,70] mini14 mm14 (by decide +kernel),
  registerSmall [14,64,7,35,28,65,70,68,69] mini42 mm42 (by decide +kernel),
  registerSmall [7,64,14,49,42,67,69,68,70] mini33 mm33 (by decide +kernel),
  registerSmall [64,7,0,28,65,21,42,49,66] mini15 mm15 (by decide +kernel),
  registerSmall [66,42,49,0,64,7,21,28,65,56,68,69] mini36 mm36 (by decide +kernel),
  registerSmall [0,65,9,36,27,66,71,70,72] mini46 mm46 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67] mini5 mm5 (by decide +kernel),
  registerSmall [14,64,7,35,28,65,70,68,69] mini14 mm14 (by decide +kernel),
  registerSmall [0,64,14,66,42,67,56,68,70] mini3 mm3 (by decide +kernel),
  registerSmall [8,64,16,40,32,65,70,69,71] mini46 mm46 (by decide +kernel),
  registerSmall [8,64,16,48,40,68,70,69,71] mini33 mm33 (by decide +kernel),
  registerSmall [64,16,0,24,32,65,40,68,67] mini7 mm7 (by decide +kernel),
  registerSmall [64,8,0,40,48,67,24,66,65] mini8 mm8 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68] mini15 mm15 (by decide +kernel),
  registerSmall [67,48,40,0,8,64,56,70,69] mini0 mm0 (by decide +kernel),
  registerSmall [8,64,16,48,40,68,70,69,71] mini14 mm14 (by decide +kernel),
  registerSmall [0,8,64,16,67,48,40,68,56,70,69,71] mini34 mm34 (by decide +kernel),
  registerSmall [66,49,42,0,7,64,56,69,68] mini0 mm0 (by decide +kernel),
  registerSmall [66,42,49,21,28,65,56,68,69] mini8 mm8 (by decide +kernel),
  registerSmall [28,65,35,42,49,67,68,69,70] mini33 mm33 (by decide +kernel),
  registerSmall [66,42,49,21,28,65,56,68,69] mini0 mm0 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67] mini15 mm15 (by decide +kernel),
  registerSmall [64,7,0,28,65,21,42,49,66] mini18 mm18 (by decide +kernel),
  registerSmall [64,7,0,28,65,21,42,49,66] mini1 mm1 (by decide +kernel),
  registerSmall [21,28,65,35,66,42,49,67,56,68,69,70] mini34 mm34 (by decide +kernel),
  registerSmall [8,64,16,48,40,68,70,69,71] mini44 mm44 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68,69,70,71] mini51 mm51 (by decide +kernel),
  registerSmall [64,0,9,18,36,66,54,71,72] mini0 mm0 (by decide +kernel),
  registerSmall [65,0,9,27,36,66,45,68,69] mini8 mm8 (by decide +kernel),
  registerSmall [65,0,9,27,36,66,45,68,69] mini0 mm0 (by decide +kernel),
  registerSmall [64,0,9,18,36,66,54,71,72] mini8 mm8 (by decide +kernel),
  registerSmall [27,66,18,65,9,64,45,69,67] mini3 mm3 (by decide +kernel),
  registerSmall [18,67,54,27,45,70,36,68,71,66,69,72] mini4 mm4 (by decide +kernel),
  registerSmall [27,36,66,18,65,0,9,64,45,68,69,67] mini13 mm13 (by decide +kernel),
  registerSmall [18,66,27,64,9,65,54,72,70] mini3 mm3 (by decide +kernel),
  registerSmall [18,36,66,27,64,0,9,65,54,71,72,70] mini13 mm13 (by decide +kernel),
  registerSmall [0,8,64,16,67,48,40,68,56,70,69,71] mini13 mm13 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68] mini1 mm1 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68,69,70,71] mini25 mm25 (by decide +kernel),
  registerSmall [0,64,16,67,40,68,56,69,71] mini11 mm11 (by decide +kernel),
  registerSmall [64,8,0,40,48,67,24,66,65] mini0 mm0 (by decide +kernel),
  registerSmall [65,32,24,0,16,64,56,71,69] mini7 mm7 (by decide +kernel),
  registerSmall [64,8,16,32,40,65,48,67,68,69,70,71] mini28 mm28 (by decide +kernel),
  registerSmall [18,66,27,64,9,65,54,72,70] mini11 mm11 (by decide +kernel),
  registerSmall [18,67,54,27,45,70,66,69,72] mini33 mm33 (by decide +kernel),
  registerSmall [66,42,49,21,28,65,56,68,69] mini21 mm21 (by decide +kernel),
  registerSmall [66,42,49,0,64,7,21,28,65,56,68,69] mini52 mm52 (by decide +kernel),
  registerSmall [21,28,65,35,66,42,49,67,56,68,69,70] mini32 mm32 (by decide +kernel),
  registerSmall [0,64,14,66,42,67,56,68,70] mini11 mm11 (by decide +kernel),
  registerSmall [28,65,35,42,49,67,68,69,70] mini44 mm44 (by decide +kernel),
  registerSmall [0,7,64,14,66,49,42,67,56,69,68,70] mini32 mm32 (by decide +kernel),
  registerSmall [0,7,64,14,66,49,42,67,56,69,68,70] mini13 mm13 (by decide +kernel),
  registerSmall [18,67,54,27,45,70,36,68,71,66,69,72] mini23 mm23 (by decide +kernel),
  registerSmall [18,67,54,27,45,70,36,68,71,66,69,72] mini24 mm24 (by decide +kernel),
  registerSmall [64,0,9,18,36,66,54,71,72] mini6 mm6 (by decide +kernel),
  registerSmall [65,0,9,27,36,66,45,68,69] mini7 mm7 (by decide +kernel),
  registerSmall [65,0,9,27,36,66,45,68,69,70,71,72] mini39 mm39 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67] mini1 mm1 (by decide +kernel),
  registerSmall [21,65,35,66,49,67,56,69,70] mini3 mm3 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67] mini18 mm18 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67,68,69,70] mini20 mm20 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67,68,69,70] mini17 mm17 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67,68,69,70] mini25 mm25 (by decide +kernel),
  registerSmall [24,66,56,32,48,69,65,68,71] mini16 mm16 (by decide +kernel),
  registerSmall [8,64,16,40,32,65,70,69,71] mini42 mm42 (by decide +kernel),
  registerSmall [64,8,16,32,40,65,48,67,68] mini7 mm7 (by decide +kernel),
  registerSmall [67,48,40,0,8,64,56,70,69] mini22 mm22 (by decide +kernel),
  registerSmall [64,8,0,40,48,67,24,66,65] mini22 mm22 (by decide +kernel),
  registerSmall [64,24,40,8,66,48,16,32,68,0,65,67] mini52 mm52 (by decide +kernel),
  registerSmall [64,16,0,24,32,65,40,68,67] mini21 mm21 (by decide +kernel),
  registerSmall [40,67,48,69,56,70,24,65,66] mini26 mm26 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68,69,70,71] mini43 mm43 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68,69,70,71] mini30 mm30 (by decide +kernel),
  registerSmall [24,66,56,32,48,69,40,67,70,65,68,71] mini23 mm23 (by decide +kernel),
  registerSmall [24,66,56,32,48,69,40,67,70,65,68,71] mini24 mm24 (by decide +kernel),
  registerSmall [64,8,16,32,40,65,48,67,68,69,70,71] mini39 mm39 (by decide +kernel),
  registerSmall [21,65,35,66,49,67,56,69,70] mini38 mm38 (by decide +kernel),
  registerSmall [14,64,7,35,28,65,70,68,69] mini44 mm44 (by decide +kernel),
  registerSmall [64,0,9,18,36,66,54,71,72] mini7 mm7 (by decide +kernel),
  registerSmall [64,0,9,18,36,66,54,71,72,67,68,69] mini39 mm39 (by decide +kernel),
  registerSmall [21,28,65,35,66,42,49,67,56,68,69,70] mini13 mm13 (by decide +kernel),
  registerSmall [21,65,35,66,49,67,56,69,70] mini11 mm11 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67,68,69,70] mini30 mm30 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67,68,69,70] mini40 mm40 (by decide +kernel),
  registerSmall [64,7,14,28,65,35,42,49,67,68,69,70] mini47 mm47 (by decide +kernel),
  registerSmall [24,66,56,32,48,69,40,67,70,65,68,71] mini29 mm29 (by decide +kernel),
  registerSmall [66,42,49,0,64,7,21,28,65,56,68,69] mini54 mm54 (by decide +kernel),
  registerSmall [66,42,49,21,28,65,56,68,69] mini6 mm6 (by decide +kernel),
  registerSmall [66,49,42,0,7,64,56,69,68] mini7 mm7 (by decide +kernel),
  registerSmall [66,42,49,0,64,7,21,28,65,56,68,69] mini12 mm12 (by decide +kernel),
  registerSmall [66,42,49,0,64,7,21,28,65,56,68,69] mini49 mm49 (by decide +kernel),
  registerSmall [0,24,66,56,64,32,48,69,16,65,68,71] mini32 mm32 (by decide +kernel),
  registerSmall [64,0,16,32,24,65,48,66,68] mini7 mm7 (by decide +kernel),
  registerSmall [0,24,66,56,64,32,48,69,16,65,68,71] mini53 mm53 (by decide +kernel),
  registerSmall [64,16,0,24,32,65,40,68,67] mini6 mm6 (by decide +kernel),
  registerSmall [64,8,0,40,48,67,24,66,65] mini2 mm2 (by decide +kernel),
  registerSmall [64,24,40,8,66,48,16,32,68,0,65,67] mini12 mm12 (by decide +kernel),
  registerSmall [64,24,40,8,66,48,16,32,68,0,65,67] mini49 mm49 (by decide +kernel),
  registerSmall [67,48,40,0,8,64,56,70,69] mini9 mm9 (by decide +kernel),
  registerSmall [65,32,24,0,16,64,56,71,69] mini0 mm0 (by decide +kernel),
  registerSmall [64,24,40,8,66,48,16,32,68,0,65,67] mini54 mm54 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68,69,70,71] mini20 mm20 (by decide +kernel),
  registerSmall [65,32,24,0,16,64,56,71,69] mini6 mm6 (by decide +kernel),
  registerSmall [67,48,40,0,8,64,56,70,69] mini6 mm6 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68] mini18 mm18 (by decide +kernel),
  registerSmall [64,16,0,24,32,65,40,68,67] mini8 mm8 (by decide +kernel),
  registerSmall [64,24,40,8,66,48,16,32,68,0,65,67] mini50 mm50 (by decide +kernel),
  registerSmall [64,16,0,24,32,65,40,68,67] mini0 mm0 (by decide +kernel),
  registerSmall [0,64,16,67,40,68,56,69,71] mini3 mm3 (by decide +kernel),
  registerSmall [0,64,8,65,24,66,56,69,70] mini3 mm3 (by decide +kernel),
  registerSmall [64,8,16,24,66,32,40,48,68,69,70,71] mini17 mm17 (by decide +kernel)]
def miniLibrary := entries.map CertifiedSmall.data
lemma miniLibrary_ok : ∀ t∈miniLibrary,smallerValid t := projectedRegister entries
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av2 : List Nat := [(4581294080 * 2^48 + 255),(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976649215),((4294967295 * 2^48 + 281452070174720) * 2^48 + 240),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976706575)]
def ks2 := proofChildren 2 av2
lemma e2_end : ((ks2).drop 4).all (fun c => !(nopt 3 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e2_0 : ((ks2).drop 0).all (fun c => !(nopt 3 c)) = true := by
  apply all_next _ _ _ 4
  · decide +kernel
  exact e2_end
lemma bank2 : ¬ build bopP uopP M60 4 av2.toFinset := fromChildren (r := 2) (by decide +kernel) (by decide +kernel) e2_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av6 : List Nat := [(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976649215),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 240),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976645120)]
def ks6 := proofChildren 3 av6
lemma e6_end : ((ks6).drop 13).all (fun c => !(nopt 4 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e6_0 : ((ks6).drop 0).all (fun c => !(nopt 4 c)) = true := by
  iterate 1
    apply all_next _ _ _ 12
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  exact e6_end
lemma bank6 : ¬ build bopP uopP M60 5 av6.toFinset := fromChildren (r := 3) (by decide +kernel) (by decide +kernel) e6_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av8 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379760050175),((1179010630 * 2^48 + 77267640647935) * 2^48 + 1099494915840),((1195853639 * 2^48 + 78371464085759) * 2^48 + 1099511627775),((2560137368 * 2^48 + 167781162549503) * 2^48 + 281470698455040),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks8 := proofChildren 4 av8
lemma e8_end : ((ks8).drop 48).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e8_0 : ((ks8).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 12
    apply all_next _ _ _ 4
    · decide +kernel
  exact e8_end
lemma bank8 : ¬ build bopP uopP M60 6 av8.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e8_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av11 : List Nat := [((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3432591972 * 2^48 + 221633839955967) * 2^48 + 281440885391487),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks11 := proofChildren 3 av11
lemma e11_end : ((ks11).drop 8).all (fun c => !(nopt 4 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e11_0 : ((ks11).drop 0).all (fun c => !(nopt 4 c)) = true := by
  apply all_next _ _ _ 8
  · decide +kernel
  exact e11_end
lemma bank11 : ¬ build bopP uopP M60 5 av11.toFinset := fromChildren (r := 3) (by decide +kernel) (by decide +kernel) e11_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av12 : List Nat := [(4581294080 * 2^48 + 255),(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976648960),(13743947775 * 2^48 + 281474976710400),(18325176320 * 2^48 + 61455),((4294967295 * 2^48 + 281452070174720) * 2^48 + 240),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976645120)]
def ks12 := proofChildren 4 av12
lemma e12_end : ((ks12).drop 23).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e12_0 : ((ks12).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 5
    apply all_next _ _ _ 4
    · decide +kernel
  apply all_next _ _ _ 3
  · decide +kernel
  exact e12_end
lemma bank12 : ¬ build bopP uopP M60 6 av12.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e12_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av13 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((239543185 * 2^48 + 220883494502399) * 2^48 + 246290738577408),((247948209 * 2^48 + 238510107525119) * 2^48 + 246290738839551),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((3374617161 * 2^48 + 40210710921216) * 2^48 + 261632),((4038614062 * 2^48 + 25338256228351) * 2^48 + 246359189880832)]
def ks13 := proofChildren 5 av13
lemma e13_end : ((ks13).drop 50).all (fun c => !(nopt 6 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e13_0 : ((ks13).drop 0).all (fun c => !(nopt 6 c)) = true := by
  iterate 12
    apply all_next _ _ _ 4
    · decide +kernel
  apply all_next _ _ _ 2
  · decide +kernel
  exact e13_end
lemma bank13 : ¬ build bopP uopP M60 7 av13.toFinset := fromChildren (r := 5) (by decide +kernel) (by decide +kernel) e13_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av14 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 281474976645120),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks14 := proofChildren 6 av14
def kH14 : List Nat := [1,2,3,0,0,1,0,1,4,5,6,1,1,5,2,3,2,7,2,0,2,5,5,2,0,0,5,3,3,5,2,3,8,2,5,5,6,0,0,0,5,6,5,4,5,3,6,0,5,0,0,0,0,9,0,10,6,0,2,11,6,0,6,4,0,6,12,0,0,11,0,0,0,4,0,0,6,11,11,12,13,0,12,4,14,4,12,15,6,12]
def gS14 := ks14.zip kH14
lemma e14_end : (gS14.drop 90).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_88 : (gS14.drop 88).all (guided 7 miniLibrary) = true := by
  iterate 2
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_80 : (gS14.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_72 : (gS14.drop 72).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_64 : (gS14.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_56 : (gS14.drop 56).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_48 : (gS14.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_40 : (gS14.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_32 : (gS14.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_24 : (gS14.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_16 : (gS14.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_8 : (gS14.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14_0 : (gS14.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e14_8
lemma bank14 : ¬ build bopP uopP M60 8 av14.toFinset := fromGuided (r:=6) miniLibrary_ok kH14 (by decide +kernel) (by decide +kernel) (by decide +kernel) e14_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av15 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3432591972 * 2^48 + 221633839955967) * 2^48 + 281440885391487),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks15 := proofChildren 4 av15
lemma e15_end : ((ks15).drop 13).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e15_0 : ((ks15).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 3
    apply all_next _ _ _ 4
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  exact e15_end
lemma bank15 : ¬ build bopP uopP M60 6 av15.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e15_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av16 : List Nat := [((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3432591972 * 2^48 + 221633839890687) * 2^48 + 281440619053056),((3720050413 * 2^48 + 241580885475583) * 2^48 + 281474710372351),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks16 := proofChildren 4 av16
lemma e16_end : ((ks16).drop 37).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e16_0 : ((ks16).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 9
    apply all_next _ _ _ 4
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  exact e16_end
lemma bank16 : ¬ build bopP uopP M60 6 av16.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e16_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av17 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((37822608 * 2^48 + 79319758667712) * 2^48 + 133955584),((277365794 * 2^48 + 18728276328511) * 2^48 + 246359189880832),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((3374617161 * 2^48 + 40210710921216) * 2^48 + 35184372088320),((4030209038 * 2^48 + 7711643205568) * 2^48 + 0)]
def ks17 := proofChildren 6 av17
def kH17 : List Nat := [16,17,18,19,20,20,21,22,19,16,16,23,19,0,19,20,24,20,17,25,24,0,23,0,24,24,0,16,20,20,20,17,20,26,23,0,16,21,16,23,16,21,23,0,23,0,23,23,0,20,0,0,0,27,0,0,28,29,30,0,28,17,27,21,28,23,0,31,0,27,32,28,27,28,0,28,0,33,28,0,27,34,28,27,0,0,0,27,35,0,27]
def gS17 := ks17.zip kH17
lemma e17_end : (gS17.drop 91).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_88 : (gS17.drop 88).all (guided 7 miniLibrary) = true := by
  iterate 3
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_80 : (gS17.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_72 : (gS17.drop 72).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_64 : (gS17.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_56 : (gS17.drop 56).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_48 : (gS17.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_40 : (gS17.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_32 : (gS17.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_24 : (gS17.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_16 : (gS17.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_8 : (gS17.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e17_0 : (gS17.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e17_8
lemma bank17 : ¬ build bopP uopP M60 8 av17.toFinset := fromGuided (r:=6) miniLibrary_ok kH17 (by decide +kernel) (by decide +kernel) (by decide +kernel) e17_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av19 : List Nat := [((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379760050175),((1179010630 * 2^48 + 77267640647935) * 2^48 + 1099494915840),((3115956665 * 2^48 + 204207335997695) * 2^48 + 281474976710655),((3739147998 * 2^48 + 245048803197183) * 2^48 + 281474976710400),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks19 := proofChildren 3 av19
lemma e19_end : ((ks19).drop 3).all (fun c => !(nopt 4 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e19_0 : ((ks19).drop 0).all (fun c => !(nopt 4 c)) = true := by
  apply all_next _ _ _ 3
  · decide +kernel
  exact e19_end
lemma bank19 : ¬ build bopP uopP M60 5 av19.toFinset := fromChildren (r := 3) (by decide +kernel) (by decide +kernel) e19_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av20 : List Nat := [((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((862375323 * 2^48 + 59841136754943) * 2^48 + 281474976710655),((3432591972 * 2^48 + 221633839890687) * 2^48 + 281440619053056),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks20 := proofChildren 3 av20
lemma e20_end : ((ks20).drop 7).all (fun c => !(nopt 4 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e20_0 : ((ks20).drop 0).all (fun c => !(nopt 4 c)) = true := by
  apply all_next _ _ _ 7
  · decide +kernel
  exact e20_end
lemma bank20 : ¬ build bopP uopP M60 5 av20.toFinset := fromChildren (r := 3) (by decide +kernel) (by decide +kernel) e20_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av21 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3432591972 * 2^48 + 221633839890687) * 2^48 + 281440619053056),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks21 := proofChildren 5 av21
def kH21 : List Nat := [36,37,0,38,39,40,39,0,39,41,39,39,37,37,41,37,36,37,37,37,36,42,41,0,36,0,0,43,37,0,0,0,0,37,41,37]
def gS21 := ks21.zip kH21
lemma e21_end : (gS21.drop 36).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e21_32 : (gS21.drop 32).all (guided 6 miniLibrary) = true := by
  iterate 4
    apply all_next _ _ _ 1
    · decide +kernel
  exact e21_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e21_16 : (gS21.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e21_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e21_0 : (gS21.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e21_16
lemma bank21 : ¬ build bopP uopP M60 7 av21.toFinset := fromGuided (r:=5) miniLibrary_ok kH21 (by decide +kernel) (by decide +kernel) (by decide +kernel) e21_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av22 : List Nat := [(4581294080 * 2^48 + 255),(9162588160 * 2^48 + 65280),(4581359615 * 2^48 + 281474976648960),(13743947775 * 2^48 + 281474976710400),((4294967295 * 2^48 + 281452070174720) * 2^48 + 240),((4294967295 * 2^48 + 281461232828415) * 2^48 + 281474976706575)]
def ks22 := proofChildren 3 av22
lemma e22_end : ((ks22).drop 9).all (fun c => !(nopt 4 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e22_0 : ((ks22).drop 0).all (fun c => !(nopt 4 c)) = true := by
  apply all_next _ _ _ 9
  · decide +kernel
  exact e22_end
lemma bank22 : ¬ build bopP uopP M60 5 av22.toFinset := fromChildren (r := 3) (by decide +kernel) (by decide +kernel) e22_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av23 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((37822608 * 2^48 + 79319758667712) * 2^48 + 133955584),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((3374617161 * 2^48 + 40210710921216) * 2^48 + 35184372088320),((4038614062 * 2^48 + 25338256228351) * 2^48 + 246359189880832)]
def ks23 := proofChildren 6 av23
def kH23 : List Nat := [0,0,34,27,44,44,0,0,45,0,0,28,0,0,0,34,34,27,44,44,0,0,0,16,28,0,27,0,34,44,34,28,34,34,28,34,34,34,28,34,44,27,44,27,44,0,0,0,27,0,0,0]
def gS23 := ks23.zip kH23
lemma e23_end : (gS23.drop 52).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e23_48 : (gS23.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 4
    apply all_next _ _ _ 1
    · decide +kernel
  exact e23_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e23_32 : (gS23.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e23_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e23_16 : (gS23.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e23_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e23_0 : (gS23.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e23_16
lemma bank23 : ¬ build bopP uopP M60 8 av23.toFinset := fromGuided (r:=6) miniLibrary_ok kH23 (by decide +kernel) (by decide +kernel) (by decide +kernel) e23_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av24 : List Nat := [((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((862375323 * 2^48 + 59841136754943) * 2^48 + 281474976710655),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks24 := proofChildren 3 av24
lemma e24_end : ((ks24).drop 7).all (fun c => !(nopt 4 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e24_0 : ((ks24).drop 0).all (fun c => !(nopt 4 c)) = true := by
  apply all_next _ _ _ 7
  · decide +kernel
  exact e24_end
lemma bank24 : ¬ build bopP uopP M60 5 av24.toFinset := fromChildren (r := 3) (by decide +kernel) (by decide +kernel) e24_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av25 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((37822608 * 2^48 + 79319758667712) * 2^48 + 133955584),((277365794 * 2^48 + 18728276328511) * 2^48 + 246359189880832),((4097449230 * 2^48 + 148724547387328) * 2^48 + 35115652612607),((4248739663 * 2^48 + 184528605085632) * 2^48 + 35115652874239)]
def ks25 := proofChildren 5 av25
lemma e25_end : ((ks25).drop 17).all (fun c => !(nopt 6 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e25_0 : ((ks25).drop 0).all (fun c => !(nopt 6 c)) = true := by
  iterate 4
    apply all_next _ _ _ 4
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  exact e25_end
lemma bank25 : ¬ build bopP uopP M60 7 av25.toFinset := fromChildren (r := 5) (by decide +kernel) (by decide +kernel) e25_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av27 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379743272960),((1179010630 * 2^48 + 77267640647935) * 2^48 + 1099494915840),((1195853639 * 2^48 + 78371464085759) * 2^48 + 1099511627775),((2560137368 * 2^48 + 167781162549503) * 2^48 + 281470698455040),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks27 := proofChildren 5 av27
def kH27 : List Nat := [46,47,0,48,49,0,49,50,49,51,49,49,47,47,51,47,50,47,47,46,52,51,0,50,0,0,53,47,0,0,50,47,51,47,0,49,0,0,49,0,46,0,0,0,0,0,0,0,0,0,50,50]
def gS27 := ks27.zip kH27
lemma e27_end : (gS27.drop 52).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e27_48 : (gS27.drop 48).all (guided 6 miniLibrary) = true := by
  iterate 4
    apply all_next _ _ _ 1
    · decide +kernel
  exact e27_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e27_32 : (gS27.drop 32).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e27_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e27_16 : (gS27.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e27_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e27_0 : (gS27.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e27_16
lemma bank27 : ¬ build bopP uopP M60 7 av27.toFinset := fromGuided (r:=5) miniLibrary_ok kH27 (by decide +kernel) (by decide +kernel) (by decide +kernel) e27_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av29 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095233437695),((1027423549 * 2^48 + 67333229772799) * 2^48 + 1099511627775),((1549556828 * 2^48 + 101551756345343) * 2^48 + 280379743338495),((2459079314 * 2^48 + 161158221922304) * 2^48 + 16711680),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks29 := proofChildren 4 av29
lemma e29_end : ((ks29).drop 20).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e29_0 : ((ks29).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 5
    apply all_next _ _ _ 4
    · decide +kernel
  exact e29_end
lemma bank29 : ¬ build bopP uopP M60 6 av29.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e29_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av30 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((101058054 * 2^48 + 6622940626944) * 2^48 + 1099494850560),((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379760050175),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((2560137368 * 2^48 + 167781162549503) * 2^48 + 281470698455040),((2576980377 * 2^48 + 168884985987327) * 2^48 + 281470698520575),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks30 := proofChildren 5 av30
def kH30 : List Nat := [54,55,55,0,55,0,48,55,56,56,57,55,55,54,0,56,57,0,58,54,59,54,56,57,0,0,0,59,57,56,0,56,56,57,59,56,54,54,54,60,57,56,56,54,56,61,49,56,60,62,0,60,0,0,0,56,0,57,0,0,54,0,58,0,60,0,0,56,56,0,56,56,56,0,57,0,56,49,60]
def gS30 := ks30.zip kH30
lemma e30_end : (gS30.drop 79).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e30_64 : (gS30.drop 64).all (guided 6 miniLibrary) = true := by
  iterate 15
    apply all_next _ _ _ 1
    · decide +kernel
  exact e30_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e30_48 : (gS30.drop 48).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e30_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e30_32 : (gS30.drop 32).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e30_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e30_16 : (gS30.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e30_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e30_0 : (gS30.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e30_16
lemma bank30 : ¬ build bopP uopP M60 7 av30.toFinset := fromGuided (r:=5) miniLibrary_ok kH30 (by decide +kernel) (by decide +kernel) (by decide +kernel) e30_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av31 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 281474976645120),((4092851187 * 2^48 + 268229095456512) * 2^48 + 281474976710655)]
def ks31 := proofChildren 5 av31
def kH31 : List Nat := [63,0,0,0,63,63,8,8,63,8,63,63,8,63,63,63,63,63,0,0,0,0,11]
def gS31 := ks31.zip kH31
lemma e31_end : (gS31.drop 23).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e31_0 : (gS31.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 5
    apply all_next _ _ _ 4
    · decide +kernel
  apply all_next _ _ _ 3
  · decide +kernel
  exact e31_end
lemma bank31 : ¬ build bopP uopP M60 7 av31.toFinset := fromGuided (r:=5) miniLibrary_ok kH31 (by decide +kernel) (by decide +kernel) (by decide +kernel) e31_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av33 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 16711680),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks33 := proofChildren 7 av33
def kH33 : List Nat := [0,0,64,65,0,0,0,0,0,66,67,68,6,0,0,67,0,0,64,65,6,0,66,4,6,0,0,0,6,0,67,64,0,0,65,65,0,0,0,66,0,0,67,67,6,0,0,0,0,67,65,65,67,65,65,67,66,64,67,0,66,0,0,67,67,67,67,66,0,67,67,66,66,69,0,67,67]
def gS33 := ks33.zip kH33
lemma e33_end : (gS33.drop 77).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_72 : (gS33.drop 72).all (guided 8 miniLibrary) = true := by
  iterate 5
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_64 : (gS33.drop 64).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_56 : (gS33.drop 56).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_48 : (gS33.drop 48).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_40 : (gS33.drop 40).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_32 : (gS33.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_24 : (gS33.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_16 : (gS33.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_8 : (gS33.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e33_0 : (gS33.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e33_8
lemma bank33 : ¬ build bopP uopP M60 9 av33.toFinset := fromGuided (r:=7) miniLibrary_ok kH33 (by decide +kernel) (by decide +kernel) (by decide +kernel) e33_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av34 : List Nat := [((202911840 * 2^48 + 212768486326527) * 2^48 + 277076930199552),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((862375323 * 2^48 + 59841136754943) * 2^48 + 281474976710655),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks34 := proofChildren 4 av34
lemma e34_end : ((ks34).drop 17).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e34_0 : ((ks34).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 1
    apply all_next _ _ _ 12
    · decide +kernel
  apply all_next _ _ _ 5
  · decide +kernel
  exact e34_end
lemma bank34 : ¬ build bopP uopP M60 6 av34.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e34_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av35 : List Nat := [((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3432591972 * 2^48 + 221633839955967) * 2^48 + 281440885391487),((4092055455 * 2^48 + 68706490384383) * 2^48 + 281474976710655)]
def ks35 := proofChildren 2 av35
lemma e35_end : ((ks35).drop 4).all (fun c => !(nopt 3 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e35_0 : ((ks35).drop 0).all (fun c => !(nopt 3 c)) = true := by
  apply all_next _ _ _ 4
  · decide +kernel
  exact e35_end
lemma bank35 : ¬ build bopP uopP M60 4 av35.toFinset := fromChildren (r := 2) (by decide +kernel) (by decide +kernel) e35_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av36 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 16711680),((3789677025 * 2^48 + 248360273575935) * 2^48 + 1095216660480),((3823363043 * 2^48 + 250567920451583) * 2^48 + 281474959933440)]
def ks36 := proofChildren 6 av36
def kH36 : List Nat := [0,0,64,65,66,70,71,70,0,70,0,0,0,0,64,65,66,67,0,13,0,0,0,64,72,0,65,65,66,0,67,0,73,0,0,0,0,65,67,65,65,66,65,67,67,66,67,66,0,0,0,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,0,0,0,64,0,0,0,66,0,0,0]
def gS36 := ks36.zip kH36
lemma e36_end : (gS36.drop 81).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e36_80 : (gS36.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 1
    apply all_next _ _ _ 1
    · decide +kernel
  exact e36_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e36_64 : (gS36.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e36_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e36_48 : (gS36.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e36_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e36_32 : (gS36.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e36_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e36_16 : (gS36.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e36_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e36_0 : (gS36.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e36_16
lemma bank36 : ¬ build bopP uopP M60 8 av36.toFinset := fromGuided (r:=6) miniLibrary_ok kH36 (by decide +kernel) (by decide +kernel) (by decide +kernel) e36_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av37 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((37822608 * 2^48 + 79319758667712) * 2^48 + 133955584),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((3374617161 * 2^48 + 40210710921216) * 2^48 + 35184372088320),((4038614062 * 2^48 + 25338256228351) * 2^48 + 246359189880832),((4055424110 * 2^48 + 60591482273791) * 2^48 + 281474976448512)]
def ks37 := proofChildren 5 av37
lemma e37_end : ((ks37).drop 21).all (fun c => !(nopt 6 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e37_0 : ((ks37).drop 0).all (fun c => !(nopt 6 c)) = true := by
  iterate 5
    apply all_next _ _ _ 4
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  exact e37_end
lemma bank37 : ¬ build bopP uopP M60 7 av37.toFinset := fromChildren (r := 5) (by decide +kernel) (by decide +kernel) e37_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av38 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((101058054 * 2^48 + 6622940626944) * 2^48 + 1099494850560),((404232216 * 2^48 + 26491762508031) * 2^48 + 280375465082880),((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379760050175),((656877351 * 2^48 + 43049114075136) * 2^48 + 281474976710655),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((2425393296 * 2^48 + 158950575046656) * 2^48 + 1095233372160),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks38 := proofChildren 6 av38
def kH38 : List Nat := [74,75,0,55,0,55,75,55,75,48,55,74,75,57,59,55,57,76,74,0,74,57,74,57,77,57,78,74,55,57,74,79,0,74,55,80,0,59,75,74,57,55,0,0,59,74,75,74,74,57,55,55,61,60,79,0,75,81,57,79,82,79,0,0,61,0,49,61,81,0,60,0,56,60,79,83,0,0,0,84,81,0,85,79,0,0,0,55,0,55,0,55,0,55,0,0,0,0,57,0,78,0,55,0,0,86,55,0,0,0,75,0,55,55,57,55,0,57,0,55,87,0,61,0,0,0,0,79,0,85]
def gS38 := ks38.zip kH38
lemma e38_end : (gS38.drop 130).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_128 : (gS38.drop 128).all (guided 7 miniLibrary) = true := by
  iterate 2
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_120 : (gS38.drop 120).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_112 : (gS38.drop 112).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_104 : (gS38.drop 104).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_96 : (gS38.drop 96).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_88 : (gS38.drop 88).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_80 : (gS38.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_72 : (gS38.drop 72).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_64 : (gS38.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_56 : (gS38.drop 56).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_48 : (gS38.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_40 : (gS38.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_32 : (gS38.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_24 : (gS38.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_16 : (gS38.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_8 : (gS38.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e38_0 : (gS38.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e38_8
lemma bank38 : ¬ build bopP uopP M60 8 av38.toFinset := fromGuided (r:=6) miniLibrary_ok kH38 (by decide +kernel) (by decide +kernel) (by decide +kernel) e38_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av39 : List Nat := [((202911840 * 2^48 + 212768486326527) * 2^48 + 277076930199552),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks39 := proofChildren 5 av39
def kH39 : List Nat := [0,0,0,88,88,89,0,90,0,0,38,0,91,91,91,89,88,90,88,88,91,91,0,91,90,0,89,91,89,0,91,90,91,90,0,91,0,91,88]
def gS39 := ks39.zip kH39
lemma e39_end : (gS39.drop 39).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e39_32 : (gS39.drop 32).all (guided 6 miniLibrary) = true := by
  iterate 7
    apply all_next _ _ _ 1
    · decide +kernel
  exact e39_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e39_16 : (gS39.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e39_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e39_0 : (gS39.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e39_16
lemma bank39 : ¬ build bopP uopP M60 7 av39.toFinset := fromGuided (r:=5) miniLibrary_ok kH39 (by decide +kernel) (by decide +kernel) (by decide +kernel) e39_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av40 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks40 := proofChildren 5 av40
def kH40 : List Nat := [36,92,0,0,92,0,92,93,92,0,94,92,94,36,0,93,0,36,0,94,94,36,94,93,0,94,0,0,94,93,94,93,0,94,0,92]
def gS40 := ks40.zip kH40
lemma e40_end : (gS40.drop 36).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e40_32 : (gS40.drop 32).all (guided 6 miniLibrary) = true := by
  iterate 4
    apply all_next _ _ _ 1
    · decide +kernel
  exact e40_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e40_16 : (gS40.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e40_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e40_0 : (gS40.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e40_16
lemma bank40 : ¬ build bopP uopP M60 7 av40.toFinset := fromGuided (r:=5) miniLibrary_ok kH40 (by decide +kernel) (by decide +kernel) (by decide +kernel) e40_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av41 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3432591972 * 2^48 + 221633839955967) * 2^48 + 281440885391487),((4075146135 * 2^48 + 50975783190526) * 2^48 + 4398044430208)]
def ks41 := proofChildren 4 av41
lemma e41_end : ((ks41).drop 27).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e41_0 : ((ks41).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 6
    apply all_next _ _ _ 4
    · decide +kernel
  apply all_next _ _ _ 3
  · decide +kernel
  exact e41_end
lemma bank41 : ¬ build bopP uopP M60 6 av41.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e41_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av42 : List Nat := [134217727,((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((46227632 * 2^48 + 96946371690432) * 2^48 + 134217727),((277365794 * 2^48 + 18728276328511) * 2^48 + 246359189880832),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((3374617161 * 2^48 + 40210710921216) * 2^48 + 35184372088320),((4030209038 * 2^48 + 7711643205568) * 2^48 + 0)]
def ks42 := proofChildren 4 av42
lemma e42_end : ((ks42).drop 12).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e42_0 : ((ks42).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 1
    apply all_next _ _ _ 12
    · decide +kernel
  exact e42_end
lemma bank42 : ¬ build bopP uopP M60 6 av42.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e42_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av43 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 16256),((3432591972 * 2^48 + 221633839955967) * 2^48 + 281440885391487),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks43 := proofChildren 5 av43
def kH43 : List Nat := [95,0,95,0,95,96,0,96,0,96,0,0,97,98,99,0,0,100,101,0,100,100,100]
def gS43 := ks43.zip kH43
lemma e43_end : (gS43.drop 23).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e43_16 : (gS43.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 7
    apply all_next _ _ _ 1
    · decide +kernel
  exact e43_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e43_0 : (gS43.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e43_16
lemma bank43 : ¬ build bopP uopP M60 7 av43.toFinset := fromGuided (r:=5) miniLibrary_ok kH43 (by decide +kernel) (by decide +kernel) (by decide +kernel) e43_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av44 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 281474976645120),((2475922323 * 2^48 + 162262045360128) * 2^48 + 281474976710655),((4076008178 * 2^48 + 267125272018688) * 2^48 + 281474976645120)]
def ks44 := proofChildren 5 av44
def kH44 : List Nat := [0,0,0,0,63,3,7,5,0,0,6,3,3,63,0,5,0,0,0,0,0,6,0,0,0,0,0,0,0,0,6,0,6,0,5,63]
def gS44 := ks44.zip kH44
lemma e44_end : (gS44.drop 36).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e44_0 : (gS44.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 9
    apply all_next _ _ _ 4
    · decide +kernel
  exact e44_end
lemma bank44 : ¬ build bopP uopP M60 7 av44.toFinset := fromGuided (r:=5) miniLibrary_ok kH44 (by decide +kernel) (by decide +kernel) (by decide +kernel) e44_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av45 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((239543185 * 2^48 + 220883494502399) * 2^48 + 246290738577408),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((3374617161 * 2^48 + 40210710921216) * 2^48 + 261632),((4038614062 * 2^48 + 25338256228351) * 2^48 + 246359189880832),((4269752223 * 2^48 + 228595137642495) * 2^48 + 246290738577408)]
def ks45 := proofChildren 5 av45
lemma e45_end : ((ks45).drop 47).all (fun c => !(nopt 6 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e45_0 : ((ks45).drop 0).all (fun c => !(nopt 6 c)) = true := by
  iterate 11
    apply all_next _ _ _ 4
    · decide +kernel
  apply all_next _ _ _ 3
  · decide +kernel
  exact e45_end
lemma bank45 : ¬ build bopP uopP M60 7 av45.toFinset := fromChildren (r := 5) (by decide +kernel) (by decide +kernel) e45_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av46 : List Nat := [((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((46227632 * 2^48 + 96946371690432) * 2^48 + 134217727),((277365794 * 2^48 + 18728276328511) * 2^48 + 246359189880832),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((3374617161 * 2^48 + 40210710921216) * 2^48 + 35184372088320),((4047019086 * 2^48 + 42964869251008) * 2^48 + 35184371826688)]
def ks46 := proofChildren 5 av46
def kH46 : List Nat := [102,0,0,102,0,102,0,0,102,0,0,0,0,0,0,0,0,0,26,102,102,0,0,0,0,0,0,0,0,0,0,0,18,0]
def gS46 := ks46.zip kH46
lemma e46_end : (gS46.drop 34).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e46_32 : (gS46.drop 32).all (guided 6 miniLibrary) = true := by
  iterate 2
    apply all_next _ _ _ 1
    · decide +kernel
  exact e46_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e46_16 : (gS46.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e46_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e46_0 : (gS46.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e46_16
lemma bank46 : ¬ build bopP uopP M60 7 av46.toFinset := fromGuided (r:=5) miniLibrary_ok kH46 (by decide +kernel) (by decide +kernel) (by decide +kernel) e46_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av47 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((202911840 * 2^48 + 212768486326527) * 2^48 + 277076930199552),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks47 := proofChildren 6 av47
def kH47 : List Nat := [39,89,103,89,0,39,0,89,89,39,89,42,39,42,36,0,0,103,36,89,0,36,0,41,40,0,42,42,42,103,41,103,103,42,104,36,42,89,0,42,89,0,42,41,42,105,0,42,41,42,103]
def gS47 := ks47.zip kH47
lemma e47_end : (gS47.drop 51).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e47_48 : (gS47.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 3
    apply all_next _ _ _ 1
    · decide +kernel
  exact e47_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e47_40 : (gS47.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e47_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e47_32 : (gS47.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e47_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e47_24 : (gS47.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e47_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e47_16 : (gS47.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e47_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e47_8 : (gS47.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e47_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e47_0 : (gS47.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e47_8
lemma bank47 : ¬ build bopP uopP M60 8 av47.toFinset := fromGuided (r:=6) miniLibrary_ok kH47 (by decide +kernel) (by decide +kernel) (by decide +kernel) e47_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av48 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 281474976645120),((2475922323 * 2^48 + 162262045360128) * 2^48 + 281474976710655),((3806520034 * 2^48 + 249464097013504) * 2^48 + 281474959933440)]
def ks48 := proofChildren 5 av48
def kH48 : List Nat := [0,0,0,63,0,106,106,106,0,106,4,0,106,6,106,106,63,0,4,6,0,6,0,0,0,4,0,63]
def gS48 := ks48.zip kH48
lemma e48_end : (gS48.drop 28).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e48_0 : (gS48.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 7
    apply all_next _ _ _ 4
    · decide +kernel
  exact e48_end
lemma bank48 : ¬ build bopP uopP M60 7 av48.toFinset := fromGuided (r:=5) miniLibrary_ok kH48 (by decide +kernel) (by decide +kernel) (by decide +kernel) e48_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av49 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((101058054 * 2^48 + 6622940626944) * 2^48 + 1099494850560),((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379743272960),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((2560137368 * 2^48 + 167781162549503) * 2^48 + 281470698455040),((2576980377 * 2^48 + 168884985987327) * 2^48 + 281470698520575),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks49 := proofChildren 6 av49
def kH49 : List Nat := [56,107,54,54,78,56,0,56,50,108,109,56,56,110,51,111,107,51,111,50,0,111,56,56,109,111,110,110,110,50,110,112,109,108,56,50,0,109,113,110,50,56,109,56,110,109,110,0,0,56,0,56,56,0,0,0,56,0,109,109,0,107,0,58,0,0,0,56,56,50,56,56,56,0,109,51]
def gS49 := ks49.zip kH49
lemma e49_end : (gS49.drop 76).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_72 : (gS49.drop 72).all (guided 7 miniLibrary) = true := by
  iterate 4
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_64 : (gS49.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_56 : (gS49.drop 56).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_48 : (gS49.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_40 : (gS49.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_32 : (gS49.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_24 : (gS49.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_16 : (gS49.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_8 : (gS49.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e49_0 : (gS49.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e49_8
lemma bank49 : ¬ build bopP uopP M60 8 av49.toFinset := fromGuided (r:=6) miniLibrary_ok kH49 (by decide +kernel) (by decide +kernel) (by decide +kernel) e49_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av50 : List Nat := [1099494850560,((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379760050175),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((2560137368 * 2^48 + 167781162549503) * 2^48 + 281470698455040),((3115956665 * 2^48 + 204207335997695) * 2^48 + 281474976710655),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks50 := proofChildren 4 av50
lemma e50_end : ((ks50).drop 13).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e50_0 : ((ks50).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 1
    apply all_next _ _ _ 12
    · decide +kernel
  apply all_next _ _ _ 1
  · decide +kernel
  exact e50_end
lemma bank50 : ¬ build bopP uopP M60 6 av50.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e50_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av51 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((490370281 * 2^48 + 232715531976703) * 2^48 + 277111289937919),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks51 := proofChildren 4 av51
lemma e51_end : ((ks51).drop 59).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e51_48 : ((ks51).drop 48).all (fun c => !(nopt 5 c)) = true := by
  iterate 11
    apply all_next _ _ _ 1
    · decide +kernel
  exact e51_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e51_32 : ((ks51).drop 32).all (fun c => !(nopt 5 c)) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e51_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e51_16 : ((ks51).drop 16).all (fun c => !(nopt 5 c)) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e51_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e51_0 : ((ks51).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e51_16
lemma bank51 : ¬ build bopP uopP M60 6 av51.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e51_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av52 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((3432591972 * 2^48 + 221633839955967) * 2^48 + 281440885391487),((4075146135 * 2^48 + 50975783190526) * 2^48 + 4398044430208)]
def ks52 := proofChildren 3 av52
lemma e52_end : ((ks52).drop 14).all (fun c => !(nopt 4 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e52_0 : ((ks52).drop 0).all (fun c => !(nopt 4 c)) = true := by
  iterate 1
    apply all_next _ _ _ 12
    · decide +kernel
  apply all_next _ _ _ 2
  · decide +kernel
  exact e52_end
lemma bank52 : ¬ build bopP uopP M60 5 av52.toFinset := fromChildren (r := 3) (by decide +kernel) (by decide +kernel) e52_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av53 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 16256),((3432591972 * 2^48 + 221633839890687) * 2^48 + 281440619053056),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks53 := proofChildren 6 av53
def kH53 : List Nat := [114,115,116,115,38,117,0,117,115,117,41,117,117,118,41,99,41,114,41,40,114,0,114,41,114,114,118,118,118,99,118,118,97,119,120,0,0,0,119,43,118,0,0,119,121,118,41,118]
def gS53 := ks53.zip kH53
lemma e53_end : (gS53.drop 48).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e53_32 : (gS53.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e53_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e53_16 : (gS53.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e53_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e53_0 : (gS53.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e53_16
lemma bank53 : ¬ build bopP uopP M60 8 av53.toFinset := fromGuided (r:=6) miniLibrary_ok kH53 (by decide +kernel) (by decide +kernel) (by decide +kernel) e53_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av54 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((3432591972 * 2^48 + 221633839955967) * 2^48 + 281440885391487),((4075146135 * 2^48 + 50975783190526) * 2^48 + 16256)]
def ks54 := proofChildren 4 av54
lemma e54_end : ((ks54).drop 10).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e54_0 : ((ks54).drop 0).all (fun c => !(nopt 5 c)) = true := by
  apply all_next _ _ _ 10
  · decide +kernel
  exact e54_end
lemma bank54 : ¬ build bopP uopP M60 6 av54.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e54_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av55 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((101058054 * 2^48 + 6622940626944) * 2^48 + 1099494850560),((404232216 * 2^48 + 26491762508031) * 2^48 + 280375465082880),((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379760050175),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((4042322160 * 2^48 + 264917625143040) * 2^48 + 1095233372160)]
def ks55 := proofChildren 6 av55
def kH55 : List Nat := [85,85,0,0,122,0,0,79,0,0,55,79,0,85,122,123,85,0,122,122,85,122,85,85,122,85,122,0,0,0,0,0,0,79,0,122,0,0,122,0,79,0,0,0,0,0]
def gS55 := ks55.zip kH55
lemma e55_end : (gS55.drop 46).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e55_32 : (gS55.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 14
    apply all_next _ _ _ 1
    · decide +kernel
  exact e55_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e55_16 : (gS55.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e55_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e55_0 : (gS55.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e55_16
lemma bank55 : ¬ build bopP uopP M60 8 av55.toFinset := fromGuided (r:=6) miniLibrary_ok kH55 (by decide +kernel) (by decide +kernel) (by decide +kernel) e55_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av56 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((37822608 * 2^48 + 79319758667712) * 2^48 + 133955584),((277365794 * 2^48 + 18728276328511) * 2^48 + 246359189880832),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((3374617161 * 2^48 + 40210710921216) * 2^48 + 261632),((4030209038 * 2^48 + 7711643205568) * 2^48 + 0)]
def ks56 := proofChildren 7 av56
def kH56 : List Nat := [0,124,125,0,0,126,126,127,0,0,124,124,128,0,129,0,0,126,0,124,125,126,127,124,128,0,0,0,0,0,0,0,126,125,130,124,126,126,124,127,127,127,0,124,0,131,127,0,124,0,124,126,126,126,126,126,125,125,124,124,125,132,124,126,126,0,0,125,0,0,126,128,125,0,0,126,126]
def gS56 := ks56.zip kH56
lemma e56_end : (gS56.drop 77).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_72 : (gS56.drop 72).all (guided 8 miniLibrary) = true := by
  iterate 5
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_64 : (gS56.drop 64).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_56 : (gS56.drop 56).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_48 : (gS56.drop 48).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_40 : (gS56.drop 40).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_32 : (gS56.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_24 : (gS56.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_16 : (gS56.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_8 : (gS56.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e56_0 : (gS56.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e56_8
lemma bank56 : ¬ build bopP uopP M60 9 av56.toFinset := fromGuided (r:=7) miniLibrary_ok kH56 (by decide +kernel) (by decide +kernel) (by decide +kernel) e56_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av57 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((101058054 * 2^48 + 6622940626944) * 2^48 + 1099494850560),((404232216 * 2^48 + 26491762508031) * 2^48 + 280375465082880),((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379743272960),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((4042322160 * 2^48 + 264917625143040) * 2^48 + 1095233372160)]
def ks57 := proofChildren 7 av57
def kH57 : List Nat := [133,0,134,135,0,123,0,136,0,137,0,133,136,0,133,135,135,136,133,136,133,136,136,133,138,135,135,138,0,136,138,138,0,135,135,134,135,0,134,0,136,0]
def gS57 := ks57.zip kH57
lemma e57_end : (gS57.drop 42).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e57_40 : (gS57.drop 40).all (guided 8 miniLibrary) = true := by
  iterate 2
    apply all_next _ _ _ 1
    · decide +kernel
  exact e57_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e57_32 : (gS57.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e57_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e57_24 : (gS57.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e57_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e57_16 : (gS57.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e57_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e57_8 : (gS57.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e57_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e57_0 : (gS57.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e57_8
lemma bank57 : ¬ build bopP uopP M60 9 av57.toFinset := fromGuided (r:=7) miniLibrary_ok kH57 (by decide +kernel) (by decide +kernel) (by decide +kernel) e57_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av58 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 281474976645120),((4076008178 * 2^48 + 267125272018688) * 2^48 + 281474976645120)]
def ks58 := proofChildren 6 av58
def kH58 : List Nat := [0,15,0,11,139,0,0,0,12,15,6,0,0,15,0,15,6,139,15,6,15,6,0,11,139,139,0,0,0,12,0,0,15,15,6,0,139,139,15,11,139,15,0,0,12,15,15,0,3,0,0,0,0,0,0,5,0,6,0,0,6,8,0,3,0,0,0,0,0,5,0,0,6,0,0,0,0,6,0,0,0,0,6,0,0,8,3,0,0,6,0,0,0,0,6,0,5,0,0,0,0,0,0,6,0,0,0,6,0,6,0,6,0,6,0,0,0,0,0,0,6,0,0,6,0,6,0,11,6,0,0,6,0,0]
def gS58 := ks58.zip kH58
lemma e58_end : (gS58.drop 134).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_128 : (gS58.drop 128).all (guided 7 miniLibrary) = true := by
  iterate 6
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_120 : (gS58.drop 120).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_112 : (gS58.drop 112).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_104 : (gS58.drop 104).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_96 : (gS58.drop 96).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_88 : (gS58.drop 88).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_80 : (gS58.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_72 : (gS58.drop 72).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_64 : (gS58.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_56 : (gS58.drop 56).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_48 : (gS58.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_40 : (gS58.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_32 : (gS58.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_24 : (gS58.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_16 : (gS58.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_8 : (gS58.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e58_0 : (gS58.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e58_8
lemma bank58 : ¬ build bopP uopP M60 8 av58.toFinset := fromGuided (r:=6) miniLibrary_ok kH58 (by decide +kernel) (by decide +kernel) (by decide +kernel) e58_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av59 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((37822608 * 2^48 + 79319758667712) * 2^48 + 133955584),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((3374617161 * 2^48 + 40210710921216) * 2^48 + 261632),((4038614062 * 2^48 + 25338256228351) * 2^48 + 246359189880832),((4273954735 * 2^48 + 237408444153855) * 2^48 + 246359189880832)]
def ks59 := proofChildren 6 av59
def kH59 : List Nat := [0,140,125,126,126,141,141,45,141,0,127,0,132,140,125,126,141,140,0,34,0,127,0,125,130,140,126,140,127,140,124,127,140,140,140,127,140,140,126,125,126,140,140,125,140,125,0,0,0,0,127,0,132,34,0,127,141,132,140,132,140,140,140,125,0,140,141,140,0,0]
def gS59 := ks59.zip kH59
lemma e59_end : (gS59.drop 70).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e59_64 : (gS59.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 6
    apply all_next _ _ _ 1
    · decide +kernel
  exact e59_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e59_48 : (gS59.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e59_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e59_32 : (gS59.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e59_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e59_16 : (gS59.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e59_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e59_0 : (gS59.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e59_16
lemma bank59 : ¬ build bopP uopP M60 8 av59.toFinset := fromGuided (r:=6) miniLibrary_ok kH59 (by decide +kernel) (by decide +kernel) (by decide +kernel) e59_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av60 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((3432591972 * 2^48 + 221633839955967) * 2^48 + 281440885391487),((4075146135 * 2^48 + 50975783190526) * 2^48 + 16256)]
def ks60 := proofChildren 5 av60
def kH60 : List Nat := [0,142,0,0,142,0,0,142,0,142,0,0,0,0,0,0,0,0,0,0,0,0,0,0,143,143,0,0,0,100,0,143,0]
def gS60 := ks60.zip kH60
lemma e60_end : (gS60.drop 33).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e60_32 : (gS60.drop 32).all (guided 6 miniLibrary) = true := by
  iterate 1
    apply all_next _ _ _ 1
    · decide +kernel
  exact e60_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e60_16 : (gS60.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e60_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e60_0 : (gS60.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e60_16
lemma bank60 : ¬ build bopP uopP M60 7 av60.toFinset := fromGuided (r:=5) miniLibrary_ok kH60 (by decide +kernel) (by decide +kernel) (by decide +kernel) e60_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av61 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486326527) * 2^48 + 277076930199552),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 4398044430208),((4176602055 * 2^48 + 157360026353408) * 2^48 + 4363688853504)]
def ks61 := proofChildren 6 av61
def kH61 : List Nat := [144,145,144,146,146,146,147,144,146,145,146,144,148,145,146,148,145,41,148,145,42,41,145,146,0,0,0,0,0,145,41,0,0,146,145,146,0,41,145,0,0,0,145]
def gS61 := ks61.zip kH61
lemma e61_end : (gS61.drop 43).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e61_32 : (gS61.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 11
    apply all_next _ _ _ 1
    · decide +kernel
  exact e61_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e61_16 : (gS61.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e61_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e61_0 : (gS61.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e61_16
lemma bank61 : ¬ build bopP uopP M60 8 av61.toFinset := fromGuided (r:=6) miniLibrary_ok kH61 (by decide +kernel) (by decide +kernel) (by decide +kernel) e61_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av62 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((37822608 * 2^48 + 79319758667712) * 2^48 + 133955584),((277365794 * 2^48 + 18728276328511) * 2^48 + 246359189880832),((773262213 * 2^48 + 214273514537023) * 2^48 + 281406257234431),((4181499471 * 2^48 + 43515700903872) * 2^48 + 261632)]
def ks62 := proofChildren 6 av62
def kH62 : List Nat := [149,150,149,149,151,149,149,150,149,150,149,152,153,151,0,0,0,0,0,0,153,151,153,152,153,151,0,151,0,0,0]
def gS62 := ks62.zip kH62
lemma e62_end : (gS62.drop 31).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e62_24 : (gS62.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 7
    apply all_next _ _ _ 1
    · decide +kernel
  exact e62_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e62_16 : (gS62.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e62_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e62_8 : (gS62.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e62_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e62_0 : (gS62.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e62_8
lemma bank62 : ¬ build bopP uopP M60 8 av62.toFinset := fromGuided (r:=6) miniLibrary_ok kH62 (by decide +kernel) (by decide +kernel) (by decide +kernel) e62_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av63 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486326527) * 2^48 + 277076930199552),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 16256),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks63 := proofChildren 7 av63
def kH63 : List Nat := [114,117,115,154,115,0,117,0,155,115,117,41,115,117,120,114,41,154,41,114,41,0,114,0,105,41,41,114,120,156,0,0,154,154,155,0,105,0,41,0,0,120,120,120,154,154,154,120,120,119,156,0,120,119,157,0,120,120,120,119,158,0,120,120,41,159,120,120,119]
def gS63 := ks63.zip kH63
lemma e63_end : (gS63.drop 69).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e63_64 : (gS63.drop 64).all (guided 8 miniLibrary) = true := by
  iterate 5
    apply all_next _ _ _ 1
    · decide +kernel
  exact e63_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e63_56 : (gS63.drop 56).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e63_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e63_48 : (gS63.drop 48).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e63_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e63_40 : (gS63.drop 40).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e63_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e63_32 : (gS63.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e63_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e63_24 : (gS63.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e63_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e63_16 : (gS63.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e63_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e63_8 : (gS63.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e63_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e63_0 : (gS63.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e63_8
lemma bank63 : ¬ build bopP uopP M60 9 av63.toFinset := fromGuided (r:=7) miniLibrary_ok kH63 (by decide +kernel) (by decide +kernel) (by decide +kernel) e63_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av64 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056324607) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1549556828 * 2^48 + 101551756345343) * 2^48 + 280379743338495),((2459079314 * 2^48 + 161158221922304) * 2^48 + 16711680),((3789677025 * 2^48 + 248360273575680) * 2^48 + 16777215)]
def ks64 := proofChildren 5 av64
def kH64 : List Nat := [0,0,0,0,0,0,0,160,0,0,161,0,0,0,0,162,161,162,0,0,0,0,0,0]
def gS64 := ks64.zip kH64
lemma e64_end : (gS64.drop 24).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e64_16 : (gS64.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e64_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e64_0 : (gS64.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e64_16
lemma bank64 : ¬ build bopP uopP M60 7 av64.toFinset := fromGuided (r:=5) miniLibrary_ok kH64 (by decide +kernel) (by decide +kernel) (by decide +kernel) e64_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av65 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((101058054 * 2^48 + 6622940626944) * 2^48 + 1099494850560),((437918234 * 2^48 + 28699409448959) * 2^48 + 280375465083135),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379760050175),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((2425393296 * 2^48 + 158950575046656) * 2^48 + 1095233372160),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks65 := proofChildren 6 av65
def kH65 : List Nat := [163,0,163,0,163,0,0,164,163,76,165,0,166,0,164,0,76,164,76,166,0,164,0,164,0,76,0,164,0,166,164,164,0,0,0,167,0,0,166,167,0,0,164,167,0,167,0,0,0,0,0,0,0,0,60,0,0,167,0,0,0,0,60,0,167,0,0,0,0,167,0,167,0,0,168,0,0,0,0,60,169,0,0,0,167,0,0]
def gS65 := ks65.zip kH65
lemma e65_end : (gS65.drop 87).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_80 : (gS65.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 7
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_72 : (gS65.drop 72).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_64 : (gS65.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_56 : (gS65.drop 56).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_48 : (gS65.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_40 : (gS65.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_32 : (gS65.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_24 : (gS65.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_16 : (gS65.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_8 : (gS65.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e65_0 : (gS65.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e65_8
lemma bank65 : ¬ build bopP uopP M60 8 av65.toFinset := fromGuided (r:=6) miniLibrary_ok kH65 (by decide +kernel) (by decide +kernel) (by decide +kernel) e65_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av66 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((37822608 * 2^48 + 79319758667712) * 2^48 + 133955584),((277365794 * 2^48 + 18728276328511) * 2^48 + 246359189880832),((294175842 * 2^48 + 53981502373951) * 2^48 + 281474976448512),((605161732 * 2^48 + 143216230793216) * 2^48 + 35115652612607),((4181499471 * 2^48 + 43515700903872) * 2^48 + 261632)]
def ks66 := proofChildren 6 av66
def kH66 : List Nat := [0,151,125,0,0,126,126,0,0,151,128,0,0,0,0,151,125,126,0,151,128,0,0,35,0,125,126,151,151,0,0,128,149,151,0,151,0,151,151,126,125,126,151,125,151,125,0,0,0,0,0,0,0,0,0,0,151,0,151,151,0,0,0,0,151,151,151,0,151,151,0,151,0,0,125,0,0,128,0,0,0,0]
def gS66 := ks66.zip kH66
lemma e66_end : (gS66.drop 82).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_80 : (gS66.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 2
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_72 : (gS66.drop 72).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_64 : (gS66.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_56 : (gS66.drop 56).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_48 : (gS66.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_40 : (gS66.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_32 : (gS66.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_24 : (gS66.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_16 : (gS66.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_8 : (gS66.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e66_0 : (gS66.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e66_8
lemma bank66 : ¬ build bopP uopP M60 8 av66.toFinset := fromGuided (r:=6) miniLibrary_ok kH66 (by decide +kernel) (by decide +kernel) (by decide +kernel) e66_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av67 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056324607) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095233437695),((1549556828 * 2^48 + 101551756345343) * 2^48 + 280379743338495),((2459079314 * 2^48 + 161158221922304) * 2^48 + 16711680),((3789677025 * 2^48 + 248360273575935) * 2^48 + 1095233437695)]
def ks67 := proofChildren 4 av67
lemma e67_end : ((ks67).drop 36).all (fun c => !(nopt 5 c)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e67_0 : ((ks67).drop 0).all (fun c => !(nopt 5 c)) = true := by
  iterate 9
    apply all_next _ _ _ 4
    · decide +kernel
  exact e67_end
lemma bank67 : ¬ build bopP uopP M60 6 av67.toFinset := fromChildren (r := 4) (by decide +kernel) (by decide +kernel) e67_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av68 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 281474976645120),((3789677025 * 2^48 + 248360273575680) * 2^48 + 16777215)]
def ks68 := proofChildren 6 av68
def kH68 : List Nat := [0,1,3,0,1,0,0,1,0,1,5,1,0,1,3,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,3,0,8,3,0,0,0,0,0,0,0,5,0,5,0,0,0,8,0,0,0,0,0,0,0,0,0,9,0,0,0,3,0,0,0,5,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0]
def gS68 := ks68.zip kH68
lemma e68_end : (gS68.drop 90).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_88 : (gS68.drop 88).all (guided 7 miniLibrary) = true := by
  iterate 2
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_80 : (gS68.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_72 : (gS68.drop 72).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_64 : (gS68.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_56 : (gS68.drop 56).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_48 : (gS68.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_40 : (gS68.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_32 : (gS68.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_24 : (gS68.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_16 : (gS68.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_8 : (gS68.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e68_0 : (gS68.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e68_8
lemma bank68 : ¬ build bopP uopP M60 8 av68.toFinset := fromGuided (r:=6) miniLibrary_ok kH68 (by decide +kernel) (by decide +kernel) (by decide +kernel) e68_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av69 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1549556828 * 2^48 + 101551756280063) * 2^48 + 280375465148160),((4076008178 * 2^48 + 267125272018688) * 2^48 + 16711680)]
def ks69 := proofChildren 6 av69
def kH69 : List Nat := [170,171,170,171,170,170,171,170,171,170,15,172,15,0,15,0,15,0,0,172,162,172,172,162,172,0,0,162,0,0,0]
def gS69 := ks69.zip kH69
lemma e69_end : (gS69.drop 31).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e69_24 : (gS69.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 7
    apply all_next _ _ _ 1
    · decide +kernel
  exact e69_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e69_16 : (gS69.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e69_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e69_8 : (gS69.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e69_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e69_0 : (gS69.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e69_8
lemma bank69 : ¬ build bopP uopP M60 8 av69.toFinset := fromGuided (r:=6) miniLibrary_ok kH69 (by decide +kernel) (by decide +kernel) (by decide +kernel) e69_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av70 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 16256),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4041327495 * 2^48 + 15514368802560) * 2^48 + 0)]
def ks70 := proofChildren 6 av70
def kH70 : List Nat := [96,173,95,173,0,95,0,173,93,95,173,100,95,100,93,96,93,96,93,0,96,0,93,93,100,96,100,173,0,93,0,0,0,100,100,156,100,0,100,173,157,0,100,100,100,93,101,0,100,100,156,100,154]
def gS70 := ks70.zip kH70
lemma e70_end : (gS70.drop 53).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e70_48 : (gS70.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 5
    apply all_next _ _ _ 1
    · decide +kernel
  exact e70_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e70_40 : (gS70.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e70_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e70_32 : (gS70.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e70_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e70_24 : (gS70.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e70_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e70_16 : (gS70.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e70_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e70_8 : (gS70.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e70_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e70_0 : (gS70.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e70_8
lemma bank70 : ¬ build bopP uopP M60 8 av70.toFinset := fromGuided (r:=6) miniLibrary_ok kH70 (by decide +kernel) (by decide +kernel) (by decide +kernel) e70_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av71 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4075146135 * 2^48 + 50975783190526) * 2^48 + 16256)]
def ks71 := proofChildren 5 av71
def kH71 : List Nat := [0,142,174,0,142,0,142,0,142,0,142,174,0,0,0,0,142,0,0,0,174,0,174,0,142,174,0,0,142,0,0,0,142]
def gS71 := ks71.zip kH71
lemma e71_end : (gS71.drop 33).all (guided 6 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e71_32 : (gS71.drop 32).all (guided 6 miniLibrary) = true := by
  iterate 1
    apply all_next _ _ _ 1
    · decide +kernel
  exact e71_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e71_16 : (gS71.drop 16).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e71_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e71_0 : (gS71.drop 0).all (guided 6 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e71_16
lemma bank71 : ¬ build bopP uopP M60 7 av71.toFinset := fromGuided (r:=5) miniLibrary_ok kH71 (by decide +kernel) (by decide +kernel) (by decide +kernel) e71_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av72 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 281474976645120),((3806520034 * 2^48 + 249464097013504) * 2^48 + 281474959933440)]
def ks72 := proofChildren 6 av72
def kH72 : List Nat := [0,106,0,0,0,0,0,0,4,0,6,0,8,106,106,0,0,0,106,0,106,0,4,0,0,0,0,6,0,0,0,0,0,0,0,0,6,0,0,8,106,0,0,6,0,0,0,0,6,0,4,0,0,6,0,0]
def gS72 := ks72.zip kH72
lemma e72_end : (gS72.drop 56).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e72_48 : (gS72.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e72_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e72_40 : (gS72.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e72_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e72_32 : (gS72.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e72_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e72_24 : (gS72.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e72_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e72_16 : (gS72.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e72_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e72_8 : (gS72.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e72_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e72_0 : (gS72.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e72_8
lemma bank72 : ¬ build bopP uopP M60 8 av72.toFinset := fromGuided (r:=6) miniLibrary_ok kH72 (by decide +kernel) (by decide +kernel) (by decide +kernel) e72_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av73 : List Nat := [((12607536 * 2^48 + 26439919534080) * 2^48 + 262143),((16810048 * 2^48 + 35253226045440) * 2^48 + 35184371826688),((235340673 * 2^48 + 212070187925567) * 2^48 + 246290604621824),((37822608 * 2^48 + 79319758667712) * 2^48 + 133955584),((277365794 * 2^48 + 18728276328511) * 2^48 + 246359189880832),((294175842 * 2^48 + 53981502373951) * 2^48 + 281474976448512),((3374617161 * 2^48 + 40210710921216) * 2^48 + 261632),((4097449230 * 2^48 + 148724547387328) * 2^48 + 35115652612607)]
def ks73 := proofChildren 6 av73
def kH73 : List Nat := [0,175,125,0,0,126,126,0,0,175,0,0,0,128,0,0,175,125,126,0,175,0,0,0,128,0,125,126,175,175,131,0,131,176,175,0,175,128,175,175,126,125,126,175,125,175,125,0,0,0,0,0,0,0,0,0,0,0,175,0,175,0,0,0,0,175,175,175,131,175,175,176,175,0,0,125,0,0,0,0,128,0,0]
def gS73 := ks73.zip kH73
lemma e73_end : (gS73.drop 83).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e73_80 : (gS73.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 3
    apply all_next _ _ _ 1
    · decide +kernel
  exact e73_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e73_64 : (gS73.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e73_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e73_48 : (gS73.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e73_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e73_32 : (gS73.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e73_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e73_16 : (gS73.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e73_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e73_0 : (gS73.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e73_16
lemma bank73 : ¬ build bopP uopP M60 8 av73.toFinset := fromGuided (r:=6) miniLibrary_ok kH73 (by decide +kernel) (by decide +kernel) (by decide +kernel) e73_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av74 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486326527) * 2^48 + 277076930199552),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((574916882 * 2^48 + 39894091170046) * 2^48 + 16256),((4176602055 * 2^48 + 157360026353408) * 2^48 + 4363688853504)]
def ks74 := proofChildren 7 av74
def kH74 : List Nat := [148,177,178,159,178,177,178,145,177,178,177,148,145,159,145,148,145,148,145,145,148,154,159,159,178,0,145,0,120,0,159,159,120,159,0,178,0,145,0]
def gS74 := ks74.zip kH74
lemma e74_end : (gS74.drop 39).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e74_32 : (gS74.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 7
    apply all_next _ _ _ 1
    · decide +kernel
  exact e74_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e74_24 : (gS74.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e74_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e74_16 : (gS74.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e74_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e74_8 : (gS74.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e74_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e74_0 : (gS74.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e74_8
lemma bank74 : ¬ build bopP uopP M60 9 av74.toFinset := fromGuided (r:=7) miniLibrary_ok kH74 (by decide +kernel) (by decide +kernel) (by decide +kernel) e74_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av76 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486391807) * 2^48 + 277077196537983),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4075146135 * 2^48 + 50975783190526) * 2^48 + 16256)]
def ks76 := proofChildren 6 av76
def kH76 : List Nat := [0,142,0,142,179,0,142,142,142,0,154,0,0,0,142,101,0,180,0,0,0,142,181,101,143,0,101,100,0,142,101]
def gS76 := ks76.zip kH76
lemma e76_end : (gS76.drop 31).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e76_24 : (gS76.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 7
    apply all_next _ _ _ 1
    · decide +kernel
  exact e76_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e76_16 : (gS76.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e76_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e76_8 : (gS76.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e76_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e76_0 : (gS76.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e76_8
lemma bank76 : ¬ build bopP uopP M60 8 av76.toFinset := fromGuided (r:=6) miniLibrary_ok kH76 (by decide +kernel) (by decide +kernel) (by decide +kernel) e76_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av77 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1549556828 * 2^48 + 101551756280063) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 16711680),((3789677025 * 2^48 + 248360273575680) * 2^48 + 16777215)]
def ks77 := proofChildren 6 av77
def kH77 : List Nat := [0,0,162,0,0,0,0,0,0,0,67,0,182,0,0,162,0,0,0,67,0,0,0,0,0,0,0,162,0,0,0,0,162,162,0,0,0,0,0,0,0,0,0,0,67,0,0,0,0,0]
def gS77 := ks77.zip kH77
lemma e77_end : (gS77.drop 50).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e77_48 : (gS77.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 2
    apply all_next _ _ _ 1
    · decide +kernel
  exact e77_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e77_40 : (gS77.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e77_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e77_32 : (gS77.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e77_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e77_24 : (gS77.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e77_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e77_16 : (gS77.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e77_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e77_8 : (gS77.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e77_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e77_0 : (gS77.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e77_8
lemma bank77 : ¬ build bopP uopP M60 8 av77.toFinset := fromGuided (r:=6) miniLibrary_ok kH77 (by decide +kernel) (by decide +kernel) (by decide +kernel) e77_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av78 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486326527) * 2^48 + 277076930199552),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111021502464),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4075146135 * 2^48 + 50975783190526) * 2^48 + 16256)]
def ks78 := proofChildren 7 av78
def kH78 : List Nat := [0,183,184,158,184,179,0,184,184,184,0,0,185,158,185,0,184,185,185,180,0,154,0,0,158,158,0,0,184,181,186,0,0,158,158,158,120,158,186,120,187,184,186]
def gS78 := ks78.zip kH78
lemma e78_end : (gS78.drop 43).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e78_40 : (gS78.drop 40).all (guided 8 miniLibrary) = true := by
  iterate 3
    apply all_next _ _ _ 1
    · decide +kernel
  exact e78_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e78_32 : (gS78.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e78_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e78_24 : (gS78.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e78_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e78_16 : (gS78.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e78_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e78_8 : (gS78.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e78_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e78_0 : (gS78.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e78_8
lemma bank78 : ¬ build bopP uopP M60 9 av78.toFinset := fromGuided (r:=7) miniLibrary_ok kH78 (by decide +kernel) (by decide +kernel) (by decide +kernel) e78_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av79 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((4076008178 * 2^48 + 267125272018688) * 2^48 + 16711680),((4076008178 * 2^48 + 267125272018688) * 2^48 + 281474976645120)]
def ks79 := proofChildren 6 av79
def kH79 : List Nat := [15,0,64,65,0,0,0,66,15,6,0,15,15,64,15,6,15,66,67,6,15,15,64,188,65,0,0,0,66,170,69,15,15,6,0,65,65,15,66,65,15,66,0,66,15,15,0,15,0,11,139,0,0,0,12,15,6,0,0,15,0,15,6,139,15,6,15,6,0,11,139,139,0,0,0,12,0,0,15,15,6,0,139,139,15,11,139,15,0,0,12,15,15,0,0,6,0,6,0,0,15,0,0,6,0,0,0,0,15,6,0,6,0,0,12,0,64,0,12,0,0,0,12,15,66,15]
def gS79 := ks79.zip kH79
lemma e79_end : (gS79.drop 126).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_120 : (gS79.drop 120).all (guided 7 miniLibrary) = true := by
  iterate 6
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_112 : (gS79.drop 112).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_104 : (gS79.drop 104).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_96 : (gS79.drop 96).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_88 : (gS79.drop 88).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_80 : (gS79.drop 80).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_72 : (gS79.drop 72).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_64 : (gS79.drop 64).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_56 : (gS79.drop 56).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_48 : (gS79.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_40 : (gS79.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_32 : (gS79.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_24 : (gS79.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_16 : (gS79.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_8 : (gS79.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e79_0 : (gS79.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e79_8
lemma bank79 : ¬ build bopP uopP M60 8 av79.toFinset := fromGuided (r:=6) miniLibrary_ok kH79 (by decide +kernel) (by decide +kernel) (by decide +kernel) e79_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av80 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056324607) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 16711680),((3789677025 * 2^48 + 248360273575680) * 2^48 + 16777215)]
def ks80 := proofChildren 6 av80
def kH80 : List Nat := [0,0,65,0,0,0,0,0,0,0,189,190,160,0,0,65,0,0,0,189,190,0,0,0,0,0,0,0,189,0,190,0,0,0,65,65,0,190,0,0,0,0,0,0,190,190,189,190,0,0,0]
def gS80 := ks80.zip kH80
lemma e80_end : (gS80.drop 51).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e80_48 : (gS80.drop 48).all (guided 7 miniLibrary) = true := by
  iterate 3
    apply all_next _ _ _ 1
    · decide +kernel
  exact e80_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e80_40 : (gS80.drop 40).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e80_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e80_32 : (gS80.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e80_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e80_24 : (gS80.drop 24).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e80_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e80_16 : (gS80.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e80_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e80_8 : (gS80.drop 8).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e80_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e80_0 : (gS80.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e80_8
lemma bank80 : ¬ build bopP uopP M60 8 av80.toFinset := fromGuided (r:=6) miniLibrary_ok kH80 (by decide +kernel) (by decide +kernel) (by decide +kernel) e80_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av81 : List Nat := [((16909320 * 2^48 + 17730707193856) * 2^48 + 2097151),((33818640 * 2^48 + 35461414387712) * 2^48 + 4398044413952),((202911840 * 2^48 + 212768486326527) * 2^48 + 277076930199552),((67637280 * 2^48 + 70922828840704) * 2^48 + 266338431),((287458441 * 2^48 + 19947045584897) * 2^48 + 277111023599615),((3364954692 * 2^48 + 150711011115008) * 2^48 + 4363688853504),((4075146135 * 2^48 + 50975783190526) * 2^48 + 16256)]
def ks81 := proofChildren 6 av81
def kH81 : List Nat := [0,184,0,184,174,0,184,0,184,0,184,0,184,0,174,0,0,0,0,184,0,0,0,174,179,179,0,174,174,0,174,0,184,174,0,174,0,0,184,174,0,0,184,0,0,0,184]
def gS81 := ks81.zip kH81
lemma e81_end : (gS81.drop 47).all (guided 7 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e81_32 : (gS81.drop 32).all (guided 7 miniLibrary) = true := by
  iterate 15
    apply all_next _ _ _ 1
    · decide +kernel
  exact e81_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e81_16 : (gS81.drop 16).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e81_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e81_0 : (gS81.drop 0).all (guided 7 miniLibrary) = true := by
  iterate 16
    apply all_next _ _ _ 1
    · decide +kernel
  exact e81_16
lemma bank81 : ¬ build bopP uopP M60 8 av81.toFinset := fromGuided (r:=6) miniLibrary_ok kH81 (by decide +kernel) (by decide +kernel) (by decide +kernel) e81_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av82 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((101058054 * 2^48 + 6622940626944) * 2^48 + 1099494850560),((437918234 * 2^48 + 28699409448959) * 2^48 + 280375465083135),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379743272960),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((2425393296 * 2^48 + 158950575046656) * 2^48 + 1095233372160),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks82 := proofChildren 7 av82
def kH82 : List Nat := [0,134,0,0,0,0,0,0,191,0,192,0,0,193,134,194,195,0,191,0,0,192,195,193,196,0,191,0,192,0,193,191,193,197,0,191,0,0,193,193,0,191,0,0,193,191,191,193,192]
def gS82 := ks82.zip kH82
lemma e82_end : (gS82.drop 49).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e82_48 : (gS82.drop 48).all (guided 8 miniLibrary) = true := by
  iterate 1
    apply all_next _ _ _ 1
    · decide +kernel
  exact e82_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e82_40 : (gS82.drop 40).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e82_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e82_32 : (gS82.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e82_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e82_24 : (gS82.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e82_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e82_16 : (gS82.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e82_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e82_8 : (gS82.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e82_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e82_0 : (gS82.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e82_8
lemma bank82 : ¬ build bopP uopP M60 9 av82.toFinset := fromGuided (r:=7) miniLibrary_ok kH82 (by decide +kernel) (by decide +kernel) (by decide +kernel) e82_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av83 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((101058054 * 2^48 + 6622940626944) * 2^48 + 1099494850560),((404232216 * 2^48 + 26491762508031) * 2^48 + 280375465082880),((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((2425393296 * 2^48 + 158950575046656) * 2^48 + 1095233372160),((3789677025 * 2^48 + 248360273575680) * 2^48 + 280379743272960)]
def ks83 := proofChildren 7 av83
def kH83 : List Nat := [0,0,134,198,199,0,200,0,0,168,0,0,200,0,0,198,198,199,0,0,200,200,200,0,199,0,0,198,198,199,199,199,0,0,199,0,198,198,134,198,0,199,0,200,0]
def gS83 := ks83.zip kH83
lemma e83_end : (gS83.drop 45).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e83_40 : (gS83.drop 40).all (guided 8 miniLibrary) = true := by
  iterate 5
    apply all_next _ _ _ 1
    · decide +kernel
  exact e83_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e83_32 : (gS83.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e83_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e83_24 : (gS83.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e83_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e83_16 : (gS83.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e83_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e83_8 : (gS83.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e83_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e83_0 : (gS83.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e83_8
lemma bank83 : ¬ build bopP uopP M60 9 av83.toFinset := fromGuided (r:=7) miniLibrary_ok kH83 (by decide +kernel) (by decide +kernel) (by decide +kernel) e83_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av84 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((33686018 * 2^48 + 2207646875648) * 2^48 + 281474959933440),((471604252 * 2^48 + 30907056259327) * 2^48 + 0),((67372036 * 2^48 + 4415293816576) * 2^48 + 4278190335),((555819297 * 2^48 + 36426173448447) * 2^48 + 1095216660480),((1212696648 * 2^48 + 79475287523328) * 2^48 + 280375465148160),((2459079314 * 2^48 + 161158221922304) * 2^48 + 16711680),((3789677025 * 2^48 + 248360273575680) * 2^48 + 16777215)]
def ks84 := proofChildren 7 av84
def kH84 : List Nat := [0,0,0,0,65,0,0,0,0,0,0,0,67,0,68,0,0,0,0,65,0,0,0,67,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,0,0,0,0,0,0,0,0,0,0,67,0,0,0,0,0,0]
def gS84 := ks84.zip kH84
lemma e84_end : (gS84.drop 75).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_72 : (gS84.drop 72).all (guided 8 miniLibrary) = true := by
  iterate 3
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_64 : (gS84.drop 64).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_56 : (gS84.drop 56).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_48 : (gS84.drop 48).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_40 : (gS84.drop 40).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_32 : (gS84.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_24 : (gS84.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_16 : (gS84.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_8 : (gS84.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e84_0 : (gS84.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e84_8
lemma bank84 : ¬ build bopP uopP M60 9 av84.toFinset := fromGuided (r:=7) miniLibrary_ok kH84 (by decide +kernel) (by decide +kernel) (by decide +kernel) e84_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15

def av85 : List Nat := [((16843009 * 2^48 + 1103823437824) * 2^48 + 16777215),((101058054 * 2^48 + 6622940626944) * 2^48 + 1099494850560),((404232216 * 2^48 + 26491762508031) * 2^48 + 280375465082880),((168430090 * 2^48 + 11038234443520) * 2^48 + 255),((555819297 * 2^48 + 36426173448192) * 2^48 + 280379743272960),((1145324612 * 2^48 + 75059993772287) * 2^48 + 65280),((2425393296 * 2^48 + 158950575046656) * 2^48 + 1095233372160),((3772834016 * 2^48 + 247256450137856) * 2^48 + 0)]
def ks85 := proofChildren 7 av85
def kH85 : List Nat := [111,196,201,134,79,0,0,0,0,202,81,109,79,0,134,196,51,203,111,134,134,51,111,202,0,111,204,205,109,51,134,50,193,196,134,134,50,196,202,50,109,0,196,137,206,134,134,134,134,134,109,201,204,137,109,198,0,134,134,137,109,207,204,134,202,109,135,137,134,109]
def gS85 := ks85.zip kH85
lemma e85_end : (gS85.drop 70).all (guided 8 miniLibrary) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e85_64 : (gS85.drop 64).all (guided 8 miniLibrary) = true := by
  iterate 6
    apply all_next _ _ _ 1
    · decide +kernel
  exact e85_end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e85_56 : (gS85.drop 56).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e85_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e85_48 : (gS85.drop 48).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e85_56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e85_40 : (gS85.drop 40).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e85_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e85_32 : (gS85.drop 32).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e85_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e85_24 : (gS85.drop 24).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e85_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e85_16 : (gS85.drop 16).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e85_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e85_8 : (gS85.drop 8).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e85_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e85_0 : (gS85.drop 0).all (guided 8 miniLibrary) = true := by
  iterate 8
    apply all_next _ _ _ 1
    · decide +kernel
  exact e85_8
lemma bank85 : ¬ build bopP uopP M60 9 av85.toFinset := fromGuided (r:=7) miniLibrary_ok kH85 (by decide +kernel) (by decide +kernel) (by decide +kernel) e85_0
end PEqualNP.Outside.V_meta_124387__k15

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw2 : List Nat := [7,56,79,292,466]
lemma ob2 : NoBuild 511 94 4 avRaw2 :=
  selectLower sample0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank2
lemma valid15 : TagValid target tag15 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob2⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw6 : List Nat := [56,79,146,292,448]
lemma ob6 : NoBuild 511 94 5 avRaw6 :=
  selectLower sample0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank6
lemma valid17 : TagValid target tag17 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob6⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw8 : List Nat := [15,4369,8751,17652,17663,36744,61440]
lemma ob8 : NoBuild 65535 5805 6 avRaw8 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank8
lemma valid96 : TagValid target tag96 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob8⟩
lemma valid97 : TagValid target tag97 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob8⟩
lemma valid98 : TagValid target tag98 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob8⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw11 : List Nat := [7953,8751,17652,40857,61440]
lemma ob11 : NoBuild 65535 5821 5 avRaw11 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank11
lemma valid26 : TagValid target tag26 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob11⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw12 : List Nat := [7,56,73,121,146,292,448]
lemma ob12 : NoBuild 511 94 6 avRaw12 :=
  selectLower sample0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank12
lemma valid0 : TagValid target tag0 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob12⟩
lemma valid1 : TagValid target tag1 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob12⟩
lemma valid4 : TagValid target tag4 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob12⟩
lemma valid20 : TagValid target tag20 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob12⟩
lemma valid78 : TagValid target tag78 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob12⟩
lemma valid95 : TagValid target tag95 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob12⟩
lemma valid116 : TagValid target tag116 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob12⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw13 : List Nat := [15,240,7953,7967,17476,34952,61986]
lemma ob13 : NoBuild 65535 4732 7 avRaw13 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank13
lemma valid12 : TagValid target tag12 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob13⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw14 : List Nat := [15,240,3840,4369,8738,17476,35064,61440]
lemma ob14 : NoBuild 65535 4733 8 avRaw14 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank14
lemma valid2 : TagValid target tag2 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob14⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw15 : List Nat := [15,7953,8738,17652,40857,61440]
lemma ob15 : NoBuild 65535 5821 6 avRaw15 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank15
lemma valid33 : TagValid target tag33 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob15⟩
lemma valid34 : TagValid target tag34 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob15⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw16 : List Nat := [4369,8751,17652,36744,44975,61440]
lemma ob16 : NoBuild 65535 5821 6 avRaw16 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank16
lemma valid25 : TagValid target tag25 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob16⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw17 : List Nat := [15,240,3840,4369,8738,17476,35064,61440]
lemma ob17 : NoBuild 65535 4732 8 avRaw17 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank17
lemma valid21 : TagValid target tag21 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob17⟩
lemma valid94 : TagValid target tag94 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob17⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw19 : List Nat := [4369,8751,17652,44975,53244,61440]
lemma ob19 : NoBuild 65535 5805 5 avRaw19 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank19
lemma valid93 : TagValid target tag93 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob19⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw20 : List Nat := [4369,8751,17652,26367,36744,61440]
lemma ob20 : NoBuild 65535 5821 5 avRaw20 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank20
lemma valid47 : TagValid target tag47 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob20⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw21 : List Nat := [15,4369,8738,17652,36744,61440]
lemma ob21 : NoBuild 65535 5821 7 avRaw21 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank21
lemma valid27 : TagValid target tag27 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob21⟩
lemma valid32 : TagValid target tag32 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob21⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw22 : List Nat := [7,56,73,121,292,466]
lemma ob22 : NoBuild 511 94 5 avRaw22 :=
  selectLower sample0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank22
lemma valid6 : TagValid target tag6 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob22⟩
lemma valid115 : TagValid target tag115 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob22⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw23 : List Nat := [15,240,3840,4369,17476,35064,61986]
lemma ob23 : NoBuild 65535 4732 8 avRaw23 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank23
lemma valid42 : TagValid target tag42 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob23⟩
lemma valid46 : TagValid target tag46 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob23⟩
lemma valid50 : TagValid target tag50 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob23⟩
lemma valid92 : TagValid target tag92 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob23⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw24 : List Nat := [7953,8751,17652,26367,34952,61440]
lemma ob24 : NoBuild 65535 5821 5 avRaw24 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank24
lemma valid60 : TagValid target tag60 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob24⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw25 : List Nat := [15,240,3840,4369,8738,62532,64716]
lemma ob25 : NoBuild 65535 4732 7 avRaw25 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank25
lemma valid39 : TagValid target tag39 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob25⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw27 : List Nat := [15,4369,8738,17652,17663,36744,61440]
lemma ob27 : NoBuild 65535 5805 7 avRaw27 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank27
lemma valid59 : TagValid target tag59 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob27⟩
lemma valid91 : TagValid target tag91 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob27⟩
lemma valid114 : TagValid target tag114 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob27⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw29 : List Nat := [15,240,8751,16191,24405,34952,61440]
lemma ob29 : NoBuild 65535 4733 6 avRaw29 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank29
lemma valid67 : TagValid target tag67 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob29⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw30 : List Nat := [15,240,4369,8751,17476,36744,36751,61440]
lemma ob30 : NoBuild 65535 5805 7 avRaw30 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank30
lemma valid22 : TagValid target tag22 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob30⟩
lemma valid89 : TagValid target tag89 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob30⟩
lemma valid90 : TagValid target tag90 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob30⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw31 : List Nat := [15,240,3840,4369,8738,17476,35064,63743]
lemma ob31 : NoBuild 65535 4733 7 avRaw31 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank31
lemma valid45 : TagValid target tag45 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob31⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw33 : List Nat := [15,240,3840,4369,8738,17476,34952,61440]
lemma ob33 : NoBuild 65535 4733 9 avRaw33 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank33
lemma valid3 : TagValid target tag3 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob33⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw34 : List Nat := [3840,4369,8751,17652,26367,34952,61440]
lemma ob34 : NoBuild 65535 5821 6 avRaw34 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank34
lemma valid44 : TagValid target tag44 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob34⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw35 : List Nat := [7953,8751,17652,40857,63231]
lemma ob35 : NoBuild 65535 5821 4 avRaw35 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank35
lemma valid113 : TagValid target tag113 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob35⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw36 : List Nat := [15,240,3840,4369,17476,34952,61986,62194]
lemma ob36 : NoBuild 65535 4733 8 avRaw36 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank36
lemma valid16 : TagValid target tag16 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob36⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw37 : List Nat := [15,240,3840,4369,17476,35064,61986,62194]
lemma ob37 : NoBuild 65535 4732 7 avRaw37 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank37
lemma valid88 : TagValid target tag88 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob37⟩
lemma valid112 : TagValid target tag112 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob37⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw38 : List Nat := [15,240,3840,4369,8751,8959,17476,34952,61440]
lemma ob38 : NoBuild 65535 5805 8 avRaw38 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank38
lemma valid11 : TagValid target tag11 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob38⟩
lemma valid38 : TagValid target tag38 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob38⟩
lemma valid87 : TagValid target tag87 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob38⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw39 : List Nat := [3840,4369,8751,17652,34952,61440]
lemma ob39 : NoBuild 65535 5821 7 avRaw39 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank39
lemma valid31 : TagValid target tag31 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob39⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw40 : List Nat := [15,7953,8738,17652,34952,61440]
lemma ob40 : NoBuild 65535 5821 7 avRaw40 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank40
lemma valid57 : TagValid target tag57 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob40⟩
lemma valid58 : TagValid target tag58 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob40⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw41 : List Nat := [15,240,7953,8738,17652,40857,62708]
lemma ob41 : NoBuild 65535 5821 6 avRaw41 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank41
lemma valid111 : TagValid target tag111 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob41⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw42 : List Nat := [28,3840,4383,8738,17476,35064,61440]
lemma ob42 : NoBuild 65535 4732 6 avRaw42 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank42
lemma valid110 : TagValid target tag110 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob42⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw43 : List Nat := [15,240,7953,8738,17476,40857,61440]
lemma ob43 : NoBuild 65535 5821 7 avRaw43 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank43
lemma valid37 : TagValid target tag37 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob43⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw44 : List Nat := [15,3840,4369,8738,17476,35064,35071,63736]
lemma ob44 : NoBuild 65535 4733 7 avRaw44 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank44
lemma valid77 : TagValid target tag77 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob44⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw45 : List Nat := [15,240,7953,17476,34952,61986,65297]
lemma ob45 : NoBuild 65535 4732 7 avRaw45 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank45
lemma valid76 : TagValid target tag76 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob45⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw46 : List Nat := [3840,4383,8738,17476,35064,61680]
lemma ob46 : NoBuild 65535 4732 7 avRaw46 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank46
lemma valid86 : TagValid target tag86 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob46⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw47 : List Nat := [15,3840,4369,8738,17652,34952,61440]
lemma ob47 : NoBuild 65535 5821 8 avRaw47 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank47
lemma valid30 : TagValid target tag30 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob47⟩
lemma valid43 : TagValid target tag43 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob47⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw48 : List Nat := [15,3840,4369,8738,17476,35064,35071,61680]
lemma ob48 : NoBuild 65535 4733 7 avRaw48 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank48
lemma valid75 : TagValid target tag75 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob48⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw49 : List Nat := [15,240,4369,8738,17476,36744,36751,61440]
lemma ob49 : NoBuild 65535 5805 8 avRaw49 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank49
lemma valid23 : TagValid target tag23 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob49⟩
lemma valid66 : TagValid target tag66 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob49⟩
lemma valid85 : TagValid target tag85 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob49⟩
lemma valid109 : TagValid target tag109 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob49⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw50 : List Nat := [160,4369,8751,17476,36744,44975,61440]
lemma ob50 : NoBuild 65535 5805 6 avRaw50 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank50
lemma valid107 : TagValid target tag107 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob50⟩
lemma valid108 : TagValid target tag108 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob50⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw51 : List Nat := [15,7953,8751,16191,17652,34952,61440]
lemma ob51 : NoBuild 65535 5821 6 avRaw51 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank51
lemma valid36 : TagValid target tag36 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob51⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw52 : List Nat := [15,7953,8751,17652,40857,62708]
lemma ob52 : NoBuild 65535 5821 5 avRaw52 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank52
lemma valid84 : TagValid target tag84 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob52⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw53 : List Nat := [15,240,4369,8738,17476,36744,61440]
lemma ob53 : NoBuild 65535 5821 8 avRaw53 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank53
lemma valid29 : TagValid target tag29 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob53⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw54 : List Nat := [15,240,7953,8751,40857,62532]
lemma ob54 : NoBuild 65535 5821 6 avRaw54 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank54
lemma valid106 : TagValid target tag106 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob54⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw55 : List Nat := [15,240,3840,4369,8751,17476,63624]
lemma ob55 : NoBuild 65535 5805 8 avRaw55 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank55
lemma valid56 : TagValid target tag56 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob55⟩
lemma valid74 : TagValid target tag74 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob55⟩
lemma valid83 : TagValid target tag83 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob55⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw56 : List Nat := [15,240,3840,4369,8738,17476,34952,61440]
lemma ob56 : NoBuild 65535 4732 9 avRaw56 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank56
lemma valid10 : TagValid target tag10 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob56⟩
lemma valid105 : TagValid target tag105 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob56⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw57 : List Nat := [15,240,3840,4369,8738,17476,63624]
lemma ob57 : NoBuild 65535 5805 9 avRaw57 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank57
lemma valid28 : TagValid target tag28 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob57⟩
lemma valid55 : TagValid target tag55 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob57⟩
lemma valid65 : TagValid target tag65 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob57⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw58 : List Nat := [15,240,3840,4369,8738,17476,35064,63736]
lemma ob58 : NoBuild 65535 4733 8 avRaw58 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank58
lemma valid24 : TagValid target tag24 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob58⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw59 : List Nat := [15,240,3840,4369,17476,34952,61986,65314]
lemma ob59 : NoBuild 65535 4732 8 avRaw59 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank59
lemma valid8 : TagValid target tag8 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob59⟩
lemma valid9 : TagValid target tag9 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob59⟩
lemma valid13 : TagValid target tag13 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob59⟩
lemma valid19 : TagValid target tag19 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob59⟩
lemma valid73 : TagValid target tag73 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob59⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw60 : List Nat := [15,240,7953,8738,40857,62532]
lemma ob60 : NoBuild 65535 5821 7 avRaw60 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank60
lemma valid103 : TagValid target tag103 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob60⟩
lemma valid104 : TagValid target tag104 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob60⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw61 : List Nat := [15,240,3840,4369,8738,17652,63624]
lemma ob61 : NoBuild 65535 5821 8 avRaw61 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank61
lemma valid82 : TagValid target tag82 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob61⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw62 : List Nat := [15,240,4369,8738,20292,63624]
lemma ob62 : NoBuild 65535 4732 8 avRaw62 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank62
lemma valid102 : TagValid target tag102 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob62⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw63 : List Nat := [15,240,3840,4369,8738,17476,34952,61440]
lemma ob63 : NoBuild 65535 5821 9 avRaw63 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank63
lemma valid18 : TagValid target tag18 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob63⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw64 : List Nat := [15,240,7953,8738,24405,34952,61455]
lemma ob64 : NoBuild 65535 4733 7 avRaw64 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank64
lemma valid81 : TagValid target tag81 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob64⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw65 : List Nat := [15,240,7953,8751,17476,34952,61440]
lemma ob65 : NoBuild 65535 5805 8 avRaw65 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank65
lemma valid53 : TagValid target tag53 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob65⟩
lemma valid54 : TagValid target tag54 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob65⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw66 : List Nat := [15,240,3840,4369,8738,8946,17476,63624]
lemma ob66 : NoBuild 65535 4732 8 avRaw66 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank66
lemma valid14 : TagValid target tag14 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob66⟩
lemma valid41 : TagValid target tag41 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob66⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw67 : List Nat := [15,240,7953,8751,24405,34952,61999]
lemma ob67 : NoBuild 65535 4733 6 avRaw67 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank67
lemma valid52 : TagValid target tag52 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob67⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw68 : List Nat := [15,240,3840,4369,8738,17476,35064,61455]
lemma ob68 : NoBuild 65535 4733 8 avRaw68 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank68
lemma valid49 : TagValid target tag49 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob68⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw69 : List Nat := [15,240,4369,8738,20292,63624]
lemma ob69 : NoBuild 65535 4733 8 avRaw69 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank69
lemma valid51 : TagValid target tag51 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob69⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw70 : List Nat := [15,240,7953,8738,17476,34952,61440]
lemma ob70 : NoBuild 65535 5821 8 avRaw70 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank70
lemma valid64 : TagValid target tag64 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob70⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw71 : List Nat := [15,240,7953,8751,34952,62532]
lemma ob71 : NoBuild 65535 5821 7 avRaw71 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank71
lemma valid101 : TagValid target tag101 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob71⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw72 : List Nat := [15,3840,4369,8738,17476,35064,61680]
lemma ob72 : NoBuild 65535 4733 8 avRaw72 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank72
lemma valid35 : TagValid target tag35 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob72⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw73 : List Nat := [15,240,3840,4369,8738,8946,34952,62532]
lemma ob73 : NoBuild 65535 4732 8 avRaw73 :=
  selectLower sample1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank73
lemma valid48 : TagValid target tag48 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob73⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw74 : List Nat := [15,240,3840,4369,8738,17476,63624]
lemma ob74 : NoBuild 65535 5821 9 avRaw74 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank74
lemma valid72 : TagValid target tag72 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob74⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw76 : List Nat := [15,240,7953,8738,34952,62532]
lemma ob76 : NoBuild 65535 5821 8 avRaw76 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank76
lemma valid99 : TagValid target tag99 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob76⟩
lemma valid100 : TagValid target tag100 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob76⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw77 : List Nat := [15,240,4369,8738,20292,34952,61455]
lemma ob77 : NoBuild 65535 4733 8 avRaw77 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank77
lemma valid71 : TagValid target tag71 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob77⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw78 : List Nat := [15,240,3840,4369,8738,34952,62532]
lemma ob78 : NoBuild 65535 5821 9 avRaw78 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank78
lemma valid69 : TagValid target tag69 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob78⟩
lemma valid70 : TagValid target tag70 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob78⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw79 : List Nat := [15,240,3840,4369,8738,17476,63624,63736]
lemma ob79 : NoBuild 65535 4733 8 avRaw79 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank79
lemma valid5 : TagValid target tag5 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob79⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw80 : List Nat := [15,240,7953,8738,17476,34952,61455]
lemma ob80 : NoBuild 65535 4733 8 avRaw80 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank80
lemma valid80 : TagValid target tag80 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob80⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw81 : List Nat := [15,240,3840,4369,8751,34952,62532]
lemma ob81 : NoBuild 65535 5821 8 avRaw81 :=
  selectLower sample4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank81
lemma valid79 : TagValid target tag79 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob81⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw82 : List Nat := [15,240,7953,8738,17476,34952,61440]
lemma ob82 : NoBuild 65535 5805 9 avRaw82 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank82
lemma valid62 : TagValid target tag62 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob82⟩
lemma valid63 : TagValid target tag63 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob82⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw83 : List Nat := [15,240,3840,4369,17476,34952,61986]
lemma ob83 : NoBuild 65535 5805 9 avRaw83 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank83
lemma valid68 : TagValid target tag68 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob83⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw84 : List Nat := [15,240,3840,4369,8738,17476,34952,61455]
lemma ob84 : NoBuild 65535 4733 9 avRaw84 :=
  selectLower sample2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank84
lemma valid40 : TagValid target tag40 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob84⟩
lemma valid61 : TagValid target tag61 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob84⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
def avRaw85 : List Nat := [15,240,3840,4369,8738,17476,34952,61440]
lemma ob85 : NoBuild 65535 5805 9 avRaw85 :=
  selectLower sample3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) bank85
lemma valid7 : TagValid target tag7 :=
  ⟨by decide +kernel,by decide +kernel,
   selectLower grid8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ob85⟩
end PEqualNP.Outside.V_meta_124387__k15.Raw

namespace PEqualNP.Outside.V_meta_124387__k15.Raw
lemma allTags : TagEvidence := by
  intro t h
  simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
  · exact valid22
  · exact valid23
  · exact valid24
  · exact valid25
  · exact valid26
  · exact valid27
  · exact valid28
  · exact valid29
  · exact valid30
  · exact valid31
  · exact valid32
  · exact valid33
  · exact valid34
  · exact valid35
  · exact valid36
  · exact valid37
  · exact valid38
  · exact valid39
  · exact valid40
  · exact valid41
  · exact valid42
  · exact valid43
  · exact valid44
  · exact valid45
  · exact valid46
  · exact valid47
  · exact valid48
  · exact valid49
  · exact valid50
  · exact valid51
  · exact valid52
  · exact valid53
  · exact valid54
  · exact valid55
  · exact valid56
  · exact valid57
  · exact valid58
  · exact valid59
  · exact valid60
  · exact valid61
  · exact valid62
  · exact valid63
  · exact valid64
  · exact valid65
  · exact valid66
  · exact valid67
  · exact valid68
  · exact valid69
  · exact valid70
  · exact valid71
  · exact valid72
  · exact valid73
  · exact valid74
  · exact valid75
  · exact valid76
  · exact valid77
  · exact valid78
  · exact valid79
  · exact valid80
  · exact valid81
  · exact valid82
  · exact valid83
  · exact valid84
  · exact valid85
  · exact valid86
  · exact valid87
  · exact valid88
  · exact valid89
  · exact valid90
  · exact valid91
  · exact valid92
  · exact valid93
  · exact valid94
  · exact valid95
  · exact valid96
  · exact valid97
  · exact valid98
  · exact valid99
  · exact valid100
  · exact valid101
  · exact valid102
  · exact valid103
  · exact valid104
  · exact valid105
  · exact valid106
  · exact valid107
  · exact valid108
  · exact valid109
  · exact valid110
  · exact valid111
  · exact valid112
  · exact valid113
  · exact valid114
  · exact valid115
  · exact valid116
lemma exactRaw : Closed whole target 14 n0_0 := cond0 allTags _ (by simp [l0])
end PEqualNP.Outside.V_meta_124387__k15.Raw

theorem PEqualNP.Outside.V_meta_124387__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11806251060 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11806251060 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_124387__k15.witness, PEqualNP.Outside.V_meta_124387__k15.witnessFit, by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra! hs
    exact PEqualNP.Outside.V_meta_124387__k15.exactLower PEqualNP.Outside.V_meta_124387__k15.Raw.exactRaw C hm (by omega) hr
