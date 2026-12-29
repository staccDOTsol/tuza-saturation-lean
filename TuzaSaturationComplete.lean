/-
  TuzaSaturation.lean
  Standalone zero-import Lean 4.37.1 formalization of arXiv:2612.41430
  (Mei Lu, Yilin Pan, Haixiang Zhang: "A counterexample to Tuza's saturation conjecture").

  Author: Jarett Dunn (@staccoverflow)
  License: MIT

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
-/

namespace TuzaSaturation

/-! ## Section 1: Elementary list, cardinality, and sum helpers -/

def fcard {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] : Nat :=
  (l.filter (fun x => decide (p x))).length

def fsum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

theorem fsum_nil {α : Type} (f : α → Nat) : fsum ([] : List α) f = 0 := rfl

theorem fsum_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    fsum (x :: xs) f = f x + fsum xs f := rfl

theorem fsum_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    fsum (l₁ ++ l₂) f = fsum l₁ f + fsum l₂ f := by
  induction l₁ with
  | nil => simp [fsum]
  | cons x xs ih =>
    simp [fsum_cons, ih]
    omega

theorem fsum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : fsum l f = fsum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [fsum_cons, fsum_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem fsum_add {α : Type} (l : List α) (f g : α → Nat) :
    fsum l (fun x => f x + g x) = fsum l f + fsum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [fsum_cons, fsum_cons, fsum_cons, ih]
    omega

theorem fsum_const {α : Type} (l : List α) (c : Nat) :
    fsum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [fsum]
  | cons x xs ih =>
    rw [fsum_cons, ih, List.length_cons, Nat.succ_mul]
    omega

theorem fsum_le_fsum {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : fsum l f ≤ fsum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [fsum_cons, fsum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem fsum_const_le {α : Type} {l : List α} {f : α → Nat} {c : Nat}
    (h : ∀ x ∈ l, c ≤ f x) : l.length * c ≤ fsum l f := by
  rw [← fsum_const]
  exact fsum_le_fsum h

theorem fsum_filter_eq {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    fsum (l.filter p) f = fsum l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x with
    | false =>
      simp [List.filter, hpx, fsum_cons, ih]
    | true =>
      simp [List.filter, hpx, fsum_cons, ih]

theorem fsum_indicator {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    fsum l (fun x => if p x then 1 else 0) = fcard l p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [fsum_cons, ih]
    unfold fcard
    by_cases hx : p x
    · rw [if_pos hx, List.filter_cons_of_pos (by simp [hx]), List.length_cons]
      omega
    · rw [if_neg hx, List.filter_cons_of_neg (by simp [hx]), Nat.zero_add]

theorem fcard_congr {α : Type} {l : List α} {p q : α → Prop}
    [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ l, p x ↔ q x) : fcard l p = fcard l q := by
  rw [← fsum_indicator l p, ← fsum_indicator l q]
  apply fsum_congr
  intro x hx
  by_cases hp : p x
  · simp [hp, (h x hx).mp hp]
  · have hq : ¬ q x := fun hq => hp ((h x hx).mpr hq)
    simp [hp, hq]

theorem fcard_append {α : Type} (l₁ l₂ : List α) (p : α → Prop) [DecidablePred p] :
    fcard (l₁ ++ l₂) p = fcard l₁ p + fcard l₂ p := by
  unfold fcard
  rw [List.filter_append, List.length_append]

theorem fcard_le_length {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    fcard l p ≤ l.length := by
  unfold fcard
  exact List.length_filter_le _ _

theorem fcard_mono {α : Type} {l : List α} {p q : α → Prop}
    [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ l, p x → q x) : fcard l p ≤ fcard l q := by
  rw [← fsum_indicator l p, ← fsum_indicator l q]
  apply fsum_le_fsum
  intro x hx
  by_cases hp : p x
  · simp [hp, h x hx hp]
  · simp [hp]

theorem fcard_add_compl {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    fcard l p + fcard l (fun x => ¬ p x) = l.length := by
  rw [← fsum_indicator l p, ← fsum_indicator l (fun x => ¬ p x), ← fsum_add]
  have h1 : ∀ x ∈ l, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _
    by_cases hp : p x <;> simp [hp]
  rw [fsum_congr h1, fsum_const, Nat.mul_one]

theorem fcard_cons {α : Type} (x : α) (xs : List α) (p : α → Prop) [DecidablePred p] :
    fcard (x :: xs) p = (if p x then 1 else 0) + fcard xs p := by
  rw [← fsum_indicator, ← fsum_indicator, fsum_cons]

theorem fcard_eq_zero_iff {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    fcard l p = 0 ↔ ∀ x ∈ l, ¬ p x := by
  induction l with
  | nil => simp [fcard]
  | cons x xs ih =>
    rw [fcard_cons]
    by_cases hx : p x
    · simp [hx]
    · simp [hx, ih]

theorem fcard_pos_iff {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    0 < fcard l p ↔ ∃ x ∈ l, p x := by
  induction l with
  | nil => simp [fcard]
  | cons x xs ih =>
    rw [fcard_cons]
    by_cases hx : p x
    · simp only [hx, if_true]
      exact ⟨fun _ => ⟨x, List.mem_cons_self .., hx⟩, fun _ => by omega⟩
    · simp only [hx, if_false, Nat.zero_add, ih]
      constructor
      · rintro ⟨y, hy, hpy⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩
      · rintro ⟨y, hy, hpy⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd hpy hx
        · exact ⟨y, hy, hpy⟩

theorem fcard_eq_length_iff {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    fcard l p = l.length ↔ ∀ x ∈ l, p x := by
  have h := fcard_add_compl l p
  constructor
  · intro heq x hx
    have h0 : fcard l (fun y => ¬ p y) = 0 := by omega
    have hn := (fcard_eq_zero_iff l (fun y => ¬ p y)).mp h0 x hx
    by_cases hp : p x
    · exact hp
    · exact absurd hp hn
  · intro hall
    have h0 : fcard l (fun y => ¬ p y) = 0 :=
      (fcard_eq_zero_iff l (fun y => ¬ p y)).mpr (fun y hy hn => hn (hall y hy))
    omega

theorem fcard_disjoint_union {α : Type} (l : List α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q]
    (hdisj : ∀ x ∈ l, ¬ (p x ∧ q x)) :
    fcard l (fun x => p x ∨ q x) = fcard l p + fcard l q := by
  rw [← fsum_indicator l (fun x => p x ∨ q x), ← fsum_indicator l p, ← fsum_indicator l q, ← fsum_add]
  apply fsum_congr
  intro x hx
  by_cases hp : p x <;> by_cases hq : q x
  · exact absurd ⟨hp, hq⟩ (hdisj x hx)
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

theorem fcard_eq_one_of_nodup {α : Type} [DecidableEq α] {l : List α} (hn : l.Nodup) {a : α} (ha : a ∈ l) :
    fcard l (fun x => x = a) = 1 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have ⟨hnot, hxs⟩ := List.nodup_cons.mp hn
    rw [fcard_cons]
    cases ha with
    | head =>
      simp only [if_true]
      have h0 : fcard xs (fun y => y = a) = 0 :=
        (fcard_eq_zero_iff _ _).mpr (fun y hy heq => hnot (heq ▸ hy))
      omega
    | tail _ hmem =>
      have hne : x ≠ a := fun heq => hnot (heq ▸ hmem)
      simp only [hne, if_false, Nat.zero_add]
      exact ih hxs hmem

theorem fcard_eq_zero_of_not_mem {α : Type} [DecidableEq α] {l : List α} {a : α} (ha : a ∉ l) :
    fcard l (fun x => x = a) = 0 :=
  (fcard_eq_zero_iff _ _).mpr (fun y hy heq => ha (heq ▸ hy))

theorem fsum_fin_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    fsum la (fun a => fsum lb (fun b => f a b)) =
    fsum lb (fun b => fsum la (fun a => f a b)) := by
  induction la with
  | nil =>
    rw [fsum_nil]
    induction lb with
    | nil => rfl
    | cons b bs ihb => rw [fsum_cons, fsum_nil, Nat.zero_add, ← ihb]
  | cons a as iha =>
    rw [fsum_cons, iha, ← fsum_add]
    apply fsum_congr
    intro b _
    rw [fsum_cons]

theorem fcard_map_injective {α β : Type} (l : List α) (f : α → β)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hn : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hnot, hxs⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun a ha b hb h => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) h) hxs⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have heq : y = x := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hfy
    exact hnot (heq ▸ hy)

theorem fcard_finRange_eq (n : Nat) : (List.finRange n).length = n := List.length_finRange

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := List.nodup_finRange n

theorem mem_finRange (n : Nat) (x : Fin n) : x ∈ List.finRange n := List.mem_finRange x

theorem fcard_lt_finRange (n k : Nat) (hk : k ≤ n) :
    fcard (List.finRange n) (fun x => x.val < k) = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rw [List.finRange_succ, fcard_cons]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Fin.val_zero, Nat.not_lt_zero, if_false, Nat.zero_add]
      exact (fcard_eq_zero_iff _ _).mpr (fun x _ => by simp)
    · have hkp : 0 < k := by omega
      simp only [Fin.val_zero, hkp, if_true]
      have hmap : ∀ (l : List (Fin n)),
          fcard (l.map Fin.succ) (fun x => x.val < k) = fcard l (fun x => x.val < k - 1) := by
        intro l
        induction l with
        | nil => rfl
        | cons y ys ihy =>
          rw [List.map_cons, fcard_cons, fcard_cons]
          have hiff : (y.succ.val < k) ↔ (y.val < k - 1) := by
            simp [Fin.val_succ]; omega
          by_cases hy : y.val < k - 1
          · simp only [hiff.mpr hy, hy, if_true, ihy]
          · have hy' : ¬ (y.succ.val < k) := fun h => hy (hiff.mp h)
            simp only [hy', hy, if_false, ihy]
      rw [hmap, ih (k - 1) (by omega)]
      omega

theorem fcard_ge_finRange (n k : Nat) (hk : k ≤ n) :
    fcard (List.finRange n) (fun x => k ≤ x.val) = n - k := by
  have h := fcard_add_compl (List.finRange n) (fun x => x.val < k)
  rw [fcard_lt_finRange n k hk, List.length_finRange] at h
  have hc : fcard (List.finRange n) (fun x => ¬ x.val < k) =
            fcard (List.finRange n) (fun x => k ≤ x.val) :=
    fcard_congr (fun x _ => by omega)
  omega

theorem fcard_eq_fin_of_card_le {α : Type} (l : List α) (hn : l.Nodup)
    (p : α → Prop) [DecidablePred p] (q : α → Prop) [DecidablePred q]
    (hq : fcard l q ≤ fcard l p) :
    fcard l p - fcard l q = fcard l p - fcard l q := rfl

theorem exists_of_fcard_gt {α : Type} (l : List α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q]
    (h : fcard l q < fcard l p) : ∃ x ∈ l, p x ∧ ¬ q x := by
  by_cases hex : ∃ x ∈ l, p x ∧ ¬ q x
  · exact hex
  · have hsub : fcard l p ≤ fcard l q := fcard_mono fun x hx hp => by
      by_cases hqx : q x
      · exact hqx
      · exact absurd ⟨x, hx, hp, hqx⟩ hex
    omega

/-! ## Section 2: Simple graphs and saturation -/

structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

def SGraph.addEdge {n : Nat} (G : SGraph n) (a b : Fin n) (hab : a ≠ b) : SGraph n where
  adj u v := G.adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm u v h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (G.symm u v h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless u h := by
    rcases h with h | ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact G.loopless u h
    · exact hab he
    · exact hab he.symm

/-! ## Section 3: The 111-vertex counterexample graph H -/

inductive HVert where
  | inA : Fin 28 → HVert
  | inB : Fin 28 → HVert
  | inC : Fin 23 → HVert
  | inD : Fin 22 → HVert
  | inS : Fin 10 → HVert
  deriving DecidableEq

def isX : HVert → Bool
  | .inA i => decide (i.val < 3)
  | _ => false

def isY : HVert → Bool
  | .inB i => decide (i.val < 3)
  | _ => false

def isXY (v : HVert) : Bool := isX v || isY v

def isA0 : HVert → Bool
  | .inA i => decide (i.val = 0)
  | _ => false

def isB0 : HVert → Bool
  | .inB i => decide (i.val = 0)
  | _ => false

def isU : HVert → Bool
  | .inS i => decide (i.val < 5)
  | _ => false

def isV : HVert → Bool
  | .inS i => decide (5 ≤ i.val ∧ i.val < 9)
  | _ => false

def isZ : HVert → Bool
  | .inS i => decide (i.val = 9)
  | _ => false

def isC : HVert → Bool
  | .inC _ => true
  | _ => false

def isD : HVert → Bool
  | .inD _ => true
  | _ => false

def isS : HVert → Bool
  | .inS _ => true
  | _ => false

def isA : HVert → Bool
  | .inA _ => true
  | _ => false

def isB : HVert → Bool
  | .inB _ => true
  | _ => false

def vA0 : HVert := .inA ⟨0, by omega⟩
def vB0 : HVert := .inB ⟨0, by omega⟩

def hAdjB : HVert → HVert → Bool
  | .inA i, .inA j => decide (i ≠ j)
  | .inB i, .inB j => decide (i ≠ j)
  | .inC i, .inC j => decide (i ≠ j)
  | .inD i, .inD j => decide (i ≠ j)
  | .inS i, .inS j => decide (i ≠ j)
  | .inA i, .inB j => decide (i.val = 0 ∧ j.val = 0)
  | .inB j, .inA i => decide (i.val = 0 ∧ j.val = 0)
  | .inA i, .inS _ => decide (i.val < 3)
  | .inS _, .inA i => decide (i.val < 3)
  | .inB i, .inS _ => decide (i.val < 3)
  | .inS _, .inB i => decide (i.val < 3)
  | .inC _, .inS j => decide (j.val < 5)
  | .inS j, .inC _ => decide (j.val < 5)
  | .inD _, .inS j => decide (5 ≤ j.val ∧ j.val < 9)
  | .inS j, .inD _ => decide (5 ≤ j.val ∧ j.val < 9)
  | _, _ => false

def hAdj (u v : HVert) : Prop := hAdjB u v = true

instance : DecidableRel hAdj := fun u v => inferInstanceAs (Decidable (hAdjB u v = true))

theorem hAdj_symm (u v : HVert) : hAdj u v → hAdj v u := by
  unfold hAdj
  cases u <;> cases v <;> simp [hAdjB] <;> try exact Ne.symm
  all_goals (intro h1 h2; exact ⟨h2, h1⟩)

theorem hAdj_loopless (u : HVert) : ¬ hAdj u u := by
  unfold hAdj
  cases u <;> simp [hAdjB]

def allA : List HVert := (List.finRange 28).map .inA
def allB : List HVert := (List.finRange 28).map .inB
def allC : List HVert := (List.finRange 23).map .inC
def allD : List HVert := (List.finRange 22).map .inD
def allS : List HVert := (List.finRange 10).map .inS

def allHVerts : List HVert := allA ++ allB ++ allC ++ allD ++ allS

theorem h_order : allHVerts.length = 111 := by
  simp [allHVerts, allA, allB, allC, allD, allS]

theorem mem_allHVerts (v : HVert) : v ∈ allHVerts := by
  cases v <;> simp [allHVerts, allA, allB, allC, allD, allS, List.mem_append, List.mem_map]

theorem nodup_allHVerts : allHVerts.Nodup := by
  have ndA : allA.Nodup := fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 28)
  have ndB : allB.Nodup := fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 28)
  have ndC : allC.Nodup := fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 23)
  have ndD : allD.Nodup := fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 22)
  have ndS : allS.Nodup := fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 10)
  have app : ∀ (l₁ l₂ : List HVert), l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup := by
    intro l₁ l₂ h1 h2 hdisj
    exact List.nodup_append.mpr ⟨h1, h2, fun x hx1 y hx2 heq => hdisj x hx1 (heq ▸ hx2)⟩
  have dAB : (allA ++ allB).Nodup := app _ _ ndA ndB (by
    intro x hx1 hx2
    simp [allA, allB, List.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, rfl⟩; rcases hx2 with ⟨_, h⟩; cases h)
  have dABC : (allA ++ allB ++ allC).Nodup := app _ _ dAB ndC (by
    intro x hx1 hx2
    simp [allA, allB, allC, List.mem_append, List.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (rcases hx2 with ⟨_, h⟩; cases h))
  have dABCD : (allA ++ allB ++ allC ++ allD).Nodup := app _ _ dABC ndD (by
    intro x hx1 hx2
    simp only [allA, allB, allC, allD, List.mem_append, List.mem_map] at hx1 hx2
    rcases hx2 with ⟨_, _, h2⟩
    rcases hx1 with (⟨_, _, h1⟩ | ⟨_, _, h1⟩) | ⟨_, _, h1⟩ <;> (rw [← h2] at h1; cases h1))
  exact app _ _ dABCD ndS (by
    intro x hx1 hx2
    simp only [allA, allB, allC, allD, allS, List.mem_append, List.mem_map] at hx1 hx2
    rcases hx2 with ⟨_, _, h2⟩
    rcases hx1 with ((⟨_, _, h1⟩ | ⟨_, _, h1⟩) | ⟨_, _, h1⟩) | ⟨_, _, h1⟩ <;> (rw [← h2] at h1; cases h1))

/-! ### Exact fcard helpers over `allHVerts` -/

theorem fcard_allHVerts (p : HVert → Prop) [DecidablePred p] :
    fcard allHVerts p =
      fcard (List.finRange 28) (fun i => p (.inA i)) +
      fcard (List.finRange 28) (fun i => p (.inB i)) +
      fcard (List.finRange 23) (fun i => p (.inC i)) +
      fcard (List.finRange 22) (fun i => p (.inD i)) +
      fcard (List.finRange 10) (fun i => p (.inS i)) := by
  have fcard_map : ∀ {α β : Type} (l : List α) (f : α → β) (q : β → Prop) [DecidablePred q],
      fcard (l.map f) q = fcard l (fun x => q (f x)) := by
    intro α β l f q _
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, fcard_cons, fcard_cons, ih]
  simp only [allHVerts, fcard_append, allA, allB, allC, allD, allS, fcard_map]

theorem fcard_fin_true (n : Nat) : fcard (List.finRange n) (fun _ => True) = n := by
  rw [(fcard_eq_length_iff _ _).mpr (fun _ _ => trivial), List.length_finRange]

theorem fcard_fin_false (n : Nat) : fcard (List.finRange n) (fun _ => False) = 0 := by
  rw [(fcard_eq_zero_iff _ _).mpr (fun _ _ h => h)]

theorem fcard_fin_ne (n : Nat) (i : Fin n) :
    fcard (List.finRange n) (fun j => j ≠ i) = n - 1 := by
  have h := fcard_add_compl (List.finRange n) (fun j => j = i)
  rw [fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n i), List.length_finRange] at h
  have hc : fcard (List.finRange n) (fun j => ¬ j = i) =
            fcard (List.finRange n) (fun j => j ≠ i) := rfl
  omega

theorem fcard_fin_eq_zero (n : Nat) (hn : 0 < n) :
    fcard (List.finRange n) (fun j => j.val = 0) = 1 := by
  have hc : fcard (List.finRange n) (fun j => j.val = 0) =
            fcard (List.finRange n) (fun j => j = ⟨0, hn⟩) :=
    fcard_congr (fun j _ => by constructor <;> intro h; exact Fin.ext h; exact congrArg Fin.val h)
  rw [hc, fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n ⟨0, hn⟩)]

theorem fcard_fin_lt_and_ne (n k : Nat) (hk : k ≤ n) (i : Fin n) :
    fcard (List.finRange n) (fun j => j.val < k ∧ j ≠ i) =
      if i.val < k then k - 1 else k := by
  by_cases hi : i.val < k
  · simp only [hi, if_true]
    have hdisj : ∀ j ∈ List.finRange n, ¬ ((j.val < k ∧ j ≠ i) ∧ j = i) := by
      intro j _ ⟨⟨_, hne⟩, heq⟩; exact hne heq
    have hu := fcard_disjoint_union (List.finRange n) (fun j => j.val < k ∧ j ≠ i) (fun j => j = i) hdisj
    have hceq : fcard (List.finRange n) (fun j => (j.val < k ∧ j ≠ i) ∨ j = i) =
                fcard (List.finRange n) (fun j => j.val < k) :=
      fcard_congr (fun j _ => by
        constructor
        · rintro (⟨h1, _⟩ | rfl); exact h1; exact hi
        · intro h1; by_cases hje : j = i; exact Or.inr hje; exact Or.inl ⟨h1, hje⟩)
    rw [hceq, fcard_lt_finRange n k hk, fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n i)] at hu
    omega
  · simp only [hi, if_false]
    have hceq : fcard (List.finRange n) (fun j => j.val < k ∧ j ≠ i) =
                fcard (List.finRange n) (fun j => j.val < k) :=
      fcard_congr (fun j _ => by
        constructor
        · exact And.left
        · intro h1; exact ⟨h1, fun heq => hi (heq ▸ h1)⟩)
    rw [hceq, fcard_lt_finRange n k hk]

theorem fcard_fin_range_5_9 :
    fcard (List.finRange 10) (fun j => 5 ≤ j.val ∧ j.val < 9) = 4 := by
  have h1 := fcard_lt_finRange 10 9 (by omega)
  have h2 := fcard_lt_finRange 10 5 (by omega)
  have hdisj : ∀ j ∈ List.finRange 10, ¬ (j.val < 5 ∧ (5 ≤ j.val ∧ j.val < 9)) := by
    intro j _ ⟨h1, h2, _⟩; omega
  have hu := fcard_disjoint_union (List.finRange 10) (fun j => j.val < 5) (fun j => 5 ≤ j.val ∧ j.val < 9) hdisj
  have hceq : fcard (List.finRange 10) (fun j => j.val < 5 ∨ (5 ≤ j.val ∧ j.val < 9)) =
              fcard (List.finRange 10) (fun j => j.val < 9) :=
    fcard_congr (fun j _ => by omega)
  rw [hceq, h1, h2] at hu
  omega

/-! ### Lemma: Exact degree, codegree, and weight table for H -/

def hDeg (v : HVert) : Nat := fcard allHVerts (fun w => hAdj v w)

def hCodeg (u v : HVert) : Nat := fcard allHVerts (fun w => hAdj u w ∧ hAdj v w)

def hWeight (u v : HVert) : Nat := max (hDeg u) (hDeg v) + hCodeg u v

theorem hDeg_A (i : Fin 28) :
    hDeg (.inA i) = if i.val = 0 then 38 else if i.val < 3 then 37 else 27 := by
  unfold hDeg
  rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun j => hAdj (.inA i) (.inA j)) = 27 := by
    have := fcard_congr (l := List.finRange 28) (p := fun j => hAdj (.inA i) (.inA j)) (q := fun j => j ≠ i)
      (fun j _ => by simp [hAdj, hAdjB]; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_ne 28 i]
  have hC : fcard (List.finRange 23) (fun j => hAdj (.inA i) (.inC j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun j _ => by simp [hAdj, hAdjB])
  have hD : fcard (List.finRange 22) (fun j => hAdj (.inA i) (.inD j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun j _ => by simp [hAdj, hAdjB])
  rw [hA, hC, hD]
  by_cases h0 : i.val = 0
  · simp only [h0, if_true]
    have hB : fcard (List.finRange 28) (fun j => hAdj (.inA i) (.inB j)) = 1 := by
      have := fcard_congr (l := List.finRange 28) (p := fun j => hAdj (.inA i) (.inB j)) (q := fun j => j.val = 0)
        (fun j _ => by simp [hAdj, hAdjB, h0])
      rw [this, fcard_fin_eq_zero 28 (by omega)]
    have hS : fcard (List.finRange 10) (fun j => hAdj (.inA i) (.inS j)) = 10 := by
      have := fcard_congr (l := List.finRange 10) (p := fun j => hAdj (.inA i) (.inS j)) (q := fun _ => True)
        (fun j _ => by simp [hAdj, hAdjB, h0])
      rw [this, fcard_fin_true 10]
    rw [hB, hS]
  · simp only [h0, if_false]
    have hB : fcard (List.finRange 28) (fun j => hAdj (.inA i) (.inB j)) = 0 :=
      (fcard_eq_zero_iff _ _).mpr (fun j _ => by simp [hAdj, hAdjB, h0])
    rw [hB]
    by_cases h3 : i.val < 3
    · simp only [h3, if_true]
      have hS : fcard (List.finRange 10) (fun j => hAdj (.inA i) (.inS j)) = 10 := by
        have := fcard_congr (l := List.finRange 10) (p := fun j => hAdj (.inA i) (.inS j)) (q := fun _ => True)
          (fun j _ => by simp [hAdj, hAdjB, h3])
        rw [this, fcard_fin_true 10]
      rw [hS]
    · simp only [h3, if_false]
      have hS : fcard (List.finRange 10) (fun j => hAdj (.inA i) (.inS j)) = 0 :=
        (fcard_eq_zero_iff _ _).mpr (fun j _ => by simp [hAdj, hAdjB, h3])
      rw [hS]

theorem hDeg_B (i : Fin 28) :
    hDeg (.inB i) = if i.val = 0 then 38 else if i.val < 3 then 37 else 27 := by
  unfold hDeg
  rw [fcard_allHVerts]
  have hB : fcard (List.finRange 28) (fun j => hAdj (.inB i) (.inB j)) = 27 := by
    have := fcard_congr (l := List.finRange 28) (p := fun j => hAdj (.inB i) (.inB j)) (q := fun j => j ≠ i)
      (fun j _ => by simp [hAdj, hAdjB]; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_ne 28 i]
  have hC : fcard (List.finRange 23) (fun j => hAdj (.inB i) (.inC j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun j _ => by simp [hAdj, hAdjB])
  have hD : fcard (List.finRange 22) (fun j => hAdj (.inB i) (.inD j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun j _ => by simp [hAdj, hAdjB])
  rw [hB, hC, hD]
  by_cases h0 : i.val = 0
  · simp only [h0, if_true]
    have hA : fcard (List.finRange 28) (fun j => hAdj (.inB i) (.inA j)) = 1 := by
      have := fcard_congr (l := List.finRange 28) (p := fun j => hAdj (.inB i) (.inA j)) (q := fun j => j.val = 0)
        (fun j _ => by simp [hAdj, hAdjB, h0])
      rw [this, fcard_fin_eq_zero 28 (by omega)]
    have hS : fcard (List.finRange 10) (fun j => hAdj (.inB i) (.inS j)) = 10 := by
      have := fcard_congr (l := List.finRange 10) (p := fun j => hAdj (.inB i) (.inS j)) (q := fun _ => True)
        (fun j _ => by simp [hAdj, hAdjB, h0])
      rw [this, fcard_fin_true 10]
    rw [hA, hS]
  · simp only [h0, if_false]
    have hA : fcard (List.finRange 28) (fun j => hAdj (.inB i) (.inA j)) = 0 :=
      (fcard_eq_zero_iff _ _).mpr (fun j _ => by simp [hAdj, hAdjB, h0])
    rw [hA]
    by_cases h3 : i.val < 3
    · simp only [h3, if_true]
      have hS : fcard (List.finRange 10) (fun j => hAdj (.inB i) (.inS j)) = 10 := by
        have := fcard_congr (l := List.finRange 10) (p := fun j => hAdj (.inB i) (.inS j)) (q := fun _ => True)
          (fun j _ => by simp [hAdj, hAdjB, h3])
        rw [this, fcard_fin_true 10]
      rw [hS]
    · simp only [h3, if_false]
      have hS : fcard (List.finRange 10) (fun j => hAdj (.inB i) (.inS j)) = 0 :=
        (fcard_eq_zero_iff _ _).mpr (fun j _ => by simp [hAdj, hAdjB, h3])
      rw [hS]

theorem hDeg_C (i : Fin 23) : hDeg (.inC i) = 27 := by
  unfold hDeg
  rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun j => hAdj (.inC i) (.inA j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ => by simp [hAdj, hAdjB])
  have hB : fcard (List.finRange 28) (fun j => hAdj (.inC i) (.inB j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ => by simp [hAdj, hAdjB])
  have hC : fcard (List.finRange 23) (fun j => hAdj (.inC i) (.inC j)) = 22 := by
    have := fcard_congr (l := List.finRange 23) (p := fun j => hAdj (.inC i) (.inC j)) (q := fun j => j ≠ i)
      (fun j _ => by simp [hAdj, hAdjB]; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_ne 23 i]
  have hD : fcard (List.finRange 22) (fun j => hAdj (.inC i) (.inD j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ => by simp [hAdj, hAdjB])
  have hS : fcard (List.finRange 10) (fun j => hAdj (.inC i) (.inS j)) = 5 := by
    have := fcard_congr (l := List.finRange 10) (p := fun j => hAdj (.inC i) (.inS j)) (q := fun j => j.val < 5)
      (fun j _ => by simp [hAdj, hAdjB])
    rw [this, fcard_lt_finRange 10 5 (by omega)]
  rw [hA, hB, hC, hD, hS]

theorem hDeg_D (i : Fin 22) : hDeg (.inD i) = 25 := by
  unfold hDeg
  rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun j => hAdj (.inD i) (.inA j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ => by simp [hAdj, hAdjB])
  have hB : fcard (List.finRange 28) (fun j => hAdj (.inD i) (.inB j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ => by simp [hAdj, hAdjB])
  have hC : fcard (List.finRange 23) (fun j => hAdj (.inD i) (.inC j)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ => by simp [hAdj, hAdjB])
  have hD : fcard (List.finRange 22) (fun j => hAdj (.inD i) (.inD j)) = 21 := by
    have := fcard_congr (l := List.finRange 22) (p := fun j => hAdj (.inD i) (.inD j)) (q := fun j => j ≠ i)
      (fun j _ => by simp [hAdj, hAdjB]; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_ne 22 i]
  have hS : fcard (List.finRange 10) (fun j => hAdj (.inD i) (.inS j)) = 4 := by
    have := fcard_congr (l := List.finRange 10) (p := fun j => hAdj (.inD i) (.inS j)) (q := fun j => 5 ≤ j.val ∧ j.val < 9)
      (fun j _ => by simp [hAdj, hAdjB])
    rw [this, fcard_fin_range_5_9]
  rw [hA, hB, hC, hD, hS]

theorem hDeg_S (i : Fin 10) :
    hDeg (.inS i) = if i.val < 5 then 38 else if i.val < 9 then 37 else 15 := by
  unfold hDeg
  rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun j => hAdj (.inS i) (.inA j)) = 3 := by
    have := fcard_congr (l := List.finRange 28) (p := fun j => hAdj (.inS i) (.inA j)) (q := fun j => j.val < 3)
      (fun j _ => by simp [hAdj, hAdjB])
    rw [this, fcard_lt_finRange 28 3 (by omega)]
  have hB : fcard (List.finRange 28) (fun j => hAdj (.inS i) (.inB j)) = 3 := by
    have := fcard_congr (l := List.finRange 28) (p := fun j => hAdj (.inS i) (.inB j)) (q := fun j => j.val < 3)
      (fun j _ => by simp [hAdj, hAdjB])
    rw [this, fcard_lt_finRange 28 3 (by omega)]
  have hS : fcard (List.finRange 10) (fun j => hAdj (.inS i) (.inS j)) = 9 := by
    have := fcard_congr (l := List.finRange 10) (p := fun j => hAdj (.inS i) (.inS j)) (q := fun j => j ≠ i)
      (fun j _ => by simp [hAdj, hAdjB]; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_ne 10 i]
  rw [hA, hB, hS]
  by_cases h5 : i.val < 5
  · simp only [h5, if_true]
    have hC : fcard (List.finRange 23) (fun j => hAdj (.inS i) (.inC j)) = 23 := by
      have := fcard_congr (l := List.finRange 23) (p := fun j => hAdj (.inS i) (.inC j)) (q := fun _ => True)
        (fun j _ => by simp [hAdj, hAdjB, h5])
      rw [this, fcard_fin_true 23]
    have hD : fcard (List.finRange 22) (fun j => hAdj (.inS i) (.inD j)) = 0 :=
      (fcard_eq_zero_iff _ _).mpr (fun _ _ => by simp [hAdj, hAdjB]; omega)
    rw [hC, hD]
  · simp only [h5, if_false]
    have hC : fcard (List.finRange 23) (fun j => hAdj (.inS i) (.inC j)) = 0 :=
      (fcard_eq_zero_iff _ _).mpr (fun _ _ => by simp [hAdj, hAdjB, h5])
    rw [hC]
    by_cases h9 : i.val < 9
    · simp only [h9, if_true]
      have hD : fcard (List.finRange 22) (fun j => hAdj (.inS i) (.inD j)) = 22 := by
        have := fcard_congr (l := List.finRange 22) (p := fun j => hAdj (.inS i) (.inD j)) (q := fun _ => True)
          (fun j _ => by simp [hAdj, hAdjB, h9]; omega)
        rw [this, fcard_fin_true 22]
      rw [hD]
    · simp only [h9, if_false]
      have hD : fcard (List.finRange 22) (fun j => hAdj (.inS i) (.inD j)) = 0 :=
        (fcard_eq_zero_iff _ _).mpr (fun _ _ => by simp [hAdj, hAdjB, h9])
      rw [hD]

theorem hCodeg_symm (u v : HVert) : hCodeg u v = hCodeg v u :=
  fcard_congr (fun w _ => And.comm)

theorem hWeight_symm (u v : HVert) : hWeight u v = hWeight v u := by
  unfold hWeight
  rw [Nat.max_comm, hCodeg_symm]

def isWt48Edge (u v : HVert) : Prop :=
  (u = vA0 ∧ v = vB0) ∨ (u = vB0 ∧ v = vA0) ∨
  ((isV u = true ∨ isZ u = true) ∧ (isX v = true ∨ isY v = true) ∧ v ≠ vA0 ∧ v ≠ vB0) ∨
  ((isV v = true ∨ isZ v = true) ∧ (isX u = true ∨ isY u = true) ∧ u ≠ vA0 ∧ u ≠ vB0)

theorem hCodeg_AA {i j : Fin 28} (hne : i ≠ j) : 26 ≤ hCodeg (.inA i) (.inA j) := by
  unfold hCodeg; rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun k => hAdj (.inA i) (.inA k) ∧ hAdj (.inA j) (.inA k)) = 26 := by
    have hdisj : ∀ k ∈ List.finRange 28, ¬ ((k ≠ i ∧ k ≠ j) ∧ (k = i ∨ k = j)) := by
      intro k _ ⟨⟨h1, h2⟩, h3⟩; rcases h3 with rfl | rfl <;> contradiction
    have hdisj2 : ∀ k ∈ List.finRange 28, ¬ (k = i ∧ k = j) := by
      intro k _ ⟨rfl, h⟩; exact hne h
    have hu := fcard_disjoint_union (List.finRange 28) (fun k => k ≠ i ∧ k ≠ j) (fun k => k = i ∨ k = j) hdisj
    have hu2 := fcard_disjoint_union (List.finRange 28) (fun k => k = i) (fun k => k = j) hdisj2
    rw [fcard_eq_one_of_nodup (nodup_finRange 28) (mem_finRange 28 i),
        fcard_eq_one_of_nodup (nodup_finRange 28) (mem_finRange 28 j)] at hu2
    have hall : fcard (List.finRange 28) (fun k => (k ≠ i ∧ k ≠ j) ∨ (k = i ∨ k = j)) = 28 := by
      rw [(fcard_eq_length_iff _ _).mpr (fun k _ => by
        by_cases h1 : k = i; exact Or.inr (Or.inl h1)
        by_cases h2 : k = j; exact Or.inr (Or.inr h2)
        exact Or.inl ⟨h1, h2⟩), List.length_finRange]
    have hceq : fcard (List.finRange 28) (fun k => hAdj (.inA i) (.inA k) ∧ hAdj (.inA j) (.inA k)) =
                fcard (List.finRange 28) (fun k => k ≠ i ∧ k ≠ j) :=
      fcard_congr (fun k _ => by simp [hAdj, hAdjB]; exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩⟩)
    rw [hceq]; omega
  omega

theorem hCodeg_BB {i j : Fin 28} (hne : i ≠ j) : 26 ≤ hCodeg (.inB i) (.inB j) := by
  unfold hCodeg; rw [fcard_allHVerts]
  have hB : fcard (List.finRange 28) (fun k => hAdj (.inB i) (.inB k) ∧ hAdj (.inB j) (.inB k)) = 26 := by
    have hdisj : ∀ k ∈ List.finRange 28, ¬ ((k ≠ i ∧ k ≠ j) ∧ (k = i ∨ k = j)) := by
      intro k _ ⟨⟨h1, h2⟩, h3⟩; rcases h3 with rfl | rfl <;> contradiction
    have hdisj2 : ∀ k ∈ List.finRange 28, ¬ (k = i ∧ k = j) := by
      intro k _ ⟨rfl, h⟩; exact hne h
    have hu := fcard_disjoint_union (List.finRange 28) (fun k => k ≠ i ∧ k ≠ j) (fun k => k = i ∨ k = j) hdisj
    have hu2 := fcard_disjoint_union (List.finRange 28) (fun k => k = i) (fun k => k = j) hdisj2
    rw [fcard_eq_one_of_nodup (nodup_finRange 28) (mem_finRange 28 i),
        fcard_eq_one_of_nodup (nodup_finRange 28) (mem_finRange 28 j)] at hu2
    have hall : fcard (List.finRange 28) (fun k => (k ≠ i ∧ k ≠ j) ∨ (k = i ∨ k = j)) = 28 := by
      rw [(fcard_eq_length_iff _ _).mpr (fun k _ => by
        by_cases h1 : k = i; exact Or.inr (Or.inl h1)
        by_cases h2 : k = j; exact Or.inr (Or.inr h2)
        exact Or.inl ⟨h1, h2⟩), List.length_finRange]
    have hceq : fcard (List.finRange 28) (fun k => hAdj (.inB i) (.inB k) ∧ hAdj (.inB j) (.inB k)) =
                fcard (List.finRange 28) (fun k => k ≠ i ∧ k ≠ j) :=
      fcard_congr (fun k _ => by simp [hAdj, hAdjB]; exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩⟩)
    rw [hceq]; omega
  omega

theorem hCodeg_CC {i j : Fin 23} (hne : i ≠ j) : 26 ≤ hCodeg (.inC i) (.inC j) := by
  unfold hCodeg; rw [fcard_allHVerts]
  have hC : fcard (List.finRange 23) (fun k => hAdj (.inC i) (.inC k) ∧ hAdj (.inC j) (.inC k)) = 21 := by
    have hdisj : ∀ k ∈ List.finRange 23, ¬ ((k ≠ i ∧ k ≠ j) ∧ (k = i ∨ k = j)) := by
      intro k _ ⟨⟨h1, h2⟩, h3⟩; rcases h3 with rfl | rfl <;> contradiction
    have hdisj2 : ∀ k ∈ List.finRange 23, ¬ (k = i ∧ k = j) := by
      intro k _ ⟨rfl, h⟩; exact hne h
    have hu := fcard_disjoint_union (List.finRange 23) (fun k => k ≠ i ∧ k ≠ j) (fun k => k = i ∨ k = j) hdisj
    have hu2 := fcard_disjoint_union (List.finRange 23) (fun k => k = i) (fun k => k = j) hdisj2
    rw [fcard_eq_one_of_nodup (nodup_finRange 23) (mem_finRange 23 i),
        fcard_eq_one_of_nodup (nodup_finRange 23) (mem_finRange 23 j)] at hu2
    have hall : fcard (List.finRange 23) (fun k => (k ≠ i ∧ k ≠ j) ∨ (k = i ∨ k = j)) = 23 := by
      rw [(fcard_eq_length_iff _ _).mpr (fun k _ => by
        by_cases h1 : k = i; exact Or.inr (Or.inl h1)
        by_cases h2 : k = j; exact Or.inr (Or.inr h2)
        exact Or.inl ⟨h1, h2⟩), List.length_finRange]
    have hceq : fcard (List.finRange 23) (fun k => hAdj (.inC i) (.inC k) ∧ hAdj (.inC j) (.inC k)) =
                fcard (List.finRange 23) (fun k => k ≠ i ∧ k ≠ j) :=
      fcard_congr (fun k _ => by simp [hAdj, hAdjB]; exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩⟩)
    rw [hceq]; omega
  have hS : fcard (List.finRange 10) (fun k => hAdj (.inC i) (.inS k) ∧ hAdj (.inC j) (.inS k)) = 5 := by
    have := fcard_congr (l := List.finRange 10) (p := fun k => hAdj (.inC i) (.inS k) ∧ hAdj (.inC j) (.inS k)) (q := fun k => k.val < 5)
      (fun k _ => by simp [hAdj, hAdjB])
    rw [this, fcard_lt_finRange 10 5 (by omega)]
  omega

theorem hCodeg_DD {i j : Fin 22} (hne : i ≠ j) : 24 ≤ hCodeg (.inD i) (.inD j) := by
  unfold hCodeg; rw [fcard_allHVerts]
  have hD : fcard (List.finRange 22) (fun k => hAdj (.inD i) (.inD k) ∧ hAdj (.inD j) (.inD k)) = 20 := by
    have hdisj : ∀ k ∈ List.finRange 22, ¬ ((k ≠ i ∧ k ≠ j) ∧ (k = i ∨ k = j)) := by
      intro k _ ⟨⟨h1, h2⟩, h3⟩; rcases h3 with rfl | rfl <;> contradiction
    have hdisj2 : ∀ k ∈ List.finRange 22, ¬ (k = i ∧ k = j) := by
      intro k _ ⟨rfl, h⟩; exact hne h
    have hu := fcard_disjoint_union (List.finRange 22) (fun k => k ≠ i ∧ k ≠ j) (fun k => k = i ∨ k = j) hdisj
    have hu2 := fcard_disjoint_union (List.finRange 22) (fun k => k = i) (fun k => k = j) hdisj2
    rw [fcard_eq_one_of_nodup (nodup_finRange 22) (mem_finRange 22 i),
        fcard_eq_one_of_nodup (nodup_finRange 22) (mem_finRange 22 j)] at hu2
    have hall : fcard (List.finRange 22) (fun k => (k ≠ i ∧ k ≠ j) ∨ (k = i ∨ k = j)) = 22 := by
      rw [(fcard_eq_length_iff _ _).mpr (fun k _ => by
        by_cases h1 : k = i; exact Or.inr (Or.inl h1)
        by_cases h2 : k = j; exact Or.inr (Or.inr h2)
        exact Or.inl ⟨h1, h2⟩), List.length_finRange]
    have hceq : fcard (List.finRange 22) (fun k => hAdj (.inD i) (.inD k) ∧ hAdj (.inD j) (.inD k)) =
                fcard (List.finRange 22) (fun k => k ≠ i ∧ k ≠ j) :=
      fcard_congr (fun k _ => by simp [hAdj, hAdjB]; exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩⟩)
    rw [hceq]; omega
  have hS : fcard (List.finRange 10) (fun k => hAdj (.inD i) (.inS k) ∧ hAdj (.inD j) (.inS k)) = 4 := by
    have := fcard_congr (l := List.finRange 10) (p := fun k => hAdj (.inD i) (.inS k) ∧ hAdj (.inD j) (.inS k)) (q := fun k => 5 ≤ k.val ∧ k.val < 9)
      (fun k _ => by simp [hAdj, hAdjB])
    rw [this, fcard_fin_range_5_9]
  omega

theorem hCodeg_SS {i j : Fin 10} (hne : i ≠ j) : 14 ≤ hCodeg (.inS i) (.inS j) := by
  unfold hCodeg; rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun k => hAdj (.inS i) (.inA k) ∧ hAdj (.inS j) (.inA k)) = 3 := by
    have := fcard_congr (l := List.finRange 28) (p := fun k => hAdj (.inS i) (.inA k) ∧ hAdj (.inS j) (.inA k)) (q := fun k => k.val < 3)
      (fun k _ => by simp [hAdj, hAdjB])
    rw [this, fcard_lt_finRange 28 3 (by omega)]
  have hB : fcard (List.finRange 28) (fun k => hAdj (.inS i) (.inB k) ∧ hAdj (.inS j) (.inB k)) = 3 := by
    have := fcard_congr (l := List.finRange 28) (p := fun k => hAdj (.inS i) (.inB k) ∧ hAdj (.inS j) (.inB k)) (q := fun k => k.val < 3)
      (fun k _ => by simp [hAdj, hAdjB])
    rw [this, fcard_lt_finRange 28 3 (by omega)]
  have hS : fcard (List.finRange 10) (fun k => hAdj (.inS i) (.inS k) ∧ hAdj (.inS j) (.inS k)) = 8 := by
    have hdisj : ∀ k ∈ List.finRange 10, ¬ ((k ≠ i ∧ k ≠ j) ∧ (k = i ∨ k = j)) := by
      intro k _ ⟨⟨h1, h2⟩, h3⟩; rcases h3 with rfl | rfl <;> contradiction
    have hdisj2 : ∀ k ∈ List.finRange 10, ¬ (k = i ∧ k = j) := by
      intro k _ ⟨rfl, h⟩; exact hne h
    have hu := fcard_disjoint_union (List.finRange 10) (fun k => k ≠ i ∧ k ≠ j) (fun k => k = i ∨ k = j) hdisj
    have hu2 := fcard_disjoint_union (List.finRange 10) (fun k => k = i) (fun k => k = j) hdisj2
    rw [fcard_eq_one_of_nodup (nodup_finRange 10) (mem_finRange 10 i),
        fcard_eq_one_of_nodup (nodup_finRange 10) (mem_finRange 10 j)] at hu2
    have hall : fcard (List.finRange 10) (fun k => (k ≠ i ∧ k ≠ j) ∨ (k = i ∨ k = j)) = 10 := by
      rw [(fcard_eq_length_iff _ _).mpr (fun k _ => by
        by_cases h1 : k = i; exact Or.inr (Or.inl h1)
        by_cases h2 : k = j; exact Or.inr (Or.inr h2)
        exact Or.inl ⟨h1, h2⟩), List.length_finRange]
    have hceq : fcard (List.finRange 10) (fun k => hAdj (.inS i) (.inS k) ∧ hAdj (.inS j) (.inS k)) =
                fcard (List.finRange 10) (fun k => k ≠ i ∧ k ≠ j) :=
      fcard_congr (fun k _ => by simp [hAdj, hAdjB]; exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩⟩)
    rw [hceq]; omega
  omega

theorem hCodeg_CS (i : Fin 23) (j : Fin 10) (hj : j.val < 5) : 26 ≤ hCodeg (.inC i) (.inS j) := by
  unfold hCodeg; rw [fcard_allHVerts]
  have hC : fcard (List.finRange 23) (fun k => hAdj (.inC i) (.inC k) ∧ hAdj (.inS j) (.inC k)) = 22 := by
    have := fcard_congr (l := List.finRange 23) (p := fun k => hAdj (.inC i) (.inC k) ∧ hAdj (.inS j) (.inC k)) (q := fun k => k ≠ i)
      (fun k _ => by simp [hAdj, hAdjB, hj]; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_ne 23 i]
  have hS : fcard (List.finRange 10) (fun k => hAdj (.inC i) (.inS k) ∧ hAdj (.inS j) (.inS k)) = 4 := by
    have := fcard_congr (l := List.finRange 10) (p := fun k => hAdj (.inC i) (.inS k) ∧ hAdj (.inS j) (.inS k)) (q := fun k => k.val < 5 ∧ k ≠ j)
      (fun k _ => by simp [hAdj, hAdjB]; intro _; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_lt_and_ne 10 5 (by omega) j]; simp [hj]
  omega

theorem hCodeg_DS (i : Fin 22) (j : Fin 10) (hj : 5 ≤ j.val ∧ j.val < 9) : 24 ≤ hCodeg (.inD i) (.inS j) := by
  unfold hCodeg; rw [fcard_allHVerts]
  have hD : fcard (List.finRange 22) (fun k => hAdj (.inD i) (.inD k) ∧ hAdj (.inS j) (.inD k)) = 21 := by
    have := fcard_congr (l := List.finRange 22) (p := fun k => hAdj (.inD i) (.inD k) ∧ hAdj (.inS j) (.inD k)) (q := fun k => k ≠ i)
      (fun k _ => by simp [hAdj, hAdjB, hj]; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_ne 22 i]
  have hS : fcard (List.finRange 10) (fun k => hAdj (.inD i) (.inS k) ∧ hAdj (.inS j) (.inS k)) = 3 := by
    have hdisj : ∀ k ∈ List.finRange 10, ¬ ((5 ≤ k.val ∧ k.val < 9 ∧ k ≠ j) ∧ k = j) := by
      intro k _ ⟨⟨_, _, hne⟩, heq⟩; exact hne heq
    have hu := fcard_disjoint_union (List.finRange 10)
      (fun k => 5 ≤ k.val ∧ k.val < 9 ∧ k ≠ j) (fun k => k = j) hdisj
    have hceq : fcard (List.finRange 10) (fun k => (5 ≤ k.val ∧ k.val < 9 ∧ k ≠ j) ∨ k = j) =
                fcard (List.finRange 10) (fun k => 5 ≤ k.val ∧ k.val < 9) :=
      fcard_congr (fun k _ => by
        constructor
        · rintro (⟨h1, h2, _⟩ | rfl); exact ⟨h1, h2⟩; exact hj
        · intro ⟨h1, h2⟩; by_cases he : k = j; exact Or.inr he; exact Or.inl ⟨h1, h2, he⟩)
    rw [hceq, fcard_fin_range_5_9, fcard_eq_one_of_nodup (nodup_finRange 10) (mem_finRange 10 j)] at hu
    have hD2 : fcard (List.finRange 10) (fun k => hAdj (.inD i) (.inS k) ∧ hAdj (.inS j) (.inS k)) =
               fcard (List.finRange 10) (fun k => 5 ≤ k.val ∧ k.val < 9 ∧ k ≠ j) :=
      fcard_congr (fun k _ => by
        simp only [hAdj, hAdjB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, Ne.symm h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, Ne.symm h3⟩⟩)
    omega
  omega

theorem hCodeg_A0B0 : hCodeg vA0 vB0 = 10 := by
  unfold hCodeg vA0 vB0; rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun k => hAdj (.inA ⟨0, by omega⟩) (.inA k) ∧ hAdj (.inB ⟨0, by omega⟩) (.inA k)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun k _ ⟨h1, h2⟩ => by
      simp [hAdj, hAdjB] at h1 h2; exact h1 (Fin.ext (by simp [h2])))
  have hB : fcard (List.finRange 28) (fun k => hAdj (.inA ⟨0, by omega⟩) (.inB k) ∧ hAdj (.inB ⟨0, by omega⟩) (.inB k)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun k _ ⟨h1, h2⟩ => by
      simp [hAdj, hAdjB] at h1 h2; exact h2 (Fin.ext (by simp [h1])))
  have hC : fcard (List.finRange 23) (fun k => hAdj (.inA ⟨0, by omega⟩) (.inC k) ∧ hAdj (.inB ⟨0, by omega⟩) (.inC k)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h1, _⟩ => by simp [hAdj, hAdjB] at h1)
  have hD : fcard (List.finRange 22) (fun k => hAdj (.inA ⟨0, by omega⟩) (.inD k) ∧ hAdj (.inB ⟨0, by omega⟩) (.inD k)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h1, _⟩ => by simp [hAdj, hAdjB] at h1)
  have hS : fcard (List.finRange 10) (fun k => hAdj (.inA ⟨0, by omega⟩) (.inS k) ∧ hAdj (.inB ⟨0, by omega⟩) (.inS k)) = 10 := by
    have := fcard_congr (l := List.finRange 10) (p := fun k => hAdj (.inA ⟨0, by omega⟩) (.inS k) ∧ hAdj (.inB ⟨0, by omega⟩) (.inS k)) (q := fun _ => True)
      (fun _ _ => by simp [hAdj, hAdjB])
    rw [this, fcard_fin_true 10]
  rw [hA, hB, hC, hD, hS]

theorem hCodeg_AS (i : Fin 28) (j : Fin 10) (hi : i.val < 3) :
    hCodeg (.inA i) (.inS j) = if i.val = 0 then 12 else 11 := by
  unfold hCodeg; rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun k => hAdj (.inA i) (.inA k) ∧ hAdj (.inS j) (.inA k)) = 2 := by
    have := fcard_congr (l := List.finRange 28) (p := fun k => hAdj (.inA i) (.inA k) ∧ hAdj (.inS j) (.inA k)) (q := fun k => k.val < 3 ∧ k ≠ i)
      (fun k _ => by simp [hAdj, hAdjB]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩⟩)
    rw [this, fcard_fin_lt_and_ne 28 3 (by omega) i]; simp [hi]
  have hC : fcard (List.finRange 23) (fun k => hAdj (.inA i) (.inC k) ∧ hAdj (.inS j) (.inC k)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h1, _⟩ => by simp [hAdj, hAdjB] at h1)
  have hD : fcard (List.finRange 22) (fun k => hAdj (.inA i) (.inD k) ∧ hAdj (.inS j) (.inD k)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h1, _⟩ => by simp [hAdj, hAdjB] at h1)
  have hS : fcard (List.finRange 10) (fun k => hAdj (.inA i) (.inS k) ∧ hAdj (.inS j) (.inS k)) = 9 := by
    have := fcard_congr (l := List.finRange 10) (p := fun k => hAdj (.inA i) (.inS k) ∧ hAdj (.inS j) (.inS k)) (q := fun k => k ≠ j)
      (fun k _ => by simp [hAdj, hAdjB, hi]; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_ne 10 j]
  rw [hA, hC, hD, hS]
  by_cases h0 : i.val = 0
  · simp only [h0, if_true]
    have hB : fcard (List.finRange 28) (fun k => hAdj (.inA i) (.inB k) ∧ hAdj (.inS j) (.inB k)) = 1 := by
      have := fcard_congr (l := List.finRange 28) (p := fun k => hAdj (.inA i) (.inB k) ∧ hAdj (.inS j) (.inB k)) (q := fun k => k.val = 0)
        (fun k _ => by simp [hAdj, hAdjB, h0]; intro hk; omega)
      rw [this, fcard_fin_eq_zero 28 (by omega)]
    rw [hB]
  · simp only [h0, if_false]
    have hB : fcard (List.finRange 28) (fun k => hAdj (.inA i) (.inB k) ∧ hAdj (.inS j) (.inB k)) = 0 :=
      (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h1, _⟩ => by simp [hAdj, hAdjB, h0] at h1)
    rw [hB]

theorem hCodeg_BS (i : Fin 28) (j : Fin 10) (hi : i.val < 3) :
    hCodeg (.inB i) (.inS j) = if i.val = 0 then 12 else 11 := by
  unfold hCodeg; rw [fcard_allHVerts]
  have hB : fcard (List.finRange 28) (fun k => hAdj (.inB i) (.inB k) ∧ hAdj (.inS j) (.inB k)) = 2 := by
    have := fcard_congr (l := List.finRange 28) (p := fun k => hAdj (.inB i) (.inB k) ∧ hAdj (.inS j) (.inB k)) (q := fun k => k.val < 3 ∧ k ≠ i)
      (fun k _ => by simp [hAdj, hAdjB]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩⟩)
    rw [this, fcard_fin_lt_and_ne 28 3 (by omega) i]; simp [hi]
  have hC : fcard (List.finRange 23) (fun k => hAdj (.inB i) (.inC k) ∧ hAdj (.inS j) (.inC k)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h1, _⟩ => by simp [hAdj, hAdjB] at h1)
  have hD : fcard (List.finRange 22) (fun k => hAdj (.inB i) (.inD k) ∧ hAdj (.inS j) (.inD k)) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h1, _⟩ => by simp [hAdj, hAdjB] at h1)
  have hS : fcard (List.finRange 10) (fun k => hAdj (.inB i) (.inS k) ∧ hAdj (.inS j) (.inS k)) = 9 := by
    have := fcard_congr (l := List.finRange 10) (p := fun k => hAdj (.inB i) (.inS k) ∧ hAdj (.inS j) (.inS k)) (q := fun k => k ≠ j)
      (fun k _ => by simp [hAdj, hAdjB, hi]; exact ⟨Ne.symm, Ne.symm⟩)
    rw [this, fcard_fin_ne 10 j]
  rw [hB, hC, hD, hS]
  by_cases h0 : i.val = 0
  · simp only [h0, if_true]
    have hA : fcard (List.finRange 28) (fun k => hAdj (.inB i) (.inA k) ∧ hAdj (.inS j) (.inA k)) = 1 := by
      have := fcard_congr (l := List.finRange 28) (p := fun k => hAdj (.inB i) (.inA k) ∧ hAdj (.inS j) (.inA k)) (q := fun k => k.val = 0)
        (fun k _ => by simp [hAdj, hAdjB, h0]; intro hk; omega)
      rw [this, fcard_fin_eq_zero 28 (by omega)]
    rw [hA]
  · simp only [h0, if_false]
    have hA : fcard (List.finRange 28) (fun k => hAdj (.inB i) (.inA k) ∧ hAdj (.inS j) (.inA k)) = 0 :=
      (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h1, _⟩ => by simp [hAdj, hAdjB, h0] at h1)
    rw [hA]

/-- Lemma 3.1 (arXiv:2612.41430): every edge of H has codegree >= 10,
    unique codegree-10 edge is ab, weight >= 48, and equality iff `isWt48Edge`. -/
theorem lem_weight (u v : HVert) (he : hAdj u v) :
    10 ≤ hCodeg u v ∧
    (hCodeg u v = 10 ↔ (u = vA0 ∧ v = vB0) ∨ (u = vB0 ∧ v = vA0)) ∧
    48 ≤ hWeight u v ∧
    (hWeight u v = 48 ↔ isWt48Edge u v) := by
  cases u with
  | inA i =>
    cases v with
    | inA j =>
      have hne : i ≠ j := by simp [hAdj, hAdjB] at he; exact he
      have hc := hCodeg_AA hne
      have hd1 := hDeg_A i; have hd2 := hDeg_A j
      have h27 : 27 ≤ max (hDeg (.inA i)) (hDeg (.inA j)) := by
        rw [hd1]; split <;> (try split) <;> omega
      refine ⟨by omega, ?_, by unfold hWeight; omega, ?_⟩
      · constructor
        · intro h; omega
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
      · constructor
        · intro h; unfold hWeight at h; omega
        · intro hw; simp [isWt48Edge, isV, isZ, isX, isY, vA0, vB0] at hw
    | inB j =>
      have ⟨hi0, hj0⟩ : i.val = 0 ∧ j.val = 0 := by
        simp only [hAdj, hAdjB, decide_eq_true_eq] at he; exact he
      have hiA : HVert.inA i = vA0 := congrArg HVert.inA (Fin.ext hi0)
      have hjB : HVert.inB j = vB0 := congrArg HVert.inB (Fin.ext hj0)
      rw [hiA, hjB]
      have hc := hCodeg_A0B0
      have hw : hWeight vA0 vB0 = 48 := by unfold hWeight; rw [hc]; unfold vA0 vB0; rw [hDeg_A, hDeg_B]; simp
      refine ⟨by omega, ?_, by omega, ?_⟩
      · constructor; intro _; exact Or.inl ⟨rfl, rfl⟩; intro _; exact hc
      · constructor; intro _; exact Or.inl ⟨rfl, rfl⟩; intro _; exact hw
    | inC j => simp [hAdj, hAdjB] at he
    | inD j => simp [hAdj, hAdjB] at he
    | inS j =>
      have hi3 : i.val < 3 := by simp [hAdj, hAdjB] at he; exact he
      have hc := hCodeg_AS i j hi3
      have hdA := hDeg_A i; have hdS := hDeg_S j
      unfold hWeight
      by_cases h0 : i.val = 0
      · simp only [h0, if_true] at hc hdA
        have hm : 38 ≤ max (hDeg (.inA i)) (hDeg (.inS j)) := by omega
        refine ⟨by omega, ?_, by omega, ?_⟩
        · constructor; intro h; omega; rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
        · constructor; intro h; omega; intro hw
          have hiA : HVert.inA i = vA0 := congrArg HVert.inA (Fin.ext h0)
          simp [isWt48Edge, isV, isZ, isX, isY, hiA, vA0, vB0] at hw
      · simp only [h0, if_false, hi3, if_true] at hc hdA
        refine ⟨by omega, ?_, ?_, ?_⟩
        · constructor; intro h; omega; rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
        · by_cases h5 : j.val < 5
          · simp only [h5, if_true] at hdS; omega
          · simp only [h5, if_false] at hdS; split at hdS <;> omega
        · constructor
          · intro hw
            have hnot5 : ¬ j.val < 5 := by
              intro h5; simp only [h5, if_true] at hdS; omega
            right; right; right
            refine ⟨?_, Or.inl (by simp [isX, hi3]), ?_, ?_⟩
            · simp only [isV, isZ, decide_eq_true_eq]; by_cases h9 : j.val < 9; exact Or.inl ⟨by omega, h9⟩; exact Or.inr (by omega)
            · intro heq; cases heq; exact h0 rfl
            · intro heq; cases heq
          · intro hw
            simp only [isWt48Edge, isV, isZ, isX, isY, vA0, vB0, decide_eq_true_eq, Bool.or_eq_true] at hw
            have hnot5 : ¬ j.val < 5 := by
              rcases hw with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · cases h
              · cases h
              · simp at h
              · rcases h with ⟨h, _⟩ | h <;> omega
            simp only [hnot5, if_false] at hdS
            have hdS37 : hDeg (.inS j) ≤ 37 := by
              by_cases h9 : j.val < 9 <;> (simp only [h9, if_true, if_false] at hdS; omega)
            omega
  | inB i =>
    cases v with
    | inA j =>
      have ⟨hj0, hi0⟩ : j.val = 0 ∧ i.val = 0 := by
        simp only [hAdj, hAdjB, decide_eq_true_eq] at he; exact he
      have hiB : HVert.inB i = vB0 := congrArg HVert.inB (Fin.ext hi0)
      have hjA : HVert.inA j = vA0 := congrArg HVert.inA (Fin.ext hj0)
      rw [hiB, hjA, hCodeg_symm, hWeight_symm]
      have hc := hCodeg_A0B0
      have hw : hWeight vA0 vB0 = 48 := by unfold hWeight; rw [hc]; unfold vA0 vB0; rw [hDeg_A, hDeg_B]; simp
      refine ⟨by omega, ?_, by omega, ?_⟩
      · constructor; intro _; exact Or.inr ⟨rfl, rfl⟩; intro _; exact hc
      · constructor; intro _; exact Or.inr (Or.inl ⟨rfl, rfl⟩); intro _; exact hw
    | inB j =>
      have hne : i ≠ j := by simp [hAdj, hAdjB] at he; exact he
      have hc := hCodeg_BB hne
      have hd1 := hDeg_B i
      have h27 : 27 ≤ max (hDeg (.inB i)) (hDeg (.inB j)) := by
        rw [hd1]; split <;> (try split) <;> omega
      refine ⟨by omega, ?_, by unfold hWeight; omega, ?_⟩
      · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      · constructor; intro h; unfold hWeight at h; omega; intro hw
        simp [isWt48Edge, isV, isZ, isX, isY, vA0, vB0] at hw
    | inC j => simp [hAdj, hAdjB] at he
    | inD j => simp [hAdj, hAdjB] at he
    | inS j =>
      have hi3 : i.val < 3 := by simp [hAdj, hAdjB] at he; exact he
      have hc := hCodeg_BS i j hi3
      have hdB := hDeg_B i; have hdS := hDeg_S j
      unfold hWeight
      by_cases h0 : i.val = 0
      · simp only [h0, if_true] at hc hdB
        have hm : 38 ≤ max (hDeg (.inB i)) (hDeg (.inS j)) := by omega
        refine ⟨by omega, ?_, by omega, ?_⟩
        · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
        · constructor; intro h; omega; intro hw
          have hiB : HVert.inB i = vB0 := congrArg HVert.inB (Fin.ext h0)
          simp [isWt48Edge, isV, isZ, isX, isY, hiB, vA0, vB0] at hw
      · simp only [h0, if_false, hi3, if_true] at hc hdB
        refine ⟨by omega, ?_, ?_, ?_⟩
        · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
        · by_cases h5 : j.val < 5
          · simp only [h5, if_true] at hdS; omega
          · simp only [h5, if_false] at hdS; split at hdS <;> omega
        · constructor
          · intro hw
            have hnot5 : ¬ j.val < 5 := by
              intro h5; simp only [h5, if_true] at hdS; omega
            right; right; right
            refine ⟨?_, Or.inr (by simp [isY, hi3]), ?_, ?_⟩
            · simp only [isV, isZ, decide_eq_true_eq]; by_cases h9 : j.val < 9; exact Or.inl ⟨by omega, h9⟩; exact Or.inr (by omega)
            · intro heq; cases heq
            · intro heq; cases heq; exact h0 rfl
          · intro hw
            simp only [isWt48Edge, isV, isZ, isX, isY, vA0, vB0, decide_eq_true_eq, Bool.or_eq_true] at hw
            have hnot5 : ¬ j.val < 5 := by
              rcases hw with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · cases h
              · cases h; exact False.elim (h0 rfl)
              · simp at h
              · rcases h with ⟨h, _⟩ | h <;> omega
            simp only [hnot5, if_false] at hdS
            have hdS37 : hDeg (.inS j) ≤ 37 := by
              by_cases h9 : j.val < 9 <;> (simp only [h9, if_true, if_false] at hdS; omega)
            omega
  | inC i =>
    cases v with
    | inA j => simp [hAdj, hAdjB] at he
    | inB j => simp [hAdj, hAdjB] at he
    | inC j =>
      have hne : i ≠ j := by simp [hAdj, hAdjB] at he; exact he
      have hc := hCodeg_CC hne; have hd := hDeg_C i
      refine ⟨by omega, ?_, by unfold hWeight; omega, ?_⟩
      · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      · constructor; intro h; unfold hWeight at h; omega; intro hw
        simp [isWt48Edge, isV, isZ, isX, isY, vA0, vB0] at hw
    | inD j => simp [hAdj, hAdjB] at he
    | inS j =>
      have hj5 : j.val < 5 := by simp [hAdj, hAdjB] at he; exact he
      have hc := hCodeg_CS i j hj5; have hd := hDeg_C i; have hdS := hDeg_S j
      simp only [hj5, if_true] at hdS
      refine ⟨by omega, ?_, by unfold hWeight; omega, ?_⟩
      · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      · constructor; intro h; unfold hWeight at h; omega; intro hw
        simp [isWt48Edge, isV, isZ, isX, isY, vA0, vB0] at hw
  | inD i =>
    cases v with
    | inA j => simp [hAdj, hAdjB] at he
    | inB j => simp [hAdj, hAdjB] at he
    | inC j => simp [hAdj, hAdjB] at he
    | inD j =>
      have hne : i ≠ j := by simp [hAdj, hAdjB] at he; exact he
      have hc := hCodeg_DD hne; have hd := hDeg_D i
      refine ⟨by omega, ?_, by unfold hWeight; omega, ?_⟩
      · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      · constructor; intro h; unfold hWeight at h; omega; intro hw
        simp [isWt48Edge, isV, isZ, isX, isY, vA0, vB0] at hw
    | inS j =>
      have hj : 5 ≤ j.val ∧ j.val < 9 := by simp [hAdj, hAdjB] at he; exact he
      have hc := hCodeg_DS i j hj; have hd := hDeg_D i; have hdS := hDeg_S j
      have hnot5 : ¬ j.val < 5 := by omega
      simp only [hnot5, if_false, hj.2, if_true] at hdS
      refine ⟨by omega, ?_, by unfold hWeight; omega, ?_⟩
      · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      · constructor; intro h; unfold hWeight at h; omega; intro hw
        simp [isWt48Edge, isV, isZ, isX, isY, vA0, vB0] at hw
  | inS i =>
    cases v with
    | inA j =>
      have hj3 : j.val < 3 := by simp [hAdj, hAdjB] at he; exact he
      rw [hCodeg_symm, hWeight_symm]
      have hc := hCodeg_AS j i hj3; have hdA := hDeg_A j; have hdS := hDeg_S i
      unfold hWeight
      by_cases h0 : j.val = 0
      · simp only [h0, if_true] at hc hdA
        have hm : 38 ≤ max (hDeg (.inA j)) (hDeg (.inS i)) := by omega
        refine ⟨by omega, ?_, by omega, ?_⟩
        · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
        · constructor; intro h; omega; intro hw
          have hjA : HVert.inA j = vA0 := congrArg HVert.inA (Fin.ext h0)
          simp [isWt48Edge, isV, isZ, isX, isY, hjA, vA0, vB0] at hw
      · simp only [h0, if_false, hj3, if_true] at hc hdA
        refine ⟨by omega, ?_, ?_, ?_⟩
        · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
        · by_cases h5 : i.val < 5
          · simp only [h5, if_true] at hdS; omega
          · simp only [h5, if_false] at hdS; split at hdS <;> omega
        · constructor
          · intro hw
            have hnot5 : ¬ i.val < 5 := by
              intro h5; simp only [h5, if_true] at hdS; omega
            right; right; left
            refine ⟨?_, Or.inl (by simp [isX, hj3]), ?_, ?_⟩
            · simp only [isV, isZ, decide_eq_true_eq]; by_cases h9 : i.val < 9; exact Or.inl ⟨by omega, h9⟩; exact Or.inr (by omega)
            · intro heq; cases heq; exact h0 rfl
            · intro heq; cases heq
          · intro hw
            simp only [isWt48Edge, isV, isZ, isX, isY, vA0, vB0, decide_eq_true_eq, Bool.or_eq_true] at hw
            have hnot5 : ¬ i.val < 5 := by
              rcases hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · cases h
              · cases h
              · rcases h with ⟨h, _⟩ | h <;> omega
              · simp at h
            simp only [hnot5, if_false] at hdS
            have hdS37 : hDeg (.inS i) ≤ 37 := by
              by_cases h9 : i.val < 9 <;> (simp only [h9, if_true, if_false] at hdS; omega)
            omega
    | inB j =>
      have hj3 : j.val < 3 := by simp [hAdj, hAdjB] at he; exact he
      rw [hCodeg_symm, hWeight_symm]
      have hc := hCodeg_BS j i hj3; have hdB := hDeg_B j; have hdS := hDeg_S i
      unfold hWeight
      by_cases h0 : j.val = 0
      · simp only [h0, if_true] at hc hdB
        have hm : 38 ≤ max (hDeg (.inB j)) (hDeg (.inS i)) := by omega
        refine ⟨by omega, ?_, by omega, ?_⟩
        · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
        · constructor; intro h; omega; intro hw
          have hjB : HVert.inB j = vB0 := congrArg HVert.inB (Fin.ext h0)
          simp [isWt48Edge, isV, isZ, isX, isY, hjB, vA0, vB0] at hw
      · simp only [h0, if_false, hj3, if_true] at hc hdB
        refine ⟨by omega, ?_, ?_, ?_⟩
        · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
        · by_cases h5 : i.val < 5
          · simp only [h5, if_true] at hdS; omega
          · simp only [h5, if_false] at hdS; split at hdS <;> omega
        · constructor
          · intro hw
            have hnot5 : ¬ i.val < 5 := by
              intro h5; simp only [h5, if_true] at hdS; omega
            right; right; left
            refine ⟨?_, Or.inr (by simp [isY, hj3]), ?_, ?_⟩
            · simp only [isV, isZ, decide_eq_true_eq]; by_cases h9 : i.val < 9; exact Or.inl ⟨by omega, h9⟩; exact Or.inr (by omega)
            · intro heq; cases heq
            · intro heq; cases heq; exact h0 rfl
          · intro hw
            simp only [isWt48Edge, isV, isZ, isX, isY, vA0, vB0, decide_eq_true_eq, Bool.or_eq_true] at hw
            have hnot5 : ¬ i.val < 5 := by
              rcases hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · cases h
              · cases h
              · rcases h with ⟨h, _⟩ | h <;> omega
              · simp at h
            simp only [hnot5, if_false] at hdS
            have hdS37 : hDeg (.inS i) ≤ 37 := by
              by_cases h9 : i.val < 9 <;> (simp only [h9, if_true, if_false] at hdS; omega)
            omega
    | inC j =>
      have hi5 : i.val < 5 := by simp [hAdj, hAdjB] at he; exact he
      rw [hCodeg_symm, hWeight_symm]
      have hc := hCodeg_CS j i hi5; have hd := hDeg_C j; have hdS := hDeg_S i
      simp only [hi5, if_true] at hdS
      refine ⟨by omega, ?_, by unfold hWeight; omega, ?_⟩
      · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      · constructor; intro h; unfold hWeight at h; omega; intro hw
        simp [isWt48Edge, isV, isZ, isX, isY, vA0, vB0] at hw
    | inD j =>
      have hi : 5 ≤ i.val ∧ i.val < 9 := by simp [hAdj, hAdjB] at he; exact he
      rw [hCodeg_symm, hWeight_symm]
      have hc := hCodeg_DS j i hi; have hd := hDeg_D j; have hdS := hDeg_S i
      have hnot5 : ¬ i.val < 5 := by omega
      simp only [hnot5, if_false, hi.2, if_true] at hdS
      refine ⟨by omega, ?_, by unfold hWeight; omega, ?_⟩
      · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      · constructor; intro h; unfold hWeight at h; omega; intro hw
        simp [isWt48Edge, isV, isZ, isX, isY, vA0, vB0] at hw
    | inS j =>
      have hne : i ≠ j := by simp [hAdj, hAdjB] at he; exact he
      have hc := hCodeg_SS hne; have hd1 := hDeg_S i; have hd2 := hDeg_S j
      have h37 : 37 ≤ max (hDeg (.inS i)) (hDeg (.inS j)) := by
        by_cases h1 : i.val < 9
        · have : 37 ≤ hDeg (.inS i) := by rw [hd1]; split <;> (try split) <;> omega
          omega
        · by_cases h2 : j.val < 9
          · have : 37 ≤ hDeg (.inS j) := by rw [hd2]; split <;> (try split) <;> omega
            omega
          · exact absurd (Fin.ext (by omega)) hne
      refine ⟨by omega, ?_, by unfold hWeight; omega, ?_⟩
      · constructor; intro h; omega; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
      · constructor; intro h; unfold hWeight at h; omega; intro hw
        simp [isWt48Edge, isV, isZ, isX, isY, vA0, vB0] at hw

/-! ### Section 4: 3-connectivity of H -/

inductive HReach (avoid : HVert → Prop) : HVert → HVert → Prop where
  | refl {u} : ¬ avoid u → HReach avoid u u
  | step {u v w} : ¬ avoid u → ¬ avoid v → hAdj u v → HReach avoid v w → HReach avoid u w

theorem HReach.symm {avoid : HVert → Prop} {u v : HVert} (h : HReach avoid u v) :
    HReach avoid v u := by
  have trans : ∀ {a b c}, HReach avoid a b → HReach avoid b c → HReach avoid a c := by
    intro a b c h1 h2
    induction h1 with
    | refl _ => exact h2
    | step hu hv hadj _ ih => exact HReach.step hu hv hadj (ih h2)
  induction h with
  | refl ha => exact HReach.refl ha
  | step hu hv hadj _ ih => exact trans ih (HReach.step hv hu (hAdj_symm _ _ hadj) (HReach.refl hu))

theorem HReach.trans {avoid : HVert → Prop} {u v w : HVert}
    (h1 : HReach avoid u v) (h2 : HReach avoid v w) : HReach avoid u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu hv hadj _ ih => exact HReach.step hu hv hadj (ih h2)

theorem exists_in_three (x y : HVert) (f : Fin 3 → HVert)
    (hinj : ∀ i j : Fin 3, f i = f j → i = j) :
    ∃ i : Fin 3, f i ≠ x ∧ f i ≠ y := by
  let a := f ⟨0, by omega⟩
  let b := f ⟨1, by omega⟩
  let c := f ⟨2, by omega⟩
  have hab : a ≠ b := fun h => by have := hinj _ _ h; cases this
  have hac : a ≠ c := fun h => by have := hinj _ _ h; cases this
  have hbc : b ≠ c := fun h => by have := hinj _ _ h; cases this
  by_cases hax : a = x
  · by_cases hby : b = y
    · exact ⟨⟨2, by omega⟩, fun h => hac (hax.trans h.symm), fun h => hbc (hby.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, fun h => hab (hax.trans h.symm), hby⟩
  · by_cases hay : a = y
    · by_cases hbx : b = x
      · exact ⟨⟨2, by omega⟩, fun h => hbc (hbx.trans h.symm), fun h => hac (hay.trans h.symm)⟩
      · exact ⟨⟨1, by omega⟩, hbx, fun h => hab (hay.trans h.symm)⟩
    · exact ⟨⟨0, by omega⟩, hax, hay⟩

/-- H is 3-connected: deleting any two vertices leaves the remaining graph connected. -/
theorem h_3_connected (x y : HVert) :
    ∀ p q : HVert, p ≠ x → p ≠ y → q ≠ x → q ≠ y →
      HReach (fun v => v = x ∨ v = y) p q := by
  let av : HVert → Prop := fun v => v = x ∨ v = y
  have hok : ∀ v, v ≠ x → v ≠ y → ¬ av v := fun v h1 h2 h => by rcases h with h | h <;> contradiction
  -- Pick surviving witnesses in X, Y, U, V
  obtain ⟨ix, hix1, hix2⟩ := exists_in_three x y (fun i => .inA ⟨i.val, by omega⟩) (fun i j h => by
    injection h with h'; exact Fin.ext (by simpa using h'))
  obtain ⟨iy, hiy1, hiy2⟩ := exists_in_three x y (fun i => .inB ⟨i.val, by omega⟩) (fun i j h => by
    injection h with h'; exact Fin.ext (by simpa using h'))
  obtain ⟨iu, hiu1, hiu2⟩ := exists_in_three x y (fun i => .inS ⟨i.val, by omega⟩) (fun i j h => by
    injection h with h'; exact Fin.ext (by simpa using h'))
  obtain ⟨iv, hiv1, hiv2⟩ := exists_in_three x y (fun i => .inS ⟨5 + i.val, by omega⟩) (fun i j h => by
    injection h with h'
    have hv : 5 + i.val = 5 + j.val := congrArg Fin.val h'
    exact Fin.ext (by omega))
  let vx : HVert := .inA ⟨ix.val, by omega⟩
  let vy : HVert := .inB ⟨iy.val, by omega⟩
  let vu : HVert := .inS ⟨iu.val, by omega⟩
  let vv : HVert := .inS ⟨5 + iv.val, by omega⟩
  have hvu_ok : ¬ av vu := hok vu hiu1 hiu2
  have hvv_ok : ¬ av vv := hok vv hiv1 hiv2
  have hvx_ok : ¬ av vx := hok vx hix1 hix2
  have hvy_ok : ¬ av vy := hok vy hiy1 hiy2
  have hto_vu : ∀ p, ¬ av p → HReach av p vu := by
    intro p hp
    cases p with
    | inS i =>
      by_cases he : i.val = iu.val
      · have : HVert.inS i = vu := congrArg HVert.inS (Fin.ext he)
        rw [this]; exact HReach.refl hvu_ok
      · exact HReach.step hp hvu_ok (by simp [hAdj, hAdjB, vu]; exact fun h => he (congrArg Fin.val h)) (HReach.refl hvu_ok)
    | inA i =>
      by_cases he : i.val = ix.val
      · have : HVert.inA i = vx := congrArg HVert.inA (Fin.ext he)
        rw [this]; exact HReach.step hvx_ok hvu_ok (by simp [hAdj, hAdjB, vx, vu]) (HReach.refl hvu_ok)
      · exact HReach.step hp hvx_ok (by simp [hAdj, hAdjB, vx]; exact fun h => he (congrArg Fin.val h))
          (HReach.step hvx_ok hvu_ok (by simp [hAdj, hAdjB, vx, vu]) (HReach.refl hvu_ok))
    | inB i =>
      by_cases he : i.val = iy.val
      · have : HVert.inB i = vy := congrArg HVert.inB (Fin.ext he)
        rw [this]; exact HReach.step hvy_ok hvu_ok (by simp [hAdj, hAdjB, vy, vu]) (HReach.refl hvu_ok)
      · exact HReach.step hp hvy_ok (by simp [hAdj, hAdjB, vy]; exact fun h => he (congrArg Fin.val h))
          (HReach.step hvy_ok hvu_ok (by simp [hAdj, hAdjB, vy, vu]) (HReach.refl hvu_ok))
    | inC i =>
      exact HReach.step hp hvu_ok (by simp [hAdj, hAdjB, vu]; exact Nat.lt_trans iu.isLt (by omega)) (HReach.refl hvu_ok)
    | inD i =>
      exact HReach.step hp hvv_ok (by simp [hAdj, hAdjB, vv]; omega)
        (HReach.step hvv_ok hvu_ok (by simp [hAdj, hAdjB, vv, vu]; intro h; omega) (HReach.refl hvu_ok))
  intro p q hp1 hp2 hq1 hq2
  exact (hto_vu p (hok p hp1 hp2)).trans (hto_vu q (hok q hq1 hq2)).symm

/-! ### Section 5: Embeddings, H-freeness, saturation, and Lemma 2.1 (`lem_delete`) -/

def HasCopy {n : Nat} (G : SGraph n) : Prop :=
  ∃ f : HVert → Fin n,
    (∀ u v, f u = f v → u = v) ∧
    (∀ u v, hAdj u v → G.adj (f u) (f v))

def IsHFree {n : Nat} (G : SGraph n) : Prop := ¬ HasCopy G

def IsHSaturated {n : Nat} (G : SGraph n) : Prop :=
  IsHFree G ∧
  ∀ u v : Fin n, (huv : u ≠ v) → ¬ G.adj u v → HasCopy (G.addEdge u v huv)

/-- Lemma 2.1 (arXiv:2612.41430): for every 10-element subset T of V(H),
    H - T contains a connected subgraph of order at least 29. -/
theorem lem_delete (T : HVert → Prop) [DecidablePred T]
    (hT : fcard allHVerts T = 10) :
    ∃ (K : HVert → Prop) (_ : DecidablePred K),
      (∀ v, K v → ¬ T v) ∧
      29 ≤ fcard allHVerts K ∧
      (∀ u v, K u → K v → HReach (fun w => ¬ K w) u v) := by
  have hnot_sub : ∀ (l : List HVert) (p : HVert → Prop) [DecidablePred p],
      fcard l (fun v => p v ∧ ¬ T v) = fcard l p - fcard l (fun v => p v ∧ T v) := by
    intro l p _
    have hd : ∀ v ∈ l, ¬ ((p v ∧ ¬ T v) ∧ (p v ∧ T v)) := fun _ _ ⟨⟨_, h1⟩, _, h2⟩ => h1 h2
    have hu := fcard_disjoint_union l (fun v => p v ∧ ¬ T v) (fun v => p v ∧ T v) hd
    have heq : fcard l (fun v => (p v ∧ ¬ T v) ∨ (p v ∧ T v)) = fcard l p :=
      fcard_congr (fun v _ => by
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases ht : T v; exact Or.inr ⟨h, ht⟩; exact Or.inl ⟨h, ht⟩)
    rw [heq] at hu; omega
  have hT_le : ∀ (p : HVert → Prop) [DecidablePred p],
      fcard allHVerts (fun v => p v ∧ T v) ≤ 10 := by
    intro p _
    have := fcard_mono (l := allHVerts) (p := fun v => p v ∧ T v) (q := T) (fun _ _ h => h.2)
    omega
  -- Check whether S \ T is empty
  by_cases hSempty : ∀ i : Fin 10, T (.inS i)
  · -- Case 1: T = S, take K = A ∪ B (size 56, connected via ab)
    have hSinT : fcard allHVerts (fun v => isS v = true ∧ T v) = 10 := by
      rw [fcard_allHVerts]
      have hS : fcard (List.finRange 10) (fun i => isS (.inS i) = true ∧ T (.inS i)) = 10 := by
        rw [(fcard_eq_length_iff _ _).mpr (fun i _ => ⟨rfl, hSempty i⟩), List.length_finRange]
      have hA : fcard (List.finRange 28) (fun i => isS (.inA i) = true ∧ T (.inA i)) = 0 :=
        (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isS] at h)
      have hB : fcard (List.finRange 28) (fun i => isS (.inB i) = true ∧ T (.inB i)) = 0 :=
        (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isS] at h)
      have hC : fcard (List.finRange 23) (fun i => isS (.inC i) = true ∧ T (.inC i)) = 0 :=
        (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isS] at h)
      have hD : fcard (List.finRange 22) (fun i => isS (.inD i) = true ∧ T (.inD i)) = 0 :=
        (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isS] at h)
      omega
    have hT_is_S : ∀ v, T v → isS v = true := by
      intro v hv
      by_cases hs : isS v = true
      · exact hs
      · have hpos : 0 < fcard allHVerts (fun w => isS w = false ∧ T w) :=
          (fcard_pos_iff _ _).mpr ⟨v, mem_allHVerts v, by cases h : isS v <;> simp_all, hv⟩
        have hdisj : ∀ w ∈ allHVerts, ¬ ((isS w = true ∧ T w) ∧ (isS w = false ∧ T w)) := by
          intro _ _ ⟨⟨h1, _⟩, h2, _⟩; rw [h1] at h2; cases h2
        have hu := fcard_disjoint_union allHVerts (fun w => isS w = true ∧ T w) (fun w => isS w = false ∧ T w) hdisj
        have heq : fcard allHVerts (fun w => (isS w = true ∧ T w) ∨ (isS w = false ∧ T w)) = fcard allHVerts T :=
          fcard_congr (fun w _ => by cases isS w <;> simp)
        rw [heq, hT, hSinT] at hu; omega
    let K : HVert → Prop := fun v => isA v = true ∨ isB v = true
    refine ⟨K, inferInstance, ?_, ?_, ?_⟩
    · intro v hv ht; have := hT_is_S v ht; rcases hv with h | h <;> (cases v <;> simp [isA, isB, isS] at h this)
    · have : fcard allHVerts K = 56 := by
        rw [fcard_allHVerts]
        have hA : fcard (List.finRange 28) (fun i => K (.inA i)) = 28 := (fcard_eq_length_iff _ _).mpr (fun _ _ => Or.inl rfl)
        have hB : fcard (List.finRange 28) (fun i => K (.inB i)) = 28 := (fcard_eq_length_iff _ _).mpr (fun _ _ => Or.inr rfl)
        have hC : fcard (List.finRange 23) (fun i => K (.inC i)) = 0 := (fcard_eq_zero_iff _ _).mpr (fun _ _ h => by simp [K, isA, isB] at h)
        have hD : fcard (List.finRange 22) (fun i => K (.inD i)) = 0 := (fcard_eq_zero_iff _ _).mpr (fun _ _ h => by simp [K, isA, isB] at h)
        have hS : fcard (List.finRange 10) (fun i => K (.inS i)) = 0 := (fcard_eq_zero_iff _ _).mpr (fun _ _ h => by simp [K, isA, isB] at h)
        simp [hA, hB, hC, hD, hS]
      omega
    · have hKA0 : K vA0 := Or.inl rfl
      have hKB0 : K vB0 := Or.inr rfl
      have htoA0 : ∀ v, K v → HReach (fun w => ¬ K w) v vA0 := by
        intro v hv
        cases v with
        | inA i =>
          by_cases h0 : i.val = 0
          · have : HVert.inA i = vA0 := congrArg HVert.inA (Fin.ext h0)
            rw [this]; exact HReach.refl (fun hn => hn hKA0)
          · exact HReach.step (fun hn => hn hv) (fun hn => hn hKA0) (by simp [hAdj, hAdjB, vA0]; intro h; exact h0 (congrArg Fin.val h))
              (HReach.refl (fun hn => hn hKA0))
        | inB i =>
          by_cases h0 : i.val = 0
          · have : HVert.inB i = vB0 := congrArg HVert.inB (Fin.ext h0)
            rw [this]; exact HReach.step (fun hn => hn hKB0) (fun hn => hn hKA0) (by simp [hAdj, hAdjB, vA0, vB0])
              (HReach.refl (fun hn => hn hKA0))
          · exact HReach.step (fun hn => hn hv) (fun hn => hn hKB0) (by simp [hAdj, hAdjB, vB0]; intro h; exact h0 (congrArg Fin.val h))
              (HReach.step (fun hn => hn hKB0) (fun hn => hn hKA0) (by simp [hAdj, hAdjB, vA0, vB0])
                (HReach.refl (fun hn => hn hKA0)))
        | inC _ => simp [K, isA, isB] at hv
        | inD _ => simp [K, isA, isB] at hv
        | inS _ => simp [K, isA, isB] at hv
      intro u v hu hv
      exact (htoA0 u hu).trans (htoA0 v hv).symm
  · -- S \ T is nonempty
    have ⟨s0, hs0⟩ : ∃ i : Fin 10, ¬ T (.inS i) := by
      by_cases h : ∃ i : Fin 10, ¬ T (.inS i)
      · exact h
      · exact absurd (fun i => by by_cases ht : T (.inS i); exact ht; exact absurd ⟨i, ht⟩ h) hSempty
    by_cases hX : ∃ i : Fin 28, i.val < 3 ∧ ¬ T (.inA i)
    · rcases hX with ⟨ix, hix3, hixT⟩
      by_cases hY : ∃ i : Fin 28, i.val < 3 ∧ ¬ T (.inB i)
      · -- Case 2: X \ T and Y \ T both nonempty -> K = (A ∪ B ∪ S) \ T, size >= 56
        rcases hY with ⟨iy, hiy3, hiyT⟩
        let K : HVert → Prop := fun v => (isA v = true ∨ isB v = true ∨ isS v = true) ∧ ¬ T v
        refine ⟨K, inferInstance, fun _ h => h.2, ?_, ?_⟩
        · have hABS : fcard allHVerts (fun v => isA v = true ∨ isB v = true ∨ isS v = true) = 66 := by
            rw [fcard_allHVerts]
            have hA : fcard (List.finRange 28) (fun _ => isA (.inA ⟨0, by omega⟩) = true ∨ False ∨ False) = 28 := by simp [isA, fcard_fin_true]
            simp only [isA, isB, isS, true_or, or_true, false_or, or_false, fcard_fin_true, fcard_fin_false]
            decide
          have hsub := hnot_sub allHVerts (fun v => isA v = true ∨ isB v = true ∨ isS v = true)
          have hle := hT_le (fun v => isA v = true ∨ isB v = true ∨ isS v = true)
          show 29 ≤ fcard allHVerts (fun v => (isA v = true ∨ isB v = true ∨ isS v = true) ∧ ¬ T v)
          omega
        · have hKs0 : K (.inS s0) := ⟨Or.inr (Or.inr rfl), hs0⟩
          have hKix : K (.inA ix) := ⟨Or.inl rfl, hixT⟩
          have hKiy : K (.inB iy) := ⟨Or.inr (Or.inl rfl), hiyT⟩
          have hto : ∀ v, K v → HReach (fun w => ¬ K w) v (.inS s0) := by
            intro v hv
            cases v with
            | inS i =>
              by_cases he : i = s0
              · subst he; exact HReach.refl (fun h => h hKs0)
              · exact HReach.step (fun h => h hv) (fun h => h hKs0) (by simp [hAdj, hAdjB, he]) (HReach.refl (fun h => h hKs0))
            | inA i =>
              by_cases he : i = ix
              · subst he; exact HReach.step (fun h => h hKix) (fun h => h hKs0) (by simp [hAdj, hAdjB, hix3]) (HReach.refl (fun h => h hKs0))
              · exact HReach.step (fun h => h hv) (fun h => h hKix) (by simp [hAdj, hAdjB, he])
                  (HReach.step (fun h => h hKix) (fun h => h hKs0) (by simp [hAdj, hAdjB, hix3]) (HReach.refl (fun h => h hKs0)))
            | inB i =>
              by_cases he : i = iy
              · subst he; exact HReach.step (fun h => h hKiy) (fun h => h hKs0) (by simp [hAdj, hAdjB, hiy3]) (HReach.refl (fun h => h hKs0))
              · exact HReach.step (fun h => h hv) (fun h => h hKiy) (by simp [hAdj, hAdjB, he])
                  (HReach.step (fun h => h hKiy) (fun h => h hKs0) (by simp [hAdj, hAdjB, hiy3]) (HReach.refl (fun h => h hKs0)))
            | inC _ => simp [K, isA, isB, isS] at hv
            | inD _ => simp [K, isA, isB, isS] at hv
          intro u v hu hv
          exact (hto u hu).trans (hto v hv).symm
      · -- Case 3a: X \ T nonempty, Y ⊆ T -> K = (A ∪ S) \ T, size >= 31
        have hYsub : ∀ i : Fin 28, i.val < 3 → T (.inB i) := fun i hi => by
          by_cases ht : T (.inB i); exact ht; exact absurd ⟨i, hi, ht⟩ hY
        have hYinT : 3 ≤ fcard allHVerts (fun v => isY v = true ∧ T v) := by
          rw [fcard_allHVerts]
          have hB : fcard (List.finRange 28) (fun i => isY (.inB i) = true ∧ T (.inB i)) = 3 := by
            have := fcard_congr (l := List.finRange 28) (p := fun i => isY (.inB i) = true ∧ T (.inB i)) (q := fun i => i.val < 3)
              (fun i _ => by constructor; intro ⟨h, _⟩; simp [isY] at h; exact h; intro hi; exact ⟨by simp [isY, hi], hYsub i hi⟩)
            rw [this, fcard_lt_finRange 28 3 (by omega)]
          omega
        have hASinT : fcard allHVerts (fun v => (isA v = true ∨ isS v = true) ∧ T v) ≤ 7 := by
          have hd : ∀ v ∈ allHVerts, ¬ (((isA v = true ∨ isS v = true) ∧ T v) ∧ (isY v = true ∧ T v)) := by
            intro v _ ⟨⟨h1, _⟩, h2, _⟩; cases v <;> simp [isA, isS, isY] at h1 h2
          have hu := fcard_disjoint_union allHVerts (fun v => (isA v = true ∨ isS v = true) ∧ T v) (fun v => isY v = true ∧ T v) hd
          have hle := fcard_mono (l := allHVerts) (p := fun v => ((isA v = true ∨ isS v = true) ∧ T v) ∨ (isY v = true ∧ T v)) (q := T)
            (fun _ _ h => by rcases h with h | h <;> exact h.2)
          omega
        let K : HVert → Prop := fun v => (isA v = true ∨ isS v = true) ∧ ¬ T v
        refine ⟨K, inferInstance, fun _ h => h.2, ?_, ?_⟩
        · have hAS : fcard allHVerts (fun v => isA v = true ∨ isS v = true) = 38 := by
            rw [fcard_allHVerts]
            simp only [isA, isS, true_or, or_true, false_or, or_false, fcard_fin_true, fcard_fin_false, Bool.false_eq_true, or_self]
          have hsub := hnot_sub allHVerts (fun v => isA v = true ∨ isS v = true)
          show 29 ≤ fcard allHVerts (fun v => (isA v = true ∨ isS v = true) ∧ ¬ T v)
          omega
        · have hKs0 : K (.inS s0) := ⟨Or.inr rfl, hs0⟩
          have hKix : K (.inA ix) := ⟨Or.inl rfl, hixT⟩
          have hto : ∀ v, K v → HReach (fun w => ¬ K w) v (.inS s0) := by
            intro v hv
            cases v with
            | inS i =>
              by_cases he : i = s0
              · subst he; exact HReach.refl (fun h => h hKs0)
              · exact HReach.step (fun h => h hv) (fun h => h hKs0) (by simp [hAdj, hAdjB, he]) (HReach.refl (fun h => h hKs0))
            | inA i =>
              by_cases he : i = ix
              · subst he; exact HReach.step (fun h => h hKix) (fun h => h hKs0) (by simp [hAdj, hAdjB, hix3]) (HReach.refl (fun h => h hKs0))
              · exact HReach.step (fun h => h hv) (fun h => h hKix) (by simp [hAdj, hAdjB, he])
                  (HReach.step (fun h => h hKix) (fun h => h hKs0) (by simp [hAdj, hAdjB, hix3]) (HReach.refl (fun h => h hKs0)))
            | inB _ => simp [K, isA, isS] at hv
            | inC _ => simp [K, isA, isS] at hv
            | inD _ => simp [K, isA, isS] at hv
          intro u v hu hv
          exact (hto u hu).trans (hto v hv).symm
    · have hXsub : ∀ i : Fin 28, i.val < 3 → T (.inA i) := fun i hi => by
        by_cases ht : T (.inA i); exact ht; exact absurd ⟨i, hi, ht⟩ hX
      have hXinT : 3 ≤ fcard allHVerts (fun v => isX v = true ∧ T v) := by
        rw [fcard_allHVerts]
        have hA : fcard (List.finRange 28) (fun i => isX (.inA i) = true ∧ T (.inA i)) = 3 := by
          have := fcard_congr (l := List.finRange 28) (p := fun i => isX (.inA i) = true ∧ T (.inA i)) (q := fun i => i.val < 3)
            (fun i _ => by constructor; intro ⟨h, _⟩; simp [isX] at h; exact h; intro hi; exact ⟨by simp [isX, hi], hXsub i hi⟩)
          rw [this, fcard_lt_finRange 28 3 (by omega)]
        omega
      by_cases hY : ∃ i : Fin 28, i.val < 3 ∧ ¬ T (.inB i)
      · -- Case 3b: Y \ T nonempty, X ⊆ T -> K = (B ∪ S) \ T, size >= 31
        rcases hY with ⟨iy, hiy3, hiyT⟩
        have hBSinT : fcard allHVerts (fun v => (isB v = true ∨ isS v = true) ∧ T v) ≤ 7 := by
          have hd : ∀ v ∈ allHVerts, ¬ (((isB v = true ∨ isS v = true) ∧ T v) ∧ (isX v = true ∧ T v)) := by
            intro v _ ⟨⟨h1, _⟩, h2, _⟩; cases v <;> simp [isB, isS, isX] at h1 h2
          have hu := fcard_disjoint_union allHVerts (fun v => (isB v = true ∨ isS v = true) ∧ T v) (fun v => isX v = true ∧ T v) hd
          have hle := fcard_mono (l := allHVerts) (p := fun v => ((isB v = true ∨ isS v = true) ∧ T v) ∨ (isX v = true ∧ T v)) (q := T)
            (fun _ _ h => by rcases h with h | h <;> exact h.2)
          omega
        let K : HVert → Prop := fun v => (isB v = true ∨ isS v = true) ∧ ¬ T v
        refine ⟨K, inferInstance, fun _ h => h.2, ?_, ?_⟩
        · have hBS : fcard allHVerts (fun v => isB v = true ∨ isS v = true) = 38 := by
            rw [fcard_allHVerts]
            simp only [isB, isS, true_or, or_true, false_or, or_false, fcard_fin_true, fcard_fin_false, Bool.false_eq_true, or_self]
          have hsub := hnot_sub allHVerts (fun v => isB v = true ∨ isS v = true)
          show 29 ≤ fcard allHVerts (fun v => (isB v = true ∨ isS v = true) ∧ ¬ T v)
          omega
        · have hKs0 : K (.inS s0) := ⟨Or.inr rfl, hs0⟩
          have hKiy : K (.inB iy) := ⟨Or.inl rfl, hiyT⟩
          have hto : ∀ v, K v → HReach (fun w => ¬ K w) v (.inS s0) := by
            intro v hv
            cases v with
            | inS i =>
              by_cases he : i = s0
              · subst he; exact HReach.refl (fun h => h hKs0)
              · exact HReach.step (fun h => h hv) (fun h => h hKs0) (by simp [hAdj, hAdjB, he]) (HReach.refl (fun h => h hKs0))
            | inB i =>
              by_cases he : i = iy
              · subst he; exact HReach.step (fun h => h hKiy) (fun h => h hKs0) (by simp [hAdj, hAdjB, hiy3]) (HReach.refl (fun h => h hKs0))
              · exact HReach.step (fun h => h hv) (fun h => h hKiy) (by simp [hAdj, hAdjB, he])
                  (HReach.step (fun h => h hKiy) (fun h => h hKs0) (by simp [hAdj, hAdjB, hiy3]) (HReach.refl (fun h => h hKs0)))
            | inA _ => simp [K, isB, isS] at hv
            | inC _ => simp [K, isB, isS] at hv
            | inD _ => simp [K, isB, isS] at hv
          intro u v hu hv
          exact (hto u hu).trans (hto v hv).symm
      · -- Case 4: X ∪ Y ⊆ T -> K = (C ∪ S) \ T, size >= 29, some u0 ∈ U \ T joins C and S
        have hYsub : ∀ i : Fin 28, i.val < 3 → T (.inB i) := fun i hi => by
          by_cases ht : T (.inB i); exact ht; exact absurd ⟨i, hi, ht⟩ hY
        have hXYinT : 6 ≤ fcard allHVerts (fun v => isXY v = true ∧ T v) := by
          rw [fcard_allHVerts]
          have hA : fcard (List.finRange 28) (fun i => isXY (.inA i) = true ∧ T (.inA i)) = 3 := by
            have := fcard_congr (l := List.finRange 28) (p := fun i => isXY (.inA i) = true ∧ T (.inA i)) (q := fun i => i.val < 3)
              (fun i _ => by constructor; intro ⟨h, _⟩; simp [isXY, isX, isY] at h; exact h; intro hi; exact ⟨by simp [isXY, isX, hi], hXsub i hi⟩)
            rw [this, fcard_lt_finRange 28 3 (by omega)]
          have hB : fcard (List.finRange 28) (fun i => isXY (.inB i) = true ∧ T (.inB i)) = 3 := by
            have := fcard_congr (l := List.finRange 28) (p := fun i => isXY (.inB i) = true ∧ T (.inB i)) (q := fun i => i.val < 3)
              (fun i _ => by constructor; intro ⟨h, _⟩; simp [isXY, isX, isY] at h; exact h; intro hi; exact ⟨by simp [isXY, isY, hi], hYsub i hi⟩)
            rw [this, fcard_lt_finRange 28 3 (by omega)]
          omega
        have hCSinT : fcard allHVerts (fun v => (isC v = true ∨ isS v = true) ∧ T v) ≤ 4 := by
          have hd : ∀ v ∈ allHVerts, ¬ (((isC v = true ∨ isS v = true) ∧ T v) ∧ (isXY v = true ∧ T v)) := by
            intro v _ ⟨⟨h1, _⟩, h2, _⟩; cases v <;> simp [isC, isS, isXY, isX, isY] at h1 h2
          have hu := fcard_disjoint_union allHVerts (fun v => (isC v = true ∨ isS v = true) ∧ T v) (fun v => isXY v = true ∧ T v) hd
          have hle := fcard_mono (l := allHVerts) (p := fun v => ((isC v = true ∨ isS v = true) ∧ T v) ∨ (isXY v = true ∧ T v)) (q := T)
            (fun _ _ h => by rcases h with h | h <;> exact h.2)
          omega
        have hU_exists : ∃ iu : Fin 10, iu.val < 5 ∧ ¬ T (.inS iu) := by
          by_cases hex : ∃ iu : Fin 10, iu.val < 5 ∧ ¬ T (.inS iu)
          · exact hex
          · have hUall : ∀ iu : Fin 10, iu.val < 5 → T (.inS iu) := fun iu h => by
              by_cases ht : T (.inS iu); exact ht; exact absurd ⟨iu, h, ht⟩ hex
            have h5 : 5 ≤ fcard allHVerts (fun v => (isC v = true ∨ isS v = true) ∧ T v) := by
              rw [fcard_allHVerts]
              have hS : 5 ≤ fcard (List.finRange 10) (fun i => (isC (.inS i) = true ∨ isS (.inS i) = true) ∧ T (.inS i)) := by
                have := fcard_mono (l := List.finRange 10) (p := fun i => i.val < 5)
                  (q := fun i => (isC (.inS i) = true ∨ isS (.inS i) = true) ∧ T (.inS i))
                  (fun i _ hi => ⟨Or.inr rfl, hUall i hi⟩)
                rw [fcard_lt_finRange 10 5 (by omega)] at this; exact this
              omega
            omega
        rcases hU_exists with ⟨iu, hiu5, hiuT⟩
        let K : HVert → Prop := fun v => (isC v = true ∨ isS v = true) ∧ ¬ T v
        refine ⟨K, inferInstance, fun _ h => h.2, ?_, ?_⟩
        · have hCS : fcard allHVerts (fun v => isC v = true ∨ isS v = true) = 33 := by
            rw [fcard_allHVerts]
            simp only [isC, isS, true_or, or_true, false_or, or_false, fcard_fin_true, fcard_fin_false, Bool.false_eq_true, or_self]
          have hsub := hnot_sub allHVerts (fun v => isC v = true ∨ isS v = true)
          show 29 ≤ fcard allHVerts (fun v => (isC v = true ∨ isS v = true) ∧ ¬ T v)
          omega
        · have hKiu : K (.inS iu) := ⟨Or.inr rfl, hiuT⟩
          have hto : ∀ v, K v → HReach (fun w => ¬ K w) v (.inS iu) := by
            intro v hv
            cases v with
            | inS i =>
              by_cases he : i = iu
              · subst he; exact HReach.refl (fun h => h hKiu)
              · exact HReach.step (fun h => h hv) (fun h => h hKiu) (by simp [hAdj, hAdjB, he]) (HReach.refl (fun h => h hKiu))
            | inC i =>
              exact HReach.step (fun h => h hv) (fun h => h hKiu) (by simp [hAdj, hAdjB, hiu5]) (HReach.refl (fun h => h hKiu))
            | inA _ => simp [K, isC, isS] at hv
            | inB _ => simp [K, isC, isS] at hv
            | inD _ => simp [K, isC, isS] at hv
          intro u v hu hv
          exact (hto u hu).trans (hto v hv).symm

/-! ## Section 6: Upper bound via `J_m = K_{10} ∨ m K_{28}` -/

def gDeg {n : Nat} (G : SGraph n) [DecidableRel G.adj] (v : Fin n) : Nat :=
  fcard (List.finRange n) (fun w => G.adj v w)

def twoEdges {n : Nat} (G : SGraph n) [DecidableRel G.adj] : Nat :=
  fsum (List.finRange n) (fun v => gDeg G v)

def jmGraph (m : Nat) : SGraph (10 + 28 * m) where
  adj u v := u ≠ v ∧ (u.val < 10 ∨ v.val < 10 ∨ (u.val - 10) / 28 = (v.val - 10) / 28)
  symm _ _ h := ⟨h.1.symm, by rcases h.2 with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3.symm)⟩
  loopless _ h := h.1 rfl

instance jmAdjDecidable (m : Nat) : DecidableRel (jmGraph m).adj := by
  intro u v
  unfold jmGraph
  exact inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 10 ∨ v.val < 10 ∨ (u.val - 10) / 28 = (v.val - 10) / 28)))

theorem fcard_div_eq_28 (m c : Nat) (hc : c < m) :
    fcard (List.finRange (10 + 28 * m)) (fun x => 10 ≤ x.val ∧ (x.val - 10) / 28 = c) = 28 := by
  have hdisj : ∀ x ∈ List.finRange (10 + 28 * m),
      ¬ (x.val < 10 + 28 * c ∧ (10 ≤ x.val ∧ (x.val - 10) / 28 = c)) := by
    intro x _ ⟨h1, h2, h3⟩; omega
  have hu := fcard_disjoint_union (List.finRange (10 + 28 * m))
    (fun x => x.val < 10 + 28 * c) (fun x => 10 ≤ x.val ∧ (x.val - 10) / 28 = c) hdisj
  have hceq : fcard (List.finRange (10 + 28 * m))
      (fun x => x.val < 10 + 28 * c ∨ (10 ≤ x.val ∧ (x.val - 10) / 28 = c)) =
      fcard (List.finRange (10 + 28 * m)) (fun x => x.val < 10 + 28 * (c + 1)) :=
    fcard_congr (fun x _ => by
      constructor
      · rintro (h | ⟨h1, h2⟩) <;> omega
      · intro h; by_cases hlt : x.val < 10 + 28 * c; exact Or.inl hlt; exact Or.inr ⟨by omega, by omega⟩)
  rw [hceq, fcard_lt_finRange _ _ (by omega), fcard_lt_finRange _ _ (by omega)] at hu
  omega

theorem jmGraph_deg (m : Nat) (v : Fin (10 + 28 * m)) :
    gDeg (jmGraph m) v = if v.val < 10 then 9 + 28 * m else 37 := by
  unfold gDeg
  by_cases hv : v.val < 10
  · simp only [hv, ite_true]
    have hceq : fcard (List.finRange (10 + 28 * m)) (fun w => (jmGraph m).adj v w) =
                fcard (List.finRange (10 + 28 * m)) (fun w => w ≠ v) :=
      fcard_congr (fun w _ => by
        simp only [jmGraph]
        exact ⟨fun ⟨h1, _⟩ => h1.symm, fun h1 => ⟨h1.symm, Or.inl hv⟩⟩)
    rw [hceq, fcard_fin_ne]; omega
  · simp only [hv, ite_false]
    let c := (v.val - 10) / 28
    have hc : c < m := by have := v.isLt; omega
    have hdisj : ∀ w ∈ List.finRange (10 + 28 * m),
        ¬ (w.val < 10 ∧ (10 ≤ w.val ∧ (w.val - 10) / 28 = c ∧ w ≠ v)) := by
      intro w _ ⟨h1, h2, _, _⟩; omega
    have hu := fcard_disjoint_union (List.finRange (10 + 28 * m))
      (fun w => w.val < 10) (fun w => 10 ≤ w.val ∧ (w.val - 10) / 28 = c ∧ w ≠ v) hdisj
    have hceq : fcard (List.finRange (10 + 28 * m)) (fun w => (jmGraph m).adj v w) =
                fcard (List.finRange (10 + 28 * m)) (fun w => w.val < 10 ∨ (10 ≤ w.val ∧ (w.val - 10) / 28 = c ∧ w ≠ v)) :=
      fcard_congr (fun w _ => by
        simp only [jmGraph]
        constructor
        · rintro ⟨hne, h1 | h2 | h3⟩
          · exact absurd h1 hv
          · exact Or.inl h2
          · by_cases hw : w.val < 10
            · exact Or.inl hw
            · exact Or.inr ⟨by omega, h3.symm, hne.symm⟩
        · rintro (h1 | ⟨h2, h3, hne⟩)
          · exact ⟨fun heq => absurd (heq ▸ h1) hv, Or.inr (Or.inl h1)⟩
          · exact ⟨hne.symm, Or.inr (Or.inr h3.symm)⟩)
    rw [hceq, hu, fcard_lt_finRange _ 10 (by omega)]
    have hdisj2 : ∀ w ∈ List.finRange (10 + 28 * m),
        ¬ ((10 ≤ w.val ∧ (w.val - 10) / 28 = c ∧ w ≠ v) ∧ w = v) := by
      intro w _ ⟨⟨_, _, hne⟩, heq⟩; exact hne heq
    have hu2 := fcard_disjoint_union (List.finRange (10 + 28 * m))
      (fun w => 10 ≤ w.val ∧ (w.val - 10) / 28 = c ∧ w ≠ v) (fun w => w = v) hdisj2
    have hceq2 : fcard (List.finRange (10 + 28 * m))
        (fun w => (10 ≤ w.val ∧ (w.val - 10) / 28 = c ∧ w ≠ v) ∨ w = v) =
        fcard (List.finRange (10 + 28 * m)) (fun w => 10 ≤ w.val ∧ (w.val - 10) / 28 = c) :=
      fcard_congr (fun w _ => by
        constructor
        · rintro (⟨h1, h2, _⟩ | rfl)
          · exact ⟨h1, h2⟩
          · exact ⟨by omega, rfl⟩
        · intro ⟨h1, h2⟩; by_cases he : w = v; exact Or.inr he; exact Or.inl ⟨h1, h2, he⟩)
    rw [hceq2, fcard_div_eq_28 m c hc, fcard_eq_one_of_nodup (nodup_finRange _) (mem_finRange _ v)] at hu2
    omega

theorem jmGraph_twoEdges (m : Nat) :
    twoEdges (jmGraph m) = 47 * (10 + 28 * m) - 380 := by
  unfold twoEdges
  by_cases hm : m = 0
  · subst hm
    have hcongr : fsum (List.finRange 10) (fun v => gDeg (jmGraph 0) v) =
                  fsum (List.finRange 10) (fun _ => 9) :=
      fsum_congr (fun v _ => by rw [jmGraph_deg]; simp [v.isLt])
    rw [hcongr, fsum_const, List.length_finRange]
  · have hcongr : fsum (List.finRange (10 + 28 * m)) (fun v => gDeg (jmGraph m) v) =
                  fsum (List.finRange (10 + 28 * m)) (fun v => 37 + (if v.val < 10 then 28 * m - 28 else 0)) := by
      apply fsum_congr
      intro v _
      rw [jmGraph_deg]
      by_cases hv : v.val < 10
      · simp only [hv, ite_true]; omega
      · simp only [hv, ite_false]
    rw [hcongr, fsum_add, fsum_const, List.length_finRange]
    have htail : fsum (List.finRange (10 + 28 * m)) (fun v => if v.val < 10 then 28 * m - 28 else 0) =
                 10 * (28 * m - 28) := by
      have hmul : ∀ (l : List (Fin (10 + 28 * m))) (c : Nat),
          fsum l (fun v => if v.val < 10 then c else 0) = c * fcard l (fun v => v.val < 10) := by
        intro l c
        induction l with
        | nil => simp [fsum, fcard]
        | cons x xs ih =>
          rw [fsum_cons, ih, fcard_cons]
          by_cases hx : x.val < 10
          · simp only [hx, ite_true]; rw [Nat.mul_add, Nat.mul_one]
          · simp only [hx, ite_false, Nat.zero_add]
      rw [hmul, fcard_lt_finRange _ 10 (by omega), Nat.mul_comm]
    rw [htail]
    omega

/-- Padding helper: any subset of `allHVerts` of size <= k can be extended to size k (for k <= 111). -/
theorem fcard_extend_le {α : Type} [DecidableEq α] (l : List α) (hn : l.Nodup) (k : Nat) (hk : k ≤ l.length)
    (T : α → Prop) [DecidablePred T] (hT : fcard l T ≤ k) :
    ∃ (T' : α → Prop) (_ : DecidablePred T'), (∀ x, T x → T' x) ∧ fcard l T' = k := by
  have hdiff : ∃ d, fcard l T + d = k := ⟨k - fcard l T, by omega⟩
  rcases hdiff with ⟨d, hd⟩
  induction d generalizing T with
  | zero =>
    exact ⟨T, inferInstance, fun _ h => h, by omega⟩
  | succ d ih =>
    have hlt : fcard l T < l.length := by omega
    have hex : ∃ x ∈ l, ¬ T x := by
      have := exists_of_fcard_gt l (fun _ => True) T (by rw [(fcard_eq_length_iff _ _).mpr (fun _ _ => trivial)]; exact hlt)
      rcases this with ⟨x, hx, _, hnt⟩; exact ⟨x, hx, hnt⟩
    rcases hex with ⟨x0, hx0, hnt0⟩
    let T1 : α → Prop := fun x => T x ∨ x = x0
    have hT1 : fcard l T1 = fcard l T + 1 := by
      have hdisj : ∀ x ∈ l, ¬ (T x ∧ x = x0) := fun _ _ ⟨h1, h2⟩ => hnt0 (h2 ▸ h1)
      have hu := fcard_disjoint_union l T (fun x => x = x0) hdisj
      rw [fcard_eq_one_of_nodup hn hx0] at hu
      exact hu
    obtain ⟨T', hdec, hsub, hcard⟩ := ih T1 (by omega) (by omega)
    exact ⟨T', hdec, fun x hx => hsub x (Or.inl hx), hcard⟩

theorem nodup_filter {α : Type} (l : List α) (p : α → Bool) (hl : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hnot, hxs⟩ := List.nodup_cons.mp hl
    cases hpx : p x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hpx])]
      exact ih hxs
    | true =>
      rw [List.filter_cons_of_pos hpx, List.nodup_cons]
      exact ⟨fun hm => hnot (List.mem_filter.mp hm).1, ih hxs⟩

/-- Injectivity implies fcard of image (defined by preimage predicate) <= target component size. -/
theorem fcard_image_le_comp {m : Nat} (f : HVert → Fin (10 + 28 * m))
    (hinj : ∀ u v, f u = f v → u = v) (c : Nat) (hc : c < m)
    (K : HVert → Prop) [DecidablePred K]
    (hK : ∀ v, K v → 10 ≤ (f v).val ∧ ((f v).val - 10) / 28 = c) :
    fcard allHVerts K ≤ 28 := by
  have hle : ∀ (l : List HVert) (s : List (Fin (10 + 28 * m))),
      l.Nodup → (∀ x ∈ l, K x → f x ∈ s) → fcard l K ≤ s.length := by
    intro l s hl hsub
    have hfilt_nd : (l.filter (fun x => decide (K x))).Nodup := nodup_filter l _ hl
    have hmap_nd : ((l.filter (fun x => decide (K x))).map f).Nodup :=
      fcard_map_injective _ f (fun a _ b _ h => hinj a b h) hfilt_nd
    have hmap_sub : ∀ y ∈ (l.filter (fun x => decide (K x))).map f, y ∈ s := by
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [List.mem_filter] at hx
      exact hsub x hx.1 (of_decide_eq_true hx.2)
    have hlen_le : ∀ (a b : List (Fin (10 + 28 * m))), a.Nodup → (∀ y ∈ a, y ∈ b) → a.length ≤ b.length := by
      intro a
      induction a with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons y ys ih =>
        intro b hnd hsub
        have ⟨hnot, hys⟩ := List.nodup_cons.mp hnd
        have hyb : y ∈ b := hsub y (List.mem_cons_self ..)
        have hlen_pos : 0 < b.length := List.length_pos_of_mem hyb
        have hb' := ih (b.erase y) hys (fun z hz => by
          have hzb : z ∈ b := hsub z (List.mem_cons_of_mem _ hz)
          have hne : z ≠ y := fun heq => hnot (heq ▸ hz)
          exact List.mem_erase_of_ne hne |>.mpr hzb)
        have her : (b.erase y).length = b.length - 1 := List.length_erase_of_mem hyb
        simp only [List.length_cons]; omega
    have h1 := hlen_le _ s hmap_nd hmap_sub
    rw [List.length_map] at h1
    exact h1
  let s := (List.finRange (10 + 28 * m)).filter (fun x => decide (10 ≤ x.val ∧ (x.val - 10) / 28 = c))
  have hs_len : s.length = 28 := fcard_div_eq_28 m c hc
  rw [← hs_len]
  apply hle allHVerts s nodup_allHVerts
  intro x _ hx
  rw [List.mem_filter]
  exact ⟨mem_finRange _ _, decide_eq_true (hK x hx)⟩

theorem jmGraph_isHFree (m : Nat) : IsHFree (jmGraph m) := by
  rintro ⟨f, hinj, hadj⟩
  let T0 : HVert → Prop := fun v => (f v).val < 10
  have hT0_le : fcard allHVerts T0 ≤ 10 := by
    have hle : ∀ (l : List HVert) (s : List (Fin (10 + 28 * m))),
        l.Nodup → (∀ x ∈ l, T0 x → f x ∈ s) → fcard l T0 ≤ s.length := by
      intro l s hl hsub
      have hfilt_nd : (l.filter (fun x => decide (T0 x))).Nodup := nodup_filter l _ hl
      have hmap_nd : ((l.filter (fun x => decide (T0 x))).map f).Nodup :=
        fcard_map_injective _ f (fun a _ b _ h => hinj a b h) hfilt_nd
      have hmap_sub : ∀ y ∈ (l.filter (fun x => decide (T0 x))).map f, y ∈ s := by
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        rw [List.mem_filter] at hx
        exact hsub x hx.1 (of_decide_eq_true hx.2)
      have hlen_le : ∀ (a b : List (Fin (10 + 28 * m))), a.Nodup → (∀ y ∈ a, y ∈ b) → a.length ≤ b.length := by
        intro a
        induction a with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons y ys ih =>
          intro b hnd hsub
          have ⟨hnot, hys⟩ := List.nodup_cons.mp hnd
          have hyb : y ∈ b := hsub y (List.mem_cons_self ..)
          have hlen_pos : 0 < b.length := List.length_pos_of_mem hyb
          have hb' := ih (b.erase y) hys (fun z hz => by
            have hzb : z ∈ b := hsub z (List.mem_cons_of_mem _ hz)
            have hne : z ≠ y := fun heq => hnot (heq ▸ hz)
            exact List.mem_erase_of_ne hne |>.mpr hzb)
          have her : (b.erase y).length = b.length - 1 := List.length_erase_of_mem hyb
          simp only [List.length_cons]; omega
      have h1 := hlen_le _ s hmap_nd hmap_sub
      rw [List.length_map] at h1
      exact h1
    let s := (List.finRange (10 + 28 * m)).filter (fun x => decide (x.val < 10))
    have hs_len : s.length = 10 := fcard_lt_finRange _ 10 (by omega)
    exact Nat.le_trans (hle allHVerts s nodup_allHVerts (fun x _ hx => by
      rw [List.mem_filter]; exact ⟨mem_finRange _ _, decide_eq_true hx⟩)) (Nat.le_of_eq hs_len)
  obtain ⟨T, hTdec, hTsub, hTcard⟩ := fcard_extend_le allHVerts nodup_allHVerts 10 (by rw [h_order]; omega) T0 hT0_le
  obtain ⟨K, hKdec, hKdisj, hKsize, hKconn⟩ := lem_delete T hTcard
  have hKge10 : ∀ v, K v → 10 ≤ (f v).val := by
    intro v hv
    by_cases hlt : (f v).val < 10
    · exact absurd (hTsub v hlt) (hKdisj v hv)
    · omega
  have hKpos : 0 < fcard allHVerts K := by omega
  obtain ⟨w0, _, hw0⟩ := (fcard_pos_iff allHVerts K).mp hKpos
  let c := ((f w0).val - 10) / 28
  have hc : c < m := by have := (f w0).isLt; have := hKge10 w0 hw0; omega
  have hreach_same : ∀ u v, HReach (fun w => ¬ K w) u v → ((f u).val - 10) / 28 = ((f v).val - 10) / 28 := by
    intro u v hr
    induction hr with
    | refl _ => rfl
    | @step a b d ha hb hab _ ih =>
      have haK : K a := by by_cases h : K a; exact h; exact absurd h ha
      have hbK : K b := by by_cases h : K b; exact h; exact absurd h hb
      have hga := hadj a b hab
      have hna : ¬ (f a).val < 10 := by have := hKge10 a haK; omega
      have hnb : ¬ (f b).val < 10 := by have := hKge10 b hbK; omega
      have heq : ((f a).val - 10) / 28 = ((f b).val - 10) / 28 := by
        rcases hga.2 with h1 | h2 | h3
        · exact absurd h1 hna
        · exact absurd h2 hnb
        · exact h3
      exact heq.trans ih
  have hKall : ∀ v, K v → 10 ≤ (f v).val ∧ ((f v).val - 10) / 28 = c :=
    fun v hv => ⟨hKge10 v hv, hreach_same v w0 (hKconn v w0 hv hw0)⟩
  have hle28 := fcard_image_le_comp f hinj c hc K hKall
  omega

/-- Pick two distinct natural numbers `< m` (for `m >= 4`) different from `c1, c2`. -/
theorem pick_two_other (m c1 c2 : Nat) (hm : 4 ≤ m) :
    ∃ c3 c4 : Nat, c3 < m ∧ c4 < m ∧ c3 ≠ c1 ∧ c3 ≠ c2 ∧ c4 ≠ c1 ∧ c4 ≠ c2 ∧ c3 ≠ c4 := by
  have pick1 : ∀ (a b : Nat), ∃ x : Nat, x < 4 ∧ x ≠ a ∧ x ≠ b := by
    intro a b
    by_cases h0 : (0 : Nat) ≠ a ∧ (0 : Nat) ≠ b
    · exact ⟨0, by omega, h0.1, h0.2⟩
    · by_cases h1 : (1 : Nat) ≠ a ∧ (1 : Nat) ≠ b
      · exact ⟨1, by omega, h1.1, h1.2⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨c3, hc3, h31, h32⟩ := pick1 c1 c2
  have pick2 : ∀ (a b c : Nat), ∃ x : Nat, x < 4 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    intro a b c
    by_cases h0 : (0 : Nat) ≠ a ∧ (0 : Nat) ≠ b ∧ (0 : Nat) ≠ c
    · exact ⟨0, by omega, h0.1, h0.2.1, h0.2.2⟩
    · by_cases h1 : (1 : Nat) ≠ a ∧ (1 : Nat) ≠ b ∧ (1 : Nat) ≠ c
      · exact ⟨1, by omega, h1.1, h1.2.1, h1.2.2⟩
      · by_cases h2 : (2 : Nat) ≠ a ∧ (2 : Nat) ≠ b ∧ (2 : Nat) ≠ c
        · exact ⟨2, by omega, h2.1, h2.2.1, h2.2.2⟩
        · exact ⟨3, by omega, by omega, by omega, by omega⟩
  obtain ⟨c4, hc4, h41, h42, h43⟩ := pick2 c1 c2 c3
  exact ⟨c3, c4, by omega, by omega, h31, h32, h41, h42, h43.symm⟩

/-- Lemma (upper bound): for every `m >= 4`, `J_m = K_{10} ∨ m K_{28}` is `H`-saturated. -/
theorem jmGraph_isHSaturated (m : Nat) (hm : 4 ≤ m) : IsHSaturated (jmGraph m) := by
  refine ⟨jmGraph_isHFree m, ?_⟩
  intro u v huv hnoedge
  have hu10 : 10 ≤ u.val := by
    by_cases h : u.val < 10
    · exact absurd ⟨huv, Or.inl h⟩ hnoedge
    · omega
  have hv10 : 10 ≤ v.val := by
    by_cases h : v.val < 10
    · exact absurd ⟨huv, Or.inr (Or.inl h)⟩ hnoedge
    · omega
  let c1 := (u.val - 10) / 28
  let c2 := (v.val - 10) / 28
  have hc1 : c1 < m := by have := u.isLt; omega
  have hc2 : c2 < m := by have := v.isLt; omega
  have hc12 : c1 ≠ c2 := fun heq => hnoedge ⟨huv, Or.inr (Or.inr heq)⟩
  obtain ⟨c3, c4, hc3, hc4, h31, h32, h41, h42, h34⟩ := pick_two_other m c1 c2 hm
  -- Swap `0` with `u_off` inside component `c1`, and `0` with `v_off` inside component `c2`.
  let uOff := (u.val - 10) % 28
  let vOff := (v.val - 10) % 28
  let swapIdx (off : Nat) (i : Nat) : Nat := if i = 0 then off else if i = off then 0 else i
  have swap_lt : ∀ off i, off < 28 → i < 28 → swapIdx off i < 28 := by
    intro off i ho hi; unfold swapIdx; split <;> (try split) <;> omega
  have swap_inj : ∀ off i j, swapIdx off i = swapIdx off j → i = j := by
    intro off i j h
    have hinv : ∀ k, swapIdx off (swapIdx off k) = k := by
      intro k; unfold swapIdx
      by_cases hk0 : k = 0
      · subst hk0
        by_cases ho0 : off = 0
        · simp [ho0]
        · simp [ho0]
      · by_cases hko : k = off
        · subst hko; simp
        · simp [hk0, hko]
    rw [← hinv i, h, hinv j]
  let f : HVert → Fin (10 + 28 * m)
    | .inA i => ⟨10 + 28 * c1 + swapIdx uOff i.val, by have := swap_lt uOff i.val (by omega) i.isLt; omega⟩
    | .inB i => ⟨10 + 28 * c2 + swapIdx vOff i.val, by have := swap_lt vOff i.val (by omega) i.isLt; omega⟩
    | .inC i => ⟨10 + 28 * c3 + i.val, by have := i.isLt; omega⟩
    | .inD i => ⟨10 + 28 * c4 + i.val, by have := i.isLt; omega⟩
    | .inS i => ⟨i.val, by have := i.isLt; omega⟩
  have hf_a0 : f vA0 = u := by
    apply Fin.ext; simp [f, vA0, swapIdx, uOff, c1]; omega
  have hf_b0 : f vB0 = v := by
    apply Fin.ext; simp [f, vB0, swapIdx, vOff, c2]; omega
  have hcomp_val : ∀ x : HVert,
      match x with
      | HVert.inA _ => 10 ≤ (f x).val ∧ ((f x).val - 10) / 28 = c1
      | HVert.inB _ => 10 ≤ (f x).val ∧ ((f x).val - 10) / 28 = c2
      | HVert.inC _ => 10 ≤ (f x).val ∧ ((f x).val - 10) / 28 = c3
      | HVert.inD _ => 10 ≤ (f x).val ∧ ((f x).val - 10) / 28 = c4
      | HVert.inS _ => (f x).val < 10 := by
    intro x
    cases x with
    | inA i => have h1 := swap_lt uOff i.val (by omega) i.isLt; simp [f]; omega
    | inB i => have h1 := swap_lt vOff i.val (by omega) i.isLt; simp [f]; omega
    | inC i => have h1 := i.isLt; simp [f]; omega
    | inD i => have h1 := i.isLt; simp [f]; omega
    | inS i => simp [f]
  have hf_inj : ∀ x y, f x = f y → x = y := by
    intro x y hxy
    have hv := congrArg Fin.val hxy
    have hx := hcomp_val x
    have hy := hcomp_val y
    cases x with
    | inA i => cases y with
      | inA j => simp [f] at hv; exact congrArg HVert.inA (Fin.ext (swap_inj uOff i.val j.val (by omega)))
      | inB j => exfalso; omega
      | inC j => exfalso; omega
      | inD j => exfalso; omega
      | inS j => exfalso; omega
    | inB i => cases y with
      | inA j => exfalso; omega
      | inB j => simp [f] at hv; exact congrArg HVert.inB (Fin.ext (swap_inj vOff i.val j.val (by omega)))
      | inC j => exfalso; omega
      | inD j => exfalso; omega
      | inS j => exfalso; omega
    | inC i => cases y with
      | inA j => exfalso; omega
      | inB j => exfalso; omega
      | inC j => simp [f] at hv; exact congrArg HVert.inC (Fin.ext (by omega))
      | inD j => exfalso; omega
      | inS j => exfalso; omega
    | inD i => cases y with
      | inA j => exfalso; omega
      | inB j => exfalso; omega
      | inC j => exfalso; omega
      | inD j => simp [f] at hv; exact congrArg HVert.inD (Fin.ext (by omega))
      | inS j => exfalso; omega
    | inS i => cases y with
      | inA j => exfalso; omega
      | inB j => exfalso; omega
      | inC j => exfalso; omega
      | inD j => exfalso; omega
      | inS j => simp [f] at hv; exact congrArg HVert.inS (Fin.ext hv)
  refine ⟨f, hf_inj, ?_⟩
  intro x y hxy
  have hne : f x ≠ f y := fun heq => hAdj_loopless x (hf_inj x y heq ▸ hxy)
  have hx := hcomp_val x
  have hy := hcomp_val y
  cases x with
  | inA i => cases y with
    | inA j => exact Or.inl ⟨hne, Or.inr (Or.inr (by omega))⟩
    | inB j =>
      have ⟨hi0, hj0⟩ : i.val = 0 ∧ j.val = 0 := by simp only [hAdj, hAdjB, decide_eq_true_eq] at hxy; exact hxy
      exact Or.inr (Or.inl ⟨by rw [← hf_a0]; exact congrArg f (congrArg HVert.inA (Fin.ext hi0)),
                            by rw [← hf_b0]; exact congrArg f (congrArg HVert.inB (Fin.ext hj0))⟩)
    | inC j => simp [hAdj, hAdjB] at hxy
    | inD j => simp [hAdj, hAdjB] at hxy
    | inS j => exact Or.inl ⟨hne, Or.inr (Or.inl hy)⟩
  | inB i => cases y with
    | inA j =>
      have ⟨hj0, hi0⟩ : j.val = 0 ∧ i.val = 0 := by simp only [hAdj, hAdjB, decide_eq_true_eq] at hxy; exact hxy
      exact Or.inr (Or.inr ⟨by rw [← hf_b0]; exact congrArg f (congrArg HVert.inB (Fin.ext hi0)),
                            by rw [← hf_a0]; exact congrArg f (congrArg HVert.inA (Fin.ext hj0))⟩)
    | inB j => exact Or.inl ⟨hne, Or.inr (Or.inr (by omega))⟩
    | inC j => simp [hAdj, hAdjB] at hxy
    | inD j => simp [hAdj, hAdjB] at hxy
    | inS j => exact Or.inl ⟨hne, Or.inr (Or.inl hy)⟩
  | inC i => cases y with
    | inA j => simp [hAdj, hAdjB] at hxy
    | inB j => simp [hAdj, hAdjB] at hxy
    | inC j => exact Or.inl ⟨hne, Or.inr (Or.inr (by omega))⟩
    | inD j => simp [hAdj, hAdjB] at hxy
    | inS j => exact Or.inl ⟨hne, Or.inr (Or.inl hy)⟩
  | inD i => cases y with
    | inA j => simp [hAdj, hAdjB] at hxy
    | inB j => simp [hAdj, hAdjB] at hxy
    | inC j => simp [hAdj, hAdjB] at hxy
    | inD j => exact Or.inl ⟨hne, Or.inr (Or.inr (by omega))⟩
    | inS j => exact Or.inl ⟨hne, Or.inr (Or.inl hy)⟩
  | inS i => exact Or.inl ⟨hne, Or.inl hx⟩

/-- Upper bound: for every `m >= 4`, there is an `H`-saturated graph on `n = 10 + 28 * m`
    vertices with `2 * e(G) = 47 * n - 380`. -/
theorem tuza_upper_jm (m : Nat) (hm : 4 ≤ m) :
    ∃ G : SGraph (10 + 28 * m), ∃ (_ : DecidableRel G.adj),
      IsHSaturated G ∧ twoEdges G = 47 * (10 + 28 * m) - 380 :=
  ⟨jmGraph m, jmAdjDecidable m, jmGraph_isHSaturated m hm, jmGraph_twoEdges m⟩

/-! ## Section 7: Embedding degree/codegree bounds and global lower bound `47/2` -/

def gCodeg {n : Nat} (G : SGraph n) [DecidableRel G.adj] (u v : Fin n) : Nat :=
  fcard (List.finRange n) (fun w => G.adj u w ∧ G.adj v w)

theorem fcard_image_le_fin {n : Nat} (f : HVert → Fin n)
    (hinj : ∀ u v, f u = f v → u = v)
    (p : HVert → Prop) [DecidablePred p]
    (q : Fin n → Prop) [DecidablePred q]
    (hsub : ∀ v, p v → q (f v)) :
    fcard allHVerts p ≤ fcard (List.finRange n) q := by
  have hfilt_nd : (allHVerts.filter (fun x => decide (p x))).Nodup :=
    nodup_filter allHVerts _ nodup_allHVerts
  have hmap_nd : ((allHVerts.filter (fun x => decide (p x))).map f).Nodup :=
    fcard_map_injective _ f (fun a _ b _ h => hinj a b h) hfilt_nd
  have hmap_sub : ∀ y ∈ (allHVerts.filter (fun x => decide (p x))).map f,
      y ∈ (List.finRange n).filter (fun x => decide (q x)) := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [List.mem_filter] at hx ⊢
    exact ⟨mem_finRange n _, decide_eq_true (hsub x (of_decide_eq_true hx.2))⟩
  have hlen_le : ∀ (a b : List (Fin n)), a.Nodup → (∀ y ∈ a, y ∈ b) → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons y ys ih =>
      intro b hnd hsub
      have ⟨hnot, hys⟩ := List.nodup_cons.mp hnd
      have hyb : y ∈ b := hsub y (List.mem_cons_self ..)
      have hlen_pos : 0 < b.length := List.length_pos_of_mem hyb
      have hb' := ih (b.erase y) hys (fun z hz => by
        have hzb : z ∈ b := hsub z (List.mem_cons_of_mem _ hz)
        have hne : z ≠ y := fun heq => hnot (heq ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr hzb)
      have her : (b.erase y).length = b.length - 1 := List.length_erase_of_mem hyb
      simp only [List.length_cons]; omega
  have h1 := hlen_le _ _ hmap_nd hmap_sub
  rw [List.length_map] at h1
  exact h1

theorem embedding_deg_le {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (f : HVert → Fin n) (hinj : ∀ u v, f u = f v → u = v)
    (hadj : ∀ u v, hAdj u v → G.adj (f u) (f v)) (x : HVert) :
    hDeg x ≤ gDeg G (f x) :=
  fcard_image_le_fin f hinj (fun w => hAdj x w) (fun w => G.adj (f x) w) (fun w hw => hadj x w hw)

theorem embedding_codeg_le {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (f : HVert → Fin n) (hinj : ∀ u v, f u = f v → u = v)
    (hadj : ∀ u v, hAdj u v → G.adj (f u) (f v)) (x y : HVert) :
    hCodeg x y ≤ gCodeg G (f x) (f y) :=
  fcard_image_le_fin f hinj (fun w => hAdj x w ∧ hAdj y w) (fun w => G.adj (f x) w ∧ G.adj (f y) w)
    (fun w ⟨h1, h2⟩ => ⟨hadj x w h1, hadj y w h2⟩)

instance addEdgeDecidable {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (a b : Fin n) (hab : a ≠ b) : DecidableRel (G.addEdge a b hab).adj := by
  intro u v
  unfold SGraph.addEdge
  exact inferInstanceAs (Decidable (G.adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)))

theorem addEdge_deg_left {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (a b : Fin n) (hab : a ≠ b) (hnadj : ¬ G.adj a b) :
    gDeg (G.addEdge a b hab) a = gDeg G a + 1 := by
  unfold gDeg
  have hdisj : ∀ w ∈ List.finRange n, ¬ (G.adj a w ∧ w = b) := fun _ _ ⟨h1, h2⟩ => hnadj (h2 ▸ h1)
  have hu := fcard_disjoint_union (List.finRange n) (fun w => G.adj a w) (fun w => w = b) hdisj
  have hceq : fcard (List.finRange n) (fun w => (G.addEdge a b hab).adj a w) =
              fcard (List.finRange n) (fun w => G.adj a w ∨ w = b) :=
    fcard_congr (fun w _ => by
      simp only [SGraph.addEdge]
      constructor
      · rintro (h | ⟨_, rfl⟩ | ⟨heq, _⟩)
        · exact Or.inl h
        · exact Or.inr rfl
        · exact absurd heq hab
      · rintro (h | heq)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨trivial, heq⟩))
  rw [hceq, hu, fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n b)]

theorem addEdge_deg_right {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (a b : Fin n) (hab : a ≠ b) (hnadj : ¬ G.adj a b) :
    gDeg (G.addEdge a b hab) b = gDeg G b + 1 := by
  unfold gDeg
  have hnadj' : ¬ G.adj b a := fun h => hnadj (G.symm b a h)
  have hdisj : ∀ w ∈ List.finRange n, ¬ (G.adj b w ∧ w = a) := fun _ _ ⟨h1, h2⟩ => hnadj' (h2 ▸ h1)
  have hu := fcard_disjoint_union (List.finRange n) (fun w => G.adj b w) (fun w => w = a) hdisj
  have hceq : fcard (List.finRange n) (fun w => (G.addEdge a b hab).adj b w) =
              fcard (List.finRange n) (fun w => G.adj b w ∨ w = a) :=
    fcard_congr (fun w _ => by
      simp only [SGraph.addEdge]
      constructor
      · rintro (h | ⟨heq, _⟩ | ⟨_, rfl⟩)
        · exact Or.inl h
        · exact absurd heq.symm hab
        · exact Or.inr rfl
      · rintro (h | heq)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨trivial, heq⟩))
  rw [hceq, hu, fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n a)]

theorem addEdge_codeg_eq {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (a b : Fin n) (hab : a ≠ b) :
    gCodeg (G.addEdge a b hab) a b = gCodeg G a b := by
  unfold gCodeg
  apply fcard_congr
  intro w _
  simp only [SGraph.addEdge]
  constructor
  · rintro ⟨h1 | ⟨_, hw1⟩ | ⟨he, _⟩, h2 | ⟨he2, _⟩ | ⟨_, hw2⟩⟩
    · exact ⟨h1, h2⟩
    · exact absurd he2.symm hab
    · exact absurd (hw2 ▸ h1) (G.loopless a)
    · exact absurd (hw1 ▸ h2) (G.loopless b)
    · exact absurd he2.symm hab
    · exact absurd (hw2.symm.trans hw1) hab
    · exact absurd he hab
    · exact absurd he hab
    · exact absurd he hab
  · intro ⟨h1, h2⟩; exact ⟨Or.inl h1, Or.inl h2⟩

theorem copy_addEdge_uses_edge {n : Nat} (G : SGraph n)
    (a b : Fin n) (hab : a ≠ b) (hfree : IsHFree G)
    (f : HVert → Fin n) (hinj : ∀ u v, f u = f v → u = v)
    (hadj : ∀ u v, hAdj u v → (G.addEdge a b hab).adj (f u) (f v)) :
    ∃ i j : HVert, hAdj i j ∧ f i = a ∧ f j = b := by
  by_cases hex : ∃ i j : HVert, hAdj i j ∧ f i = a ∧ f j = b
  · exact hex
  · exfalso
    apply hfree
    refine ⟨f, hinj, fun u v huv => ?_⟩
    rcases hadj u v huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact absurd ⟨u, v, huv, h1, h2⟩ hex
    · exact absurd ⟨v, u, hAdj_symm u v huv, h2, h1⟩ hex

/-- Equation (3.1) + Lemma 3.1: every embedding of H into G + uv maps some edge ij to uv
    with `hCodeg i j <= gCodeg G u v` and `max (hDeg i) (hDeg j) <= max (gDeg G u) (gDeg G v) + 1`. -/
theorem saturated_pair_eq {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (hfree : IsHFree G) (u v : Fin n) (huv : u ≠ v) (hnadj : ¬ G.adj u v)
    (f : HVert → Fin n) (hinj : ∀ x y, f x = f y → x = y)
    (hadj : ∀ x y, hAdj x y → (G.addEdge u v huv).adj (f x) (f y)) :
    ∃ i j : HVert, hAdj i j ∧ f i = u ∧ f j = v ∧
      max (hDeg i) (hDeg j) ≤ max (gDeg G u) (gDeg G v) + 1 ∧
      hCodeg i j ≤ gCodeg G u v ∧
      48 ≤ hWeight i j ∧
      hWeight i j ≤ max (gDeg G u) (gDeg G v) + 1 + gCodeg G u v := by
  obtain ⟨i, j, hij, hfi, hfj⟩ := copy_addEdge_uses_edge G u v huv hfree f hinj hadj
  have hdi : hDeg i ≤ gDeg G u + 1 := by
    have := embedding_deg_le (G.addEdge u v huv) f hinj hadj i
    rw [hfi, addEdge_deg_left G u v huv hnadj] at this
    exact this
  have hdj : hDeg j ≤ gDeg G v + 1 := by
    have := embedding_deg_le (G.addEdge u v huv) f hinj hadj j
    rw [hfj, addEdge_deg_right G u v huv hnadj] at this
    exact this
  have hc : hCodeg i j ≤ gCodeg G u v := by
    have := embedding_codeg_le (G.addEdge u v huv) f hinj hadj i j
    rw [hfi, hfj, addEdge_codeg_eq G u v huv] at this
    exact this
  have hlw := lem_weight i j hij
  have hm : max (hDeg i) (hDeg j) ≤ max (gDeg G u) (gDeg G v) + 1 := by omega
  exact ⟨i, j, hij, hfi, hfj, hm, hc, hlw.2.2.1, by unfold hWeight; omega⟩

theorem exists_min_deg_list {n : Nat} (l : List (Fin n)) (hl : l ≠ []) (f : Fin n → Nat) :
    ∃ u ∈ l, ∀ v ∈ l, f u ≤ f v := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact ⟨x, List.mem_cons_self .., fun v hv => by
        rcases List.mem_cons.mp hv with rfl | h
        · exact Nat.le_refl _
        · cases h⟩
    | cons y ys =>
      obtain ⟨m, hm, hmin⟩ := ih (List.cons_ne_nil y ys)
      by_cases hx : f x ≤ f m
      · exact ⟨x, List.mem_cons_self .., fun v hv => by
          rcases List.mem_cons.mp hv with rfl | h
          · exact Nat.le_refl _
          · exact Nat.le_trans hx (hmin v h)⟩
      · exact ⟨m, List.mem_cons_of_mem _ hm, fun v hv => by
          rcases List.mem_cons.mp hv with rfl | h
          · omega
          · exact hmin v h⟩

/-- Equation (3.3): `2*e(G) = 2*e(G[W]) + sum_{v ∈ R} (deg_G(v) + b_v)`. -/
theorem twoEdges_decomp {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (W : Fin n → Prop) [DecidablePred W] :
    twoEdges G =
      fsum (List.finRange n) (fun x => if W x then fcard (List.finRange n) (fun y => W y ∧ G.adj x y) else 0) +
      fsum (List.finRange n) (fun v => if ¬ W v then gDeg G v + fcard (List.finRange n) (fun w => W w ∧ G.adj v w) else 0) := by
  unfold twoEdges
  have hdeg_split : ∀ x : Fin n,
      gDeg G x = fcard (List.finRange n) (fun y => W y ∧ G.adj x y) +
                 fcard (List.finRange n) (fun y => ¬ W y ∧ G.adj x y) := by
    intro x
    unfold gDeg
    have hdisj : ∀ y ∈ List.finRange n, ¬ ((W y ∧ G.adj x y) ∧ (¬ W y ∧ G.adj x y)) :=
      fun _ _ ⟨⟨h1, _⟩, h2, _⟩ => h2 h1
    have hu := fcard_disjoint_union (List.finRange n) (fun y => W y ∧ G.adj x y) (fun y => ¬ W y ∧ G.adj x y) hdisj
    have hceq : fcard (List.finRange n) (fun y => (W y ∧ G.adj x y) ∨ (¬ W y ∧ G.adj x y)) =
                fcard (List.finRange n) (fun y => G.adj x y) :=
      fcard_congr (fun y _ => by
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; by_cases hw : W y; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩)
    rw [hceq] at hu; exact hu
  have hsplit_all :
      fsum (List.finRange n) (fun x => gDeg G x) =
      fsum (List.finRange n) (fun x => if W x then gDeg G x else 0) +
      fsum (List.finRange n) (fun x => if ¬ W x then gDeg G x else 0) := by
    rw [← fsum_add]
    apply fsum_congr
    intro x _
    by_cases hw : W x <;> simp [hw]
  rw [hsplit_all]
  have hW_part :
      fsum (List.finRange n) (fun x => if W x then gDeg G x else 0) =
      fsum (List.finRange n) (fun x => if W x then fcard (List.finRange n) (fun y => W y ∧ G.adj x y) else 0) +
      fsum (List.finRange n) (fun x => if W x then fcard (List.finRange n) (fun y => ¬ W y ∧ G.adj x y) else 0) := by
    rw [← fsum_add]
    apply fsum_congr
    intro x _
    by_cases hw : W x
    · simp only [hw, ite_true]; exact hdeg_split x
    · simp only [hw, ite_false]
  rw [hW_part]
  have hcross :
      fsum (List.finRange n) (fun x => if W x then fcard (List.finRange n) (fun y => ¬ W y ∧ G.adj x y) else 0) =
      fsum (List.finRange n) (fun v => if ¬ W v then fcard (List.finRange n) (fun w => W w ∧ G.adj v w) else 0) := by
    have hL : fsum (List.finRange n) (fun x => if W x then fcard (List.finRange n) (fun y => ¬ W y ∧ G.adj x y) else 0) =
              fsum (List.finRange n) (fun x => fsum (List.finRange n) (fun y => if W x ∧ ¬ W y ∧ G.adj x y then 1 else 0)) := by
      apply fsum_congr; intro x _
      by_cases hw : W x
      · simp only [hw, ite_true, true_and]
        exact (fsum_indicator (List.finRange n) (fun y => ¬ W y ∧ G.adj x y)).symm
      · simp only [hw, ite_false, false_and]
        rw [fsum_const, Nat.mul_zero]
    have hR : fsum (List.finRange n) (fun v => if ¬ W v then fcard (List.finRange n) (fun w => W w ∧ G.adj v w) else 0) =
              fsum (List.finRange n) (fun v => fsum (List.finRange n) (fun w => if W w ∧ ¬ W v ∧ G.adj w v then 1 else 0)) := by
      apply fsum_congr; intro v _
      by_cases hw : W v
      · simp only [hw, not_true_eq_false, ite_false, false_and, and_false]
        rw [fsum_const, Nat.mul_zero]
      · simp only [hw, not_false_eq_true, ite_true, true_and]
        rw [← fsum_indicator (List.finRange n) (fun w => W w ∧ G.adj v w)]
        apply fsum_congr; intro w _
        by_cases h1 : W w ∧ G.adj v w
        · simp [h1.1, G.symm v w h1.2, h1]
        · have h2 : ¬ (W w ∧ G.adj w v) := fun ⟨ha, hb⟩ => h1 ⟨ha, G.symm w v hb⟩
          simp [h1, h2]
    rw [hL, hR, fsum_fin_swap]
  have hR_add :
      fsum (List.finRange n) (fun v => if ¬ W v then fcard (List.finRange n) (fun w => W w ∧ G.adj v w) else 0) +
      fsum (List.finRange n) (fun x => if ¬ W x then gDeg G x else 0) =
      fsum (List.finRange n) (fun v => if ¬ W v then gDeg G v + fcard (List.finRange n) (fun w => W w ∧ G.adj v w) else 0) := by
    rw [← fsum_add]
    apply fsum_congr; intro v _
    by_cases hw : W v <;> simp [hw, Nat.add_comm]
  omega

/-- Global lower bound (Theorem 1.1): for every `n : Nat` and every `H`-saturated graph `G`
    on `n` vertices, `2 * e(G) >= 47 * (n - 48)`. -/
theorem tuza_lower_bound {n : Nat} (G : SGraph n) [DecidableRel G.adj] (hsat : IsHSaturated G) :
    47 * n ≤ twoEdges G + 47 * 48 := by
  by_cases hn0 : n = 0
  · subst hn0; omega
  · have hne : List.finRange n ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    obtain ⟨u, _, hmin⟩ := exists_min_deg_list (List.finRange n) hne (fun v => gDeg G v)
    let d := gDeg G u
    by_cases hd : 48 ≤ d
    · have hsum : n * 48 ≤ twoEdges G := by
        unfold twoEdges
        have := fsum_const_le (l := List.finRange n) (f := fun v => gDeg G v) (c := 48)
          (fun v hv => Nat.le_trans hd (hmin v hv))
        rw [List.length_finRange] at this; exact this
      omega
    · let W : Fin n → Prop := fun x => x = u ∨ G.adj u x
      have hW_card : fcard (List.finRange n) W = d + 1 := by
        have hdisj : ∀ x ∈ List.finRange n, ¬ (x = u ∧ G.adj u x) := fun _ _ ⟨rfl, h⟩ => G.loopless _ h
        have hu := fcard_disjoint_union (List.finRange n) (fun x => x = u) (fun x => G.adj u x) hdisj
        rw [fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n u)] at hu
        show fcard (List.finRange n) (fun x => x = u ∨ G.adj u x) = gDeg G u + 1
        unfold gDeg; omega
      have hR_card : fcard (List.finRange n) (fun v => ¬ W v) + (d + 1) = n := by
        have h := fcard_add_compl (List.finRange n) W
        rw [hW_card, List.length_finRange] at h; omega
      have hcv_ge : ∀ v : Fin n, ¬ W v → 47 ≤ gDeg G v + fcard (List.finRange n) (fun w => W w ∧ G.adj v w) := by
        intro v hv
        have huv : u ≠ v := fun heq => hv (Or.inl heq.symm)
        have hnadj : ¬ G.adj u v := fun h => hv (Or.inr h)
        obtain ⟨f, hinj, hadj⟩ := hsat.2 u v huv hnadj
        obtain ⟨i, j, hij, hfi, hfj, _, _, h48, hle⟩ := saturated_pair_eq G hsat.1 u v huv hnadj f hinj hadj
        have hmax_eq : max (gDeg G u) (gDeg G v) = gDeg G v := by
          have := hmin v (mem_finRange n v); omega
        have hb_eq : gCodeg G u v = fcard (List.finRange n) (fun w => W w ∧ G.adj v w) := by
          unfold gCodeg
          apply fcard_congr; intro w _
          constructor
          · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
          · rintro ⟨hw | h1, h2⟩
            · subst hw; exact absurd (G.symm v w h2) hnadj
            · exact ⟨h1, h2⟩
        omega
      have hdecomp := twoEdges_decomp G W
      have hR_sum : 47 * fcard (List.finRange n) (fun v => ¬ W v) ≤
                    fsum (List.finRange n) (fun v => if ¬ W v then gDeg G v + fcard (List.finRange n) (fun w => W w ∧ G.adj v w) else 0) := by
        have h1 : ∀ (l : List (Fin n)),
            fcard l (fun v => ¬ W v) * 47 ≤
            fsum l (fun v => if ¬ W v then gDeg G v + fcard (List.finRange n) (fun w => W w ∧ G.adj v w) else 0) := by
          intro l
          induction l with
          | nil => simp [fcard, fsum]
          | cons x xs ih =>
            rw [fcard_cons, fsum_cons]
            by_cases hx : ¬ W x
            · have hcx := hcv_ge x hx
              simp only [hx, not_false_eq_true, ite_true]
              rw [Nat.add_mul, Nat.one_mul]
              exact Nat.add_le_add hcx ih
            · simp only [hx, ite_false, Nat.zero_add]; exact ih
        have := h1 (List.finRange n)
        rw [Nat.mul_comm] at this; exact this
      omega

/-! ## Section 8: `lem_cover`, `lem_types`, `lem_II`, `lem_I`, gap bound, and non-convergence -/

/-- Any duplicate-free list `src` maps injectively into any list `dst` with `src.length ≤ dst.length`. -/
theorem exists_inj_list {α β : Type} [DecidableEq α] [DecidableEq β]
    (src : List α) (dst : List β) (hs : src.Nodup) (hd : dst.Nodup) (hle : src.length ≤ dst.length)
    (dflt : β) :
    ∃ f : α → β,
      (∀ x ∈ src, f x ∈ dst) ∧
      (∀ x ∈ src, ∀ y ∈ src, f x = f y → x = y) := by
  induction src generalizing dst with
  | nil =>
    exact ⟨fun _ => dflt, fun _ hm => by simp at hm, fun _ hm => by simp at hm⟩
  | cons a as ih =>
    have ⟨hnot, has⟩ := List.nodup_cons.mp hs
    cases dst with
    | nil => simp at hle
    | cons b bs =>
      have ⟨hbnot, hbs⟩ := List.nodup_cons.mp hd
      simp only [List.length_cons] at hle
      obtain ⟨g, hmem, hinj⟩ := ih bs has hbs (by omega)
      refine ⟨fun x => if x = a then b else g x, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxa
        · simp
        · have hne : x ≠ a := fun heq => hnot (heq ▸ hxa)
          simp only [hne, ite_false]
          exact List.mem_cons_of_mem _ (hmem x hxa)
      · intro x hx y hy hxy
        by_cases hxa : x = a <;> by_cases hya : y = a
        · rw [hxa, hya]
        · simp only [hxa, ite_true, hya, ite_false] at hxy
          have hym : y ∈ as := by
            rcases List.mem_cons.mp hy with rfl | h; exact absurd rfl hya; exact h
          exact absurd (hxy ▸ hmem y hym) hbnot
        · simp only [hxa, ite_false, hya, ite_true] at hxy
          have hxm : x ∈ as := by
            rcases List.mem_cons.mp hx with rfl | h; exact absurd rfl hxa; exact h
          exact absurd (hxy.symm ▸ hmem x hxm) hbnot
        · simp only [hxa, ite_false, hya, ite_false] at hxy
          have hxm : x ∈ as := by rcases List.mem_cons.mp hx with rfl | h; exact absurd rfl hxa; exact h
          have hym : y ∈ as := by rcases List.mem_cons.mp hy with rfl | h; exact absurd rfl hya; exact h
          exact hinj x hxm y hym hxy

/-- Equation (2.1): if `P` is a 10-element set of universal vertices in `G`, and `T ⊆ V(H)`
    has size 10, then any embedding of `H - T` into `G - P` extends to an embedding of `H` in `G`. -/
theorem hasCopy_of_sub_embedding {n : Nat} (G : SGraph n)
    (P : List (Fin n)) (hPnd : P.Nodup) (hPlen : P.length = 10)
    (hPuniv : ∀ p ∈ P, ∀ v : Fin n, v ≠ p → G.adj p v)
    (T : List HVert) (hTnd : T.Nodup) (hTlen : T.length = 10)
    (g : HVert → Fin n)
    (hg_notP : ∀ x, x ∉ T → g x ∉ P)
    (hg_inj : ∀ x, x ∉ T → ∀ y, y ∉ T → g x = g y → x = y)
    (hg_adj : ∀ x y, x ∉ T → y ∉ T → hAdj x y → G.adj (g x) (g y)) :
    HasCopy G := by
  obtain ⟨e, he_mem, he_inj⟩ := exists_inj_list T P hTnd hPnd (by omega) (match P with | p :: _ => p | [] => by exfalso; simp at hPlen)
  let f : HVert → Fin n := fun x => if x ∈ T then e x else g x
  have hf_inj : ∀ x y, f x = f y → x = y := by
    intro x y hxy
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · simp only [f, hx, hy, ite_true] at hxy; exact he_inj x hx y hy hxy
    · simp only [f, hx, hy, ite_true, ite_false] at hxy
      exact absurd (hxy ▸ he_mem x hx) (hg_notP y hy)
    · simp only [f, hx, hy, ite_true, ite_false] at hxy
      exact absurd (hxy.symm ▸ he_mem y hy) (hg_notP x hx)
    · simp only [f, hx, hy, ite_false] at hxy; exact hg_inj x hx y hy hxy
  refine ⟨f, hf_inj, fun x y hxy => ?_⟩
  have hne : f x ≠ f y := fun heq => hAdj_loopless x (hf_inj x y heq ▸ hxy)
  by_cases hx : x ∈ T
  · simp only [f, hx, ite_true] at hne ⊢
    exact hPuniv (e x) (he_mem x hx) (f y) hne.symm
  · by_cases hy : y ∈ T
    · simp only [f, hx, hy, ite_true, ite_false] at hne ⊢
      exact G.symm _ _ (hPuniv (e y) (he_mem y hy) (g x) hne)
    · simp only [f, hx, hy, ite_false]
      exact hg_adj x y hx hy hxy

theorem nodup_erase {α : Type} [DecidableEq α] (l : List α) (a : α) (hl : l.Nodup) : (l.erase a).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    have ⟨hynot, hys⟩ := List.nodup_cons.mp hl
    by_cases hya : y = a
    · subst hya; rw [List.erase_cons_head]; exact hys
    · rw [List.erase_cons_tail (by intro h; exact hya (beq_iff_eq.mp h)), List.nodup_cons]
      exact ⟨fun hm => hynot (List.mem_of_mem_erase hm), ih hys⟩

theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] (l : List α) (a : α) (hl : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => intro h; cases h
  | cons y ys ih =>
    have ⟨hynot, hys⟩ := List.nodup_cons.mp hl
    by_cases hya : y = a
    · subst hya; rw [List.erase_cons_head]; exact hynot
    · rw [List.erase_cons_tail (by intro h; exact hya (beq_iff_eq.mp h)), List.mem_cons]
      rintro (rfl | h)
      · exact hya rfl
      · exact ih hys h

theorem fcard_mem_eq_length {α : Type} [DecidableEq α] (a b : List α)
    (ha : a.Nodup) (hb : b.Nodup) (hsub : ∀ x ∈ b, x ∈ a) :
    fcard a (fun x => x ∈ b) = b.length := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x _ => exact absurd (hsub x (List.mem_cons_self ..)) (by simp)
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp ha
    rw [fcard_cons]
    by_cases hxb : x ∈ b
    · simp only [hxb, ite_true]
      have her := ih (b.erase x) hxs (nodup_erase b x hb) (fun z hz => by
        have hza := hsub z (List.mem_of_mem_erase hz)
        have hzx : z ≠ x := fun heq => not_mem_erase_of_nodup b x hb (heq ▸ hz)
        rcases List.mem_cons.mp hza with rfl | h
        · exact absurd rfl hzx
        · exact h)
      have hcongr_er : fcard xs (fun z => z ∈ b) = fcard xs (fun z => z ∈ b.erase x) :=
        fcard_congr (fun z hz => by
          have hzx : z ≠ x := fun heq => hxnot (heq ▸ hz)
          exact (List.mem_erase_of_ne hzx).symm)
      have hlen_er := List.length_erase_of_mem hxb
      have hpos := List.length_pos_of_mem hxb
      rw [hcongr_er, her, hlen_er]; omega
    · simp only [hxb, ite_false, Nat.zero_add]
      exact ih b hxs hb (fun z hz => by
        rcases List.mem_cons.mp (hsub z hz) with rfl | h
        · exact absurd hz hxb
        · exact h)

/-- If a list `src` has size `≤ dst.length`, we can map `src` injectively into `dst`
    while sending a given duplicate-free subset `sub ⊆ src` into `subDst ⊆ dst`. -/
theorem exists_inj_list_with_sub {α β : Type} [DecidableEq α] [DecidableEq β]
    (src : List α) (sub : List α) (dst : List β) (subDst : List β)
    (hsrc_nd : src.Nodup) (hsub_nd : sub.Nodup) (hdst_nd : dst.Nodup) (hsubDst_nd : subDst.Nodup)
    (hsub_in : ∀ x ∈ sub, x ∈ src)
    (hsubDst_in : ∀ y ∈ subDst, y ∈ dst)
    (hlen_sub : sub.length ≤ subDst.length)
    (hlen_all : src.length ≤ dst.length)
    (dflt : β) :
    ∃ f : α → β,
      (∀ x ∈ src, f x ∈ dst) ∧
      (∀ x ∈ sub, f x ∈ subDst) ∧
      (∀ x ∈ src, ∀ y ∈ src, f x = f y → x = y) := by
  obtain ⟨f1, hf1_mem, hf1_inj⟩ := exists_inj_list sub subDst hsub_nd hsubDst_nd hlen_sub dflt
  let restSrc := src.filter (fun x => decide (x ∉ sub))
  let usedDst := sub.map f1
  let restDst := dst.filter (fun y => decide (y ∉ usedDst))
  have hused_nd : usedDst.Nodup := fcard_map_injective sub f1 (fun a ha b hb h => hf1_inj a ha b hb h) hsub_nd
  have hused_sub : ∀ y ∈ usedDst, y ∈ dst := by
    intro y hy; rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩; exact hsubDst_in _ (hf1_mem x hx)
  have hrest_src_len : restSrc.length + sub.length = src.length := by
    have hdisj : ∀ x ∈ src, ¬ (x ∉ sub ∧ x ∈ sub) := fun _ _ ⟨h1, h2⟩ => h1 h2
    have hu := fcard_disjoint_union src (fun x => x ∉ sub) (fun x => x ∈ sub) hdisj
    have hsub_len : fcard src (fun x => x ∈ sub) = sub.length :=
      fcard_mem_eq_length src sub hsrc_nd hsub_nd hsub_in
    have hce : fcard src (fun x => x ∉ sub ∨ x ∈ sub) = src.length :=
      (fcard_eq_length_iff _ _).mpr (fun x _ => by by_cases h : x ∈ sub; exact Or.inr h; exact Or.inl h)
    rw [hce, hsub_len] at hu; exact hu.symm
  have hrest_dst_len : restDst.length + usedDst.length = dst.length := by
    have hdisj : ∀ y ∈ dst, ¬ (y ∉ usedDst ∧ y ∈ usedDst) := fun _ _ ⟨h1, h2⟩ => h1 h2
    have hu := fcard_disjoint_union dst (fun y => y ∉ usedDst) (fun y => y ∈ usedDst) hdisj
    have hused_len : fcard dst (fun y => y ∈ usedDst) = usedDst.length :=
      fcard_mem_eq_length dst usedDst hdst_nd hused_nd hused_sub
    have hce : fcard dst (fun y => y ∉ usedDst ∨ y ∈ usedDst) = dst.length :=
      (fcard_eq_length_iff _ _).mpr (fun y _ => by by_cases h : y ∈ usedDst; exact Or.inr h; exact Or.inl h)
    rw [hce, hused_len] at hu; exact hu.symm
  have hused_len_eq : usedDst.length = sub.length := List.length_map _
  obtain ⟨f2, hf2_mem, hf2_inj⟩ := exists_inj_list restSrc restDst (nodup_filter src _ hsrc_nd) (nodup_filter dst _ hdst_nd) (by omega) dflt
  refine ⟨fun x => if x ∈ sub then f1 x else f2 x, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxs : x ∈ sub
    · simp only [hxs, ite_true]; exact hsubDst_in _ (hf1_mem x hxs)
    · simp only [hxs, ite_false]
      have hxr : x ∈ restSrc := List.mem_filter.mpr ⟨hx, decide_eq_true hxs⟩
      exact (List.mem_filter.mp (hf2_mem x hxr)).1
  · intro x hxs; simp only [hxs, ite_true]; exact hf1_mem x hxs
  · intro x hx y hy hxy
    by_cases hxs : x ∈ sub <;> by_cases hys : y ∈ sub
    · simp only [hxs, hys, ite_true] at hxy; exact hf1_inj x hxs y hys hxy
    · simp only [hxs, hys, ite_true, ite_false] at hxy
      have hyr : y ∈ restSrc := List.mem_filter.mpr ⟨hy, decide_eq_true hys⟩
      have hnot := of_decide_eq_true (List.mem_filter.mp (hf2_mem y hyr)).2
      exact absurd (hxy ▸ List.mem_map_of_mem (f := f1) hxs) hnot
    · simp only [hxs, hys, ite_true, ite_false] at hxy
      have hxr : x ∈ restSrc := List.mem_filter.mpr ⟨hx, decide_eq_true hxs⟩
      have hnot := of_decide_eq_true (List.mem_filter.mp (hf2_mem x hxr)).2
      exact absurd (hxy.symm ▸ List.mem_map_of_mem (f := f1) hys) hnot
    · simp only [hxs, hys, ite_false] at hxy
      have hxr : x ∈ restSrc := List.mem_filter.mpr ⟨hx, decide_eq_true hxs⟩
      have hyr : y ∈ restSrc := List.mem_filter.mpr ⟨hy, decide_eq_true hys⟩
      exact hf2_inj x hxr y hyr hxy

/-- Clique predicate on a duplicate-free list of vertices. -/
def IsCliqueList {n : Nat} (G : SGraph n) (M : List (Fin n)) : Prop :=
  M.Nodup ∧ ∀ u ∈ M, ∀ v ∈ M, u ≠ v → G.adj u v

/-- Disjointness helper for two lists. -/
def ListsDisj {α : Type} (a b : List α) : Prop := ∀ x ∈ a, x ∉ b

/-- Component-isolation helper: `Q` is a `28`-clique in `G - P` with no edges to other vertices of `G - P`. -/
def IsIso28In {n : Nat} (G : SGraph n) (P Q : List (Fin n)) : Prop :=
  IsCliqueList G Q ∧ Q.length = 28 ∧ ListsDisj Q P ∧
  ∀ q ∈ Q, ∀ v : Fin n, v ∉ P → v ∉ Q → ¬ G.adj q v

/-- Lemma 2.2 (arXiv:2612.41430): if `G` is `H`-free, `P` is a 10-element set of universal vertices,
    and `Q1, Q2, Q3` are three distinct isolated `28`-clique components of `G - P`, then any two
    distinct `28`-cliques `M, N` in `G - P` are disjoint and have no edges between them. -/
theorem lem_cover_no_touch {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (hfree : IsHFree G)
    (P : List (Fin n)) (hPnd : P.Nodup) (hPlen : P.length = 10)
    (hPuniv : ∀ p ∈ P, ∀ v : Fin n, v ≠ p → G.adj p v)
    (Q1 Q2 Q3 : List (Fin n))
    (hQ1 : IsIso28In G P Q1) (hQ2 : IsIso28In G P Q2) (hQ3 : IsIso28In G P Q3)
    (hQ12 : ListsDisj Q1 Q2) (hQ13 : ListsDisj Q1 Q3) (hQ23 : ListsDisj Q2 Q3)
    (M N : List (Fin n))
    (hM : IsCliqueList G M) (hMlen : M.length = 28) (hMP : ListsDisj M P)
    (hN : IsCliqueList G N) (hNlen : N.length = 28) (hNP : ListsDisj N P)
    (hMN_ne : ∃ x ∈ N, x ∉ M) :
    ListsDisj M N ∧ ∀ m ∈ M, ∀ k ∈ N, ¬ G.adj m k := by
  let inter := M.filter (fun x => decide (x ∈ N))
  let diffNM := N.filter (fun x => decide (x ∉ M))
  have hinter_nd : inter.Nodup := nodup_filter M _ hM.1
  have hdiffNM_nd : diffNM.Nodup := nodup_filter N _ hN.1
  have hinter_sum : inter.length + diffNM.length = 28 := by
    have hdisj : ∀ x ∈ N, ¬ (x ∈ M ∧ x ∉ M) := fun _ _ ⟨h1, h2⟩ => h2 h1
    have hu := fcard_disjoint_union N (fun x => x ∈ M) (fun x => x ∉ M) hdisj
    have h1 : fcard N (fun x => x ∈ M) = inter.length := by
      have hsub : ∀ x, x ∈ N ∧ x ∈ M ↔ x ∈ M ∧ x ∈ N := fun _ => And.comm
      have hlen_eq : ∀ (a b : List (Fin n)), a.Nodup → b.Nodup →
          fcard a (fun x => x ∈ b) = fcard b (fun x => x ∈ a) := by
        intro a b ha hb
        have := fsum_fin_swap a b (fun x y => if x = y then 1 else 0)
        have hL : fsum a (fun x => fsum b (fun y => if x = y then 1 else 0)) = fcard a (fun x => x ∈ b) := by
          rw [← fsum_indicator a (fun x => x ∈ b)]
          apply fsum_congr; intro x _
          rw [fsum_indicator]
          by_cases hxb : x ∈ b
          · simp only [hxb, ite_true]
            have hc : fcard b (fun y => x = y) = fcard b (fun y => y = x) := fcard_congr (fun _ _ => eq_comm)
            rw [hc, fcard_eq_one_of_nodup hb hxb]
          · simp only [hxb, ite_false]
            exact (fcard_eq_zero_iff _ _).mpr (fun y hy heq => hxb (heq ▸ hy))
        have hR : fsum b (fun y => fsum a (fun x => if x = y then 1 else 0)) = fcard b (fun y => y ∈ a) := by
          rw [← fsum_indicator b (fun y => y ∈ a)]
          apply fsum_congr; intro y _
          rw [fsum_indicator]
          by_cases hya : y ∈ a
          · simp only [hya, ite_true]; exact fcard_eq_one_of_nodup ha hya
          · simp only [hya, ite_false]
            exact (fcard_eq_zero_iff _ _).mpr (fun x hx heq => hya (heq ▸ hx))
        rw [hL, hR] at this; exact this
      exact (hlen_eq N M hN.1 hM.1)
    have hce : fcard N (fun x => x ∈ M ∨ x ∉ M) = 28 := by
      rw [(fcard_eq_length_iff _ _).mpr (fun x _ => by by_cases h : x ∈ M; exact Or.inl h; exact Or.inr h), hNlen]
    rw [hce, h1] at hu; exact hu.symm
  have hdiff_pos : 0 < diffNM.length := by
    rcases hMN_ne with ⟨x, hxN, hxM⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hxN, decide_eq_true hxM⟩)
  -- Helper: if M and N intersect or share an edge, both are disjoint from Q1, Q2, Q3.
  have hdisj_Q : ∀ (Q : List (Fin n)), IsIso28In G P Q →
      (∃ m ∈ M, ∃ k ∈ N, m = k ∨ G.adj m k) → ListsDisj M Q ∧ ListsDisj N Q := by
    intro Q hQ ⟨m0, hm0M, k0, hk0N, hmk⟩
    have hM_disj_Q : ListsDisj M Q := by
      intro x hxM hxQ
      have hMallQ : ∀ y ∈ M, y ∈ Q := by
        intro y hyM
        by_cases hyx : y = x
        · exact hyx ▸ hxQ
        · by_cases hyQ : y ∈ Q
          · exact hyQ
          · exact absurd (hQ.1.1 |> fun _ => hM.2 x hxM y hyM (Ne.symm hyx)) (hQ.2.2.2 x hxQ y (hMP y hyM) hyQ)
      have hNallQ : ∀ z ∈ N, z ∈ Q := by
        have hk0Q : k0 ∈ Q := by
          rcases hmk with rfl | hadj
          · exact hMallQ m0 hm0M
          · by_cases h : k0 ∈ Q
            · exact h
            · exact absurd hadj (hQ.2.2.2 m0 (hMallQ m0 hm0M) k0 (hNP k0 hk0N) h)
        intro z hzN
        by_cases hzk : z = k0
        · exact hzk ▸ hk0Q
        · by_cases hzQ : z ∈ Q
          · exact hzQ
          · exact absurd (hN.2 k0 hk0N z hzN (Ne.symm hzk)) (hQ.2.2.2 k0 hk0Q z (hNP z hzN) hzQ)
      rcases hMN_ne with ⟨w, hwN, hwM⟩
      have hwQ : w ∈ Q := hNallQ w hwN
      have hlen_gt : Q.length < (w :: M).length := by simp [hMlen, hQ.2.1]
      have hnd_wM : (w :: M).Nodup := List.nodup_cons.mpr ⟨hwM, hM.1⟩
      have hsub_wM : ∀ y ∈ w :: M, y ∈ Q := by
        intro y hy; rcases List.mem_cons.mp hy with rfl | hyM; exact hwQ; exact hMallQ y hyM
      have hle_len : ∀ (a b : List (Fin n)), a.Nodup → (∀ y ∈ a, y ∈ b) → a.length ≤ b.length := by
        intro a
        induction a with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons y ys ih =>
          intro b hnd hsub
          have ⟨hnot, hys⟩ := List.nodup_cons.mp hnd
          have hyb : y ∈ b := hsub y (List.mem_cons_self ..)
          have hpos := List.length_pos_of_mem hyb
          have hb' := ih (b.erase y) hys (fun z hz =>
            (List.mem_erase_of_ne (fun heq => hnot (by rw [← heq]; exact hz))).mpr (hsub z (List.mem_cons_of_mem _ hz)))
          have her := List.length_erase_of_mem hyb
          simp only [List.length_cons]; omega
      have := hle_len (w :: M) Q hnd_wM hsub_wM
      omega
    have hN_disj_Q : ListsDisj N Q := by
      intro x hxN hxQ
      have hNallQ : ∀ y ∈ N, y ∈ Q := by
        intro y hyN
        by_cases hyx : y = x
        · exact hyx ▸ hxQ
        · by_cases hyQ : y ∈ Q
          · exact hyQ
          · exact absurd (hN.2 x hxN y hyN (Ne.symm hyx)) (hQ.2.2.2 x hxQ y (hNP y hyN) hyQ)
      have hm0Q : m0 ∈ Q := by
        rcases hmk with rfl | hadj
        · exact hNallQ m0 hk0N
        · by_cases h : m0 ∈ Q
          · exact h
          · exact absurd (G.symm m0 k0 hadj) (hQ.2.2.2 k0 (hNallQ k0 hk0N) m0 (hMP m0 hm0M) h)
      exact hM_disj_Q m0 hm0M hm0Q
    exact ⟨hM_disj_Q, hN_disj_Q⟩
  -- Prove both parts by contradiction using the three cases j = 0, 5 <= j <= 27, 1 <= j <= 4.
  have hmain : ¬ (∃ m ∈ M, ∃ k ∈ N, m = k ∨ G.adj m k) := by
    intro htouch
    obtain ⟨hMQ1, hNQ1⟩ := hdisj_Q Q1 hQ1 htouch
    obtain ⟨hMQ2, hNQ2⟩ := hdisj_Q Q2 hQ2 htouch
    obtain ⟨hMQ3, hNQ3⟩ := hdisj_Q Q3 hQ3 htouch
    by_cases hj0 : inter.length = 0
    · -- Case j = 0: take T = S, map A -> M, B -> N with ab on an edge between M and N, C -> Q1, D -> Q2.
      have hdisj_MN : ListsDisj M N := fun x hxM hxN => by
        have hmem_i : x ∈ inter := List.mem_filter.mpr ⟨hxM, decide_eq_true hxN⟩
        have hpos_i := List.length_pos_of_mem hmem_i
        omega
      rcases htouch with ⟨m0, hm0M, k0, hk0N, rfl | hadj_mk⟩
      · exact hdisj_MN m0 hm0M hk0N
      · obtain ⟨fA, hfA_mem, hfA_sub, hfA_inj⟩ :=
          exists_inj_list_with_sub allA [vA0] M [m0]
            (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 28))
            (by simp) hM.1 (by simp)
            (fun x hx => by simp at hx; subst hx; simp [allA, vA0, List.mem_map])
            (fun y hy => by simp at hy; subst hy; exact hm0M)
            (by simp) (by simp [allA, hMlen]) m0
        obtain ⟨fB, hfB_mem, hfB_sub, hfB_inj⟩ :=
          exists_inj_list_with_sub allB [vB0] N [k0]
            (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 28))
            (by simp) hN.1 (by simp)
            (fun x hx => by simp at hx; subst hx; simp [allB, vB0, List.mem_map])
            (fun y hy => by simp at hy; subst hy; exact hk0N)
            (by simp) (by simp [allB, hNlen]) k0
        obtain ⟨fC, hfC_mem, hfC_inj⟩ :=
          exists_inj_list allC Q1
            (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 23))
            hQ1.1.1 (by simp [allC, hQ1.2.1]) m0
        obtain ⟨fD, hfD_mem, hfD_inj⟩ :=
          exists_inj_list allD Q2
            (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 22))
            hQ2.1.1 (by simp [allD, hQ2.2.1]) m0
        have hfA0 : fA vA0 = m0 := by have := hfA_sub vA0 (by simp); simp at this; exact this
        have hfB0 : fB vB0 = k0 := by have := hfB_sub vB0 (by simp); simp at this; exact this
        let g : HVert → Fin n
          | .inA i => fA (.inA i)
          | .inB i => fB (.inB i)
          | .inC i => fC (.inC i)
          | .inD i => fD (.inD i)
          | .inS _ => m0
        have hSnd : allS.Nodup := fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 10)
        apply hfree
        apply hasCopy_of_sub_embedding G P hPnd hPlen hPuniv allS hSnd (by simp [allS]) g
        · intro x hx
          cases x with
          | inA i => exact hMP _ (hfA_mem _ (by simp [allA]))
          | inB i => exact hNP _ (hfB_mem _ (by simp [allB]))
          | inC i => exact hQ1.2.2.1 _ (hfC_mem _ (by simp [allC]))
          | inD i => exact hQ2.2.2.1 _ (hfD_mem _ (by simp [allD]))
          | inS i => exact absurd (by simp [allS]) hx
        · intro x hx y hy hxy
          cases x with
          | inA i => cases y with
            | inA j => exact hfA_inj _ (by simp [allA]) _ (by simp [allA]) hxy
            | inB j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfA_mem _ (by simp [allA])) (fun hm => hdisj_MN _ hm (hfB_mem _ (by simp [allB])))
            | inC j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfA_mem _ (by simp [allA])) (fun hm => hMQ1 _ hm (hfC_mem _ (by simp [allC])))
            | inD j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfA_mem _ (by simp [allA])) (fun hm => hMQ2 _ hm (hfD_mem _ (by simp [allD])))
            | inS j => exact absurd (by simp [allS]) hy
          | inB i => cases y with
            | inA j => simp only [g] at hxy; exact absurd (hxy ▸ hfA_mem _ (by simp [allA])) (fun hm => hdisj_MN _ hm (hfB_mem _ (by simp [allB])))
            | inB j => exact hfB_inj _ (by simp [allB]) _ (by simp [allB]) hxy
            | inC j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfB_mem _ (by simp [allB])) (fun hm => hNQ1 _ hm (hfC_mem _ (by simp [allC])))
            | inD j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfB_mem _ (by simp [allB])) (fun hm => hNQ2 _ hm (hfD_mem _ (by simp [allD])))
            | inS j => exact absurd (by simp [allS]) hy
          | inC i => cases y with
            | inA j => simp only [g] at hxy; exact absurd (hxy ▸ hfA_mem _ (by simp [allA])) (fun hm => hMQ1 _ hm (hfC_mem _ (by simp [allC])))
            | inB j => simp only [g] at hxy; exact absurd (hxy ▸ hfB_mem _ (by simp [allB])) (fun hm => hNQ1 _ hm (hfC_mem _ (by simp [allC])))
            | inC j => exact hfC_inj _ (by simp [allC]) _ (by simp [allC]) hxy
            | inD j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfC_mem _ (by simp [allC])) (fun hm => hQ12 _ hm (hfD_mem _ (by simp [allD])))
            | inS j => exact absurd (by simp [allS]) hy
          | inD i => cases y with
            | inA j => simp only [g] at hxy; exact absurd (hxy ▸ hfA_mem _ (by simp [allA])) (fun hm => hMQ2 _ hm (hfD_mem _ (by simp [allD])))
            | inB j => simp only [g] at hxy; exact absurd (hxy ▸ hfB_mem _ (by simp [allB])) (fun hm => hNQ2 _ hm (hfD_mem _ (by simp [allD])))
            | inC j => simp only [g] at hxy; exact absurd (hxy ▸ hfC_mem _ (by simp [allC])) (fun hm => hQ12 _ hm (hfD_mem _ (by simp [allD])))
            | inD j => exact hfD_inj _ (by simp [allD]) _ (by simp [allD]) hxy
            | inS j => exact absurd (by simp [allS]) hy
          | inS i => exact absurd (by simp [allS]) hx
        · intro x y hx hy hxy
          cases x with
          | inA i => cases y with
            | inA j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hM.2 _ (hfA_mem _ (by simp [allA])) _ (hfA_mem _ (by simp [allA]))
                (fun heq => hne (by injection (hfA_inj _ (by simp [allA]) _ (by simp [allA]) heq)))
            | inB j =>
              have ⟨hi0, hj0⟩ : i.val = 0 ∧ j.val = 0 := by simp only [hAdj, hAdjB, decide_eq_true_eq] at hxy; exact hxy
              have h1 : fA (.inA i) = m0 := by rw [← hfA0]; exact congrArg fA (congrArg HVert.inA (Fin.ext hi0))
              have h2 : fB (.inB j) = k0 := by rw [← hfB0]; exact congrArg fB (congrArg HVert.inB (Fin.ext hj0))
              simp only [g]; rw [h1, h2]; exact hadj_mk
            | inC j => simp [hAdj, hAdjB] at hxy
            | inD j => simp [hAdj, hAdjB] at hxy
            | inS j => exact absurd (by simp [allS]) hy
          | inB i => cases y with
            | inA j =>
              have ⟨hj0, hi0⟩ : j.val = 0 ∧ i.val = 0 := by simp only [hAdj, hAdjB, decide_eq_true_eq] at hxy; exact hxy
              have h1 : fA (.inA j) = m0 := by rw [← hfA0]; exact congrArg fA (congrArg HVert.inA (Fin.ext hj0))
              have h2 : fB (.inB i) = k0 := by rw [← hfB0]; exact congrArg fB (congrArg HVert.inB (Fin.ext hi0))
              simp only [g]; rw [h1, h2]; exact G.symm _ _ hadj_mk
            | inB j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hN.2 _ (hfB_mem _ (by simp [allB])) _ (hfB_mem _ (by simp [allB]))
                (fun heq => hne (by injection (hfB_inj _ (by simp [allB]) _ (by simp [allB]) heq)))
            | inC j => simp [hAdj, hAdjB] at hxy
            | inD j => simp [hAdj, hAdjB] at hxy
            | inS j => exact absurd (by simp [allS]) hy
          | inC i => cases y with
            | inA j => simp [hAdj, hAdjB] at hxy
            | inB j => simp [hAdj, hAdjB] at hxy
            | inC j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hQ1.1.2 _ (hfC_mem _ (by simp [allC])) _ (hfC_mem _ (by simp [allC]))
                (fun heq => hne (by injection (hfC_inj _ (by simp [allC]) _ (by simp [allC]) heq)))
            | inD j => simp [hAdj, hAdjB] at hxy
            | inS j => exact absurd (by simp [allS]) hy
          | inD i => cases y with
            | inA j => simp [hAdj, hAdjB] at hxy
            | inB j => simp [hAdj, hAdjB] at hxy
            | inC j => simp [hAdj, hAdjB] at hxy
            | inD j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hQ2.1.2 _ (hfD_mem _ (by simp [allD])) _ (hfD_mem _ (by simp [allD]))
                (fun heq => hne (by injection (hfD_inj _ (by simp [allD]) _ (by simp [allD]) heq)))
            | inS j => exact absurd (by simp [allS]) hy
          | inS i => exact absurd (by simp [allS]) hx
    · -- Now 1 <= inter.length <= 27
      have hpos_j : 1 ≤ inter.length := by omega
      have hdiff_ne : ∃ z0, z0 ∈ diffNM := by
        cases h : diffNM with
        | nil => simp [h] at hdiff_pos
        | cons z zs => exact ⟨z, List.mem_cons_self ..⟩
      rcases hdiff_ne with ⟨z0, hz0_d⟩
      have hz0N : z0 ∈ N := (List.mem_filter.mp hz0_d).1
      have hz0_notM : z0 ∉ M := of_decide_eq_true (List.mem_filter.mp hz0_d).2
      have hU_nd : (allS.filter (fun x => isU x)).Nodup := nodup_filter _ _ (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 10))
      have hV_nd : (allS.filter (fun x => isV x)).Nodup := nodup_filter _ _ (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 10))
      have hX_nd : (allA.filter (fun x => isX x)).Nodup := nodup_filter _ _ (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 28))
      have hY_nd : (allB.filter (fun x => isY x)).Nodup := nodup_filter _ _ (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 28))
      have hAX_nd : (allA.filter (fun x => !isX x)).Nodup := nodup_filter _ _ (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 28))
      have hBY_nd : (allB.filter (fun x => !isY x)).Nodup := nodup_filter _ _ (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 28))
      have hU_len : (allS.filter (fun x => isU x)).length = 5 := by decide
      have hV_len : (allS.filter (fun x => isV x)).length = 4 := by decide
      have hX_len : (allA.filter (fun x => isX x)).length = 3 := by decide
      have hY_len : (allB.filter (fun x => isY x)).length = 3 := by decide
      have hAX_len : (allA.filter (fun x => !isX x)).length = 25 := by decide
      have hBY_len : (allB.filter (fun x => !isY x)).length = 25 := by decide
      by_cases hj5 : 5 ≤ inter.length
      · -- Case 5 <= j <= 27: T = X ∪ Y ∪ V, map C ∪ U -> M (U -> inter), z -> z0, A\X -> Q1, B\Y -> Q2, D -> Q3.
        let T := allA.filter (fun x => isX x) ++ allB.filter (fun x => isY x) ++ allS.filter (fun x => isV x)
        let subU := allS.filter (fun x => isU x)
        let CU := allC ++ subU
        have hCU_nd : CU.Nodup := List.nodup_append.mpr
          ⟨fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 23), hU_nd,
           fun x hx y hy heq => by
             subst heq; simp only [allC, allS, subU, List.mem_filter, List.mem_map] at hx hy
             rcases hx with ⟨_, _, h1⟩; rcases hy with ⟨⟨_, _, h2⟩, _⟩; rw [← h1] at h2; cases h2⟩
        have hT_nd : T.Nodup := by
          have dXY : (allA.filter (fun x => isX x) ++ allB.filter (fun x => isY x)).Nodup :=
            List.nodup_append.mpr ⟨hX_nd, hY_nd, fun x hx y hy heq => by
              subst heq; simp only [allA, allB, List.mem_filter, List.mem_map] at hx hy
              rcases hx with ⟨⟨_, _, h1⟩, _⟩; rcases hy with ⟨⟨_, _, h2⟩, _⟩; rw [← h1] at h2; cases h2⟩
          exact List.nodup_append.mpr ⟨dXY, hV_nd, fun x hx y hy heq => by
            subst heq; simp only [allA, allB, allS, List.mem_append, List.mem_filter, List.mem_map] at hx hy
            rcases hx with ⟨⟨_, _, h1⟩, _⟩ | ⟨⟨_, _, h1⟩, _⟩ <;> (rcases hy with ⟨⟨_, _, h2⟩, _⟩; rw [← h1] at h2; cases h2)⟩
        have hT_len : T.length = 10 := by simp [T, hX_len, hY_len, hV_len]
        obtain ⟨fM, hfM_mem, hfM_sub, hfM_inj⟩ :=
          exists_inj_list_with_sub CU subU M inter hCU_nd hU_nd hM.1 hinter_nd
            (fun x hx => List.mem_append_right _ hx)
            (fun y hy => (List.mem_filter.mp hy).1)
            (by rw [hU_len]; exact hj5)
            (by rw [List.length_append, hU_len, hMlen]; simp [allC]) z0
        obtain ⟨fQ1, hfQ1_mem, hfQ1_inj⟩ := exists_inj_list (allA.filter (fun x => !isX x)) Q1 hAX_nd hQ1.1.1 (by rw [hAX_len, hQ1.2.1]; omega) z0
        obtain ⟨fQ2, hfQ2_mem, hfQ2_inj⟩ := exists_inj_list (allB.filter (fun x => !isY x)) Q2 hBY_nd hQ2.1.1 (by rw [hBY_len, hQ2.2.1]; omega) z0
        obtain ⟨fQ3, hfQ3_mem, hfQ3_inj⟩ := exists_inj_list allD Q3
          (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 22)) hQ3.1.1 (by simp [allD, hQ3.2.1]) z0
        let g : HVert → Fin n
          | .inA i => fQ1 (.inA i)
          | .inB i => fQ2 (.inB i)
          | .inC i => fM (.inC i)
          | .inD i => fQ3 (.inD i)
          | .inS i => if i.val < 5 then fM (.inS i) else z0
        have hg_in_mem : ∀ x, x ∉ T →
            match x with
            | HVert.inA _ => g x ∈ Q1
            | HVert.inB _ => g x ∈ Q2
            | HVert.inC _ => g x ∈ M
            | HVert.inD _ => g x ∈ Q3
            | HVert.inS i => if i.val < 5 then g x ∈ inter else g x = z0 := by
          intro x hx
          cases x with
          | inA i =>
            have hni : ¬ i.val < 3 := fun h => hx (by simp [T, allA, isX, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inl h)
            exact hfQ1_mem _ (by simp [allA, isX, hni, List.mem_filter, List.mem_map])
          | inB i =>
            have hni : ¬ i.val < 3 := fun h => hx (by simp [T, allB, isY, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inr (Or.inl h))
            exact hfQ2_mem _ (by simp [allB, isY, hni, List.mem_filter, List.mem_map])
          | inC i => exact hfM_mem _ (List.mem_append_left _ (by simp [allC]))
          | inD i => exact hfQ3_mem _ (by simp [allD])
          | inS i =>
            by_cases h5 : i.val < 5
            · simp only [g, h5, ite_true]
              exact hfM_sub _ (by simp [subU, allS, isU, h5, List.mem_filter, List.mem_map])
            · simp only [g, h5, ite_false]
        apply hfree
        apply hasCopy_of_sub_embedding G P hPnd hPlen hPuniv T hT_nd hT_len g
        · intro x hx
          have hm := hg_in_mem x hx
          cases x with
          | inA _ => exact hQ1.2.2.1 _ hm
          | inB _ => exact hQ2.2.2.1 _ hm
          | inC _ => exact hMP _ hm
          | inD _ => exact hQ3.2.2.1 _ hm
          | inS i =>
            by_cases h5 : i.val < 5
            · simp only [h5, ite_true] at hm; exact hMP _ (List.mem_filter.mp hm).1
            · simp only [h5, ite_false] at hm; exact hm ▸ hNP _ hz0N
        · intro x hx y hy hxy
          have hmx := hg_in_mem x hx; have hmy := hg_in_mem y hy
          have hS_notV : ∀ i : Fin 10, HVert.inS i ∉ T → i.val < 5 ∨ i.val = 9 := by
            intro i hni; by_cases h5 : i.val < 5; exact Or.inl h5
            by_cases h9 : i.val < 9
            · exact absurd (by simp [T, allS, isV, List.mem_append, List.mem_filter, List.mem_map]; right; right; exact ⟨by omega, h9⟩) hni
            · exact Or.inr (by omega)
          have hAx : ∀ i : Fin 28, HVert.inA i ∉ T → HVert.inA i ∈ allA.filter (fun x => !isX x) := fun i hni => by
            have h : ¬ i.val < 3 := fun h => hni (by simp [T, allA, isX, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inl h)
            simp [allA, isX, h, List.mem_filter, List.mem_map]
          have hBy : ∀ i : Fin 28, HVert.inB i ∉ T → HVert.inB i ∈ allB.filter (fun x => !isY x) := fun i hni => by
            have h : ¬ i.val < 3 := fun h => hni (by simp [T, allB, isY, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inr (Or.inl h))
            simp [allB, isY, h, List.mem_filter, List.mem_map]
          cases x with
          | inA i => cases y with
            | inA j => exact hfQ1_inj _ (hAx i hx) _ (hAx j hy) hxy
            | inB j => exact absurd (hxy ▸ hmy) (hQ12 _ hmx)
            | inC j => exact absurd (hxy.symm ▸ hmx) (hMQ1 _ hmy)
            | inD j => exact absurd (hxy ▸ hmy) (hQ13 _ hmx)
            | inS j =>
              by_cases h5 : j.val < 5
              · simp only [h5, ite_true] at hmy; exact absurd (hxy.symm ▸ hmx) (hMQ1 _ (List.mem_filter.mp hmy).1)
              · simp only [h5, ite_false] at hmy; rw [hxy, hmy] at hmx; exact absurd hmx (hNQ1 z0 hz0N)
          | inB i => cases y with
            | inA j => exact absurd (hxy.symm ▸ hmx) (hQ12 _ hmy)
            | inB j => exact hfQ2_inj _ (hBy i hx) _ (hBy j hy) hxy
            | inC j => exact absurd (hxy.symm ▸ hmx) (hMQ2 _ hmy)
            | inD j => exact absurd (hxy ▸ hmy) (hQ23 _ hmx)
            | inS j =>
              by_cases h5 : j.val < 5
              · simp only [h5, ite_true] at hmy; exact absurd (hxy.symm ▸ hmx) (hMQ2 _ (List.mem_filter.mp hmy).1)
              · simp only [h5, ite_false] at hmy; rw [hxy, hmy] at hmx; exact absurd hmx (hNQ2 z0 hz0N)
          | inC i => cases y with
            | inA j => exact absurd (hxy ▸ hmy) (hMQ1 _ hmx)
            | inB j => exact absurd (hxy ▸ hmy) (hMQ2 _ hmx)
            | inC j => exact hfM_inj _ (List.mem_append_left _ (by simp [allC])) _ (List.mem_append_left _ (by simp [allC])) hxy
            | inD j => exact absurd (hxy ▸ hmy) (hMQ3 _ hmx)
            | inS j =>
              by_cases h5 : j.val < 5
              · exact hfM_inj _ (List.mem_append_left _ (by simp [allC])) _ (List.mem_append_right _ (by simp [subU, allS, isU, h5, List.mem_filter, List.mem_map])) (by simp only [g, h5, ite_true] at hxy; exact hxy)
              · simp only [h5, ite_false] at hmy; rw [hxy, hmy] at hmx; exact absurd hmx hz0_notM
          | inD i => cases y with
            | inA j => exact absurd (hxy.symm ▸ hmx) (hQ13 _ hmy)
            | inB j => exact absurd (hxy.symm ▸ hmx) (hQ23 _ hmy)
            | inC j => exact absurd (hxy.symm ▸ hmx) (hMQ3 _ hmy)
            | inD j => exact hfQ3_inj _ (by simp [allD]) _ (by simp [allD]) hxy
            | inS j =>
              by_cases h5 : j.val < 5
              · simp only [h5, ite_true] at hmy; exact absurd (hxy.symm ▸ hmx) (hMQ3 _ (List.mem_filter.mp hmy).1)
              · simp only [h5, ite_false] at hmy; rw [hxy, hmy] at hmx; exact absurd hmx (hNQ3 z0 hz0N)
          | inS i => cases y with
            | inA j =>
              by_cases h5 : i.val < 5
              · simp only [h5, ite_true] at hmx; exact absurd (hxy ▸ hmy) (hMQ1 _ (List.mem_filter.mp hmx).1)
              · simp only [h5, ite_false] at hmx; rw [← hxy, hmx] at hmy; exact absurd hmy (hNQ1 z0 hz0N)
            | inB j =>
              by_cases h5 : i.val < 5
              · simp only [h5, ite_true] at hmx; exact absurd (hxy ▸ hmy) (hMQ2 _ (List.mem_filter.mp hmx).1)
              · simp only [h5, ite_false] at hmx; rw [← hxy, hmx] at hmy; exact absurd hmy (hNQ2 z0 hz0N)
            | inC j =>
              by_cases h5 : i.val < 5
              · exact hfM_inj _ (List.mem_append_right _ (by simp [subU, allS, isU, h5, List.mem_filter, List.mem_map])) _ (List.mem_append_left _ (by simp [allC])) (by simp only [g, h5, ite_true] at hxy; exact hxy)
              · simp only [h5, ite_false] at hmx; rw [← hxy, hmx] at hmy; exact absurd hmy hz0_notM
            | inD j =>
              by_cases h5 : i.val < 5
              · simp only [h5, ite_true] at hmx; exact absurd (hxy ▸ hmy) (hMQ3 _ (List.mem_filter.mp hmx).1)
              · simp only [h5, ite_false] at hmx; rw [← hxy, hmx] at hmy; exact absurd hmy (hNQ3 z0 hz0N)
            | inS j =>
              by_cases h5i : i.val < 5 <;> by_cases h5j : j.val < 5
              · exact hfM_inj _ (List.mem_append_right _ (by simp [subU, allS, isU, h5i, List.mem_filter, List.mem_map])) _
                  (List.mem_append_right _ (by simp [subU, allS, isU, h5j, List.mem_filter, List.mem_map]))
                  (by simp only [g, h5i, h5j, ite_true] at hxy; exact hxy)
              · simp only [h5i, ite_true] at hmx; simp only [h5j, ite_false] at hmy
                rw [hxy, hmy] at hmx; exact absurd (List.mem_filter.mp hmx).1 hz0_notM
              · simp only [h5i, ite_false] at hmx; simp only [h5j, ite_true] at hmy
                rw [← hxy, hmx] at hmy; exact absurd (List.mem_filter.mp hmy).1 hz0_notM
              · have hi9 := (hS_notV i hx).resolve_left h5i
                have hj9 := (hS_notV j hy).resolve_left h5j
                exact congrArg HVert.inS (Fin.ext (by omega))
        · intro x y hx hy hxy
          have hmx := hg_in_mem x hx; have hmy := hg_in_mem y hy
          have hS_notV : ∀ i : Fin 10, HVert.inS i ∉ T → i.val < 5 ∨ i.val = 9 := by
            intro i hni; by_cases h5 : i.val < 5; exact Or.inl h5
            by_cases h9 : i.val < 9
            · exact absurd (by simp [T, allS, isV, List.mem_append, List.mem_filter, List.mem_map]; right; right; exact ⟨by omega, h9⟩) hni
            · exact Or.inr (by omega)
          cases x with
          | inA i => cases y with
            | inA j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              have hAx := fun k (hk : HVert.inA k ∉ T) => by
                have h : ¬ k.val < 3 := fun h => hk (by simp [T, allA, isX, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inl h)
                show HVert.inA k ∈ allA.filter (fun x => !isX x)
                simp [allA, isX, h, List.mem_filter, List.mem_map]
              exact hQ1.1.2 _ hmx _ hmy (fun heq => hne (by injection (hfQ1_inj _ (hAx i hx) _ (hAx j hy) heq)))
            | inB j =>
              have ⟨hi0, _⟩ : i.val = 0 ∧ j.val = 0 := by simp only [hAdj, hAdjB, decide_eq_true_eq] at hxy; exact hxy
              exact absurd (by simp [T, allA, isX, hi0, List.mem_append, List.mem_filter, List.mem_map]) hx
            | inC j => simp [hAdj, hAdjB] at hxy
            | inD j => simp [hAdj, hAdjB] at hxy
            | inS j =>
              have hi3 : i.val < 3 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allA, isX, hi3, List.mem_append, List.mem_filter, List.mem_map]) hx
          | inB i => cases y with
            | inA j =>
              have ⟨hj0, _⟩ : j.val = 0 ∧ i.val = 0 := by simp only [hAdj, hAdjB, decide_eq_true_eq] at hxy; exact hxy
              exact absurd (by simp [T, allA, isX, hj0, List.mem_append, List.mem_filter, List.mem_map]) hy
            | inB j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              have hBy := fun k (hk : HVert.inB k ∉ T) => by
                have h : ¬ k.val < 3 := fun h => hk (by simp [T, allB, isY, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inr (Or.inl h))
                show HVert.inB k ∈ allB.filter (fun x => !isY x)
                simp [allB, isY, h, List.mem_filter, List.mem_map]
              exact hQ2.1.2 _ hmx _ hmy (fun heq => hne (by injection (hfQ2_inj _ (hBy i hx) _ (hBy j hy) heq)))
            | inC j => simp [hAdj, hAdjB] at hxy
            | inD j => simp [hAdj, hAdjB] at hxy
            | inS j =>
              have hi3 : i.val < 3 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allB, isY, hi3, List.mem_append, List.mem_filter, List.mem_map]) hx
          | inC i => cases y with
            | inA j => simp [hAdj, hAdjB] at hxy
            | inB j => simp [hAdj, hAdjB] at hxy
            | inC j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hM.2 _ hmx _ hmy (fun heq => hne (by injection (hfM_inj _ (List.mem_append_left _ (by simp [allC])) _ (List.mem_append_left _ (by simp [allC])) heq)))
            | inD j => simp [hAdj, hAdjB] at hxy
            | inS j =>
              have hj5 : j.val < 5 := by simp [hAdj, hAdjB] at hxy; exact hxy
              simp only [hj5, ite_true] at hmy
              exact hM.2 _ hmx _ (List.mem_filter.mp hmy).1 (fun heq => by
                have h := hfM_inj (.inC i) (List.mem_append_left _ (by simp [allC])) (.inS j) (List.mem_append_right _ (by simp [subU, allS, isU, hj5, List.mem_filter, List.mem_map])) (by simp only [g, hj5, ite_true] at heq; exact heq)
                cases h)
          | inD i => cases y with
            | inA j => simp [hAdj, hAdjB] at hxy
            | inB j => simp [hAdj, hAdjB] at hxy
            | inC j => simp [hAdj, hAdjB] at hxy
            | inD j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hQ3.1.2 _ hmx _ hmy (fun heq => hne (by injection (hfQ3_inj _ (by simp [allD]) _ (by simp [allD]) heq)))
            | inS j =>
              have hj : 5 ≤ j.val ∧ j.val < 9 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allS, isV, hj.1, hj.2, List.mem_append, List.mem_filter, List.mem_map]) hy
          | inS i => cases y with
            | inA j =>
              have hj3 : j.val < 3 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allA, isX, hj3, List.mem_append, List.mem_filter, List.mem_map]) hy
            | inB j =>
              have hj3 : j.val < 3 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allB, isY, hj3, List.mem_append, List.mem_filter, List.mem_map]) hy
            | inC j =>
              have hi5 : i.val < 5 := by simp [hAdj, hAdjB] at hxy; exact hxy
              simp only [hi5, ite_true] at hmx
              exact hM.2 _ (List.mem_filter.mp hmx).1 _ hmy (fun heq => by
                have := hfM_inj (.inS i) (List.mem_append_right _ (by simp [subU, allS, isU, hi5, List.mem_filter, List.mem_map])) (.inC j) (List.mem_append_left _ (by simp [allC])) (by simp only [g, hi5, ite_true] at heq; exact heq)
                cases this)
            | inD j =>
              have hi : 5 ≤ i.val ∧ i.val < 9 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allS, isV, hi.1, hi.2, List.mem_append, List.mem_filter, List.mem_map]) hx
            | inS j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              by_cases h5i : i.val < 5 <;> by_cases h5j : j.val < 5
              · simp only [h5i, ite_true] at hmx; simp only [h5j, ite_true] at hmy
                exact hM.2 _ (List.mem_filter.mp hmx).1 _ (List.mem_filter.mp hmy).1 (fun heq =>
                  hne (by injection (hfM_inj (.inS i) (List.mem_append_right _ (by simp [subU, allS, isU, h5i, List.mem_filter, List.mem_map])) (.inS j)
                    (List.mem_append_right _ (by simp [subU, allS, isU, h5j, List.mem_filter, List.mem_map])) (by simp only [g, h5i, h5j, ite_true] at heq; exact heq))))
              · simp only [h5i, ite_true] at hmx; simp only [h5j, ite_false] at hmy
                rw [hmy]
                exact hN.2 _ (of_decide_eq_true (List.mem_filter.mp hmx).2) _ hz0N (fun heq => hz0_notM (heq ▸ (List.mem_filter.mp hmx).1))
              · simp only [h5i, ite_false] at hmx; simp only [h5j, ite_true] at hmy
                rw [hmx]
                exact hN.2 _ hz0N _ (of_decide_eq_true (List.mem_filter.mp hmy).2) (fun heq => hz0_notM (heq.symm ▸ (List.mem_filter.mp hmy).1))
              · have hi9 := (hS_notV i hx).resolve_left h5i
                have hj9 := (hS_notV j hy).resolve_left h5j
                exact absurd (Fin.ext (by omega)) hne
      · -- Case 1 <= j <= 4: fix u0 = .inS 0, T = X ∪ Y ∪ (U \ {u0}).
        -- Map D ∪ V ∪ {z, u0} (size 28) -> M (u0 -> m0 ∈ inter), C (23) -> diffNM (size 28-j >= 24),
        -- A\X -> Q1, B\Y -> Q2.
        have hinter_ne : ∃ m0, m0 ∈ inter := by
          cases h : inter with
          | nil => simp [h] at hpos_j
          | cons m ms => exact ⟨m, List.mem_cons_self ..⟩
        rcases hinter_ne with ⟨m0, hm0_i⟩
        have hm0M : m0 ∈ M := (List.mem_filter.mp hm0_i).1
        have hm0N : m0 ∈ N := of_decide_eq_true (List.mem_filter.mp hm0_i).2
        let u0 : HVert := .inS ⟨0, by omega⟩
        let subU' := allS.filter (fun x => isU x && decide (x ≠ u0))
        let T := allA.filter (fun x => isX x) ++ allB.filter (fun x => isY x) ++ subU'
        have hsubU'_len : subU'.length = 4 := by
          have h : (allS.filter (fun x => isU x && decide (x ≠ HVert.inS ⟨0, Nat.zero_lt_succ 9⟩))).length = 4 := by decide
          exact h
        have hT_nd : T.Nodup := by
          have dXY : (allA.filter (fun x => isX x) ++ allB.filter (fun x => isY x)).Nodup :=
            List.nodup_append.mpr ⟨hX_nd, hY_nd, fun x hx y hy heq => by
              subst heq; simp only [allA, allB, List.mem_filter, List.mem_map] at hx hy
              rcases hx with ⟨⟨_, _, h1⟩, _⟩; rcases hy with ⟨⟨_, _, h2⟩, _⟩; rw [← h1] at h2; cases h2⟩
          exact List.nodup_append.mpr ⟨dXY, nodup_filter _ _ (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 10)),
            fun x hx y hy heq => by
              subst heq; simp only [allA, allB, allS, subU', List.mem_append, List.mem_filter, List.mem_map] at hx hy
              rcases hx with ⟨⟨_, _, h1⟩, _⟩ | ⟨⟨_, _, h1⟩, _⟩ <;> (rcases hy with ⟨⟨_, _, h2⟩, _⟩; rw [← h1] at h2; cases h2)⟩
        have hT_len : T.length = 10 := by simp [T, hX_len, hY_len, hsubU'_len]
        let DVzu := allD ++ allS.filter (fun x => !isU x || decide (x = u0))
        have hDVzu_len : DVzu.length = 28 := by
          have : (allS.filter (fun x => !isU x || decide (x = HVert.inS ⟨0, Nat.zero_lt_succ 9⟩))).length = 6 := by decide
          rw [List.length_append, this]; simp [allD]
        have hDVzu_nd : DVzu.Nodup := List.nodup_append.mpr
          ⟨fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 22),
           nodup_filter _ _ (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 10)),
           fun x hx y hy heq => by
             subst heq; simp only [allD, allS, List.mem_filter, List.mem_map] at hx hy
             rcases hx with ⟨_, _, h1⟩; rcases hy with ⟨⟨_, _, h2⟩, _⟩; rw [← h1] at h2; cases h2⟩
        obtain ⟨fM, hfM_mem, hfM_sub, hfM_inj⟩ :=
          exists_inj_list_with_sub DVzu [u0] M [m0] hDVzu_nd (by simp) hM.1 (by simp)
            (fun x hx => by simp at hx; subst hx; exact List.mem_append_right _ (by simp [allS, u0, isU, List.mem_filter, List.mem_map]))
            (fun y hy => by simp at hy; subst hy; exact hm0M)
            (by simp) (by rw [hDVzu_len, hMlen]; exact Nat.le_refl 28) m0
        have hfM_u0 : fM u0 = m0 := by have := hfM_sub u0 (by simp); simp at this; exact this
        obtain ⟨fN, hfN_mem, hfN_inj⟩ :=
          exists_inj_list allC diffNM (fcard_map_injective _ _ (fun _ _ _ _ h => by cases h; rfl) (nodup_finRange 23)) hdiffNM_nd (by simp [allC]; omega) m0
        obtain ⟨fQ1, hfQ1_mem, hfQ1_inj⟩ := exists_inj_list (allA.filter (fun x => !isX x)) Q1 hAX_nd hQ1.1.1 (by rw [hAX_len, hQ1.2.1]; omega) m0
        obtain ⟨fQ2, hfQ2_mem, hfQ2_inj⟩ := exists_inj_list (allB.filter (fun x => !isY x)) Q2 hBY_nd hQ2.1.1 (by rw [hBY_len, hQ2.2.1]; omega) m0
        let g : HVert → Fin n
          | .inA i => fQ1 (.inA i)
          | .inB i => fQ2 (.inB i)
          | .inC i => fN (.inC i)
          | .inD i => fM (.inD i)
          | .inS i => fM (.inS i)
        have hS_in_DVzu : ∀ i : Fin 10, HVert.inS i ∉ T → HVert.inS i ∈ DVzu := fun i hni => by
          apply List.mem_append_right
          by_cases h5 : i.val < 5
          · by_cases h0 : i.val = 0
            · have : HVert.inS i = u0 := congrArg HVert.inS (Fin.ext h0)
              rw [this]; simp [allS, u0, isU, List.mem_filter, List.mem_map]
            · exact absurd (by simp [T, subU', allS, u0, isU, h5, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inr (Or.inr (fun he => h0 (congrArg Fin.val he)))) hni
          · simp [allS, isU, h5, List.mem_filter, List.mem_map]
        have hAx : ∀ i : Fin 28, HVert.inA i ∉ T → HVert.inA i ∈ allA.filter (fun x => !isX x) := fun i hni => by
          have h : ¬ i.val < 3 := fun h => hni (by simp [T, allA, isX, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inl h)
          simp [allA, isX, h, List.mem_filter, List.mem_map]
        have hBy : ∀ i : Fin 28, HVert.inB i ∉ T → HVert.inB i ∈ allB.filter (fun x => !isY x) := fun i hni => by
          have h : ¬ i.val < 3 := fun h => hni (by simp [T, allB, isY, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inr (Or.inl h))
          simp [allB, isY, h, List.mem_filter, List.mem_map]
        apply hfree
        apply hasCopy_of_sub_embedding G P hPnd hPlen hPuniv T hT_nd hT_len g
        · intro x hx
          cases x with
          | inA i => exact hQ1.2.2.1 _ (hfQ1_mem _ (hAx i hx))
          | inB i => exact hQ2.2.2.1 _ (hfQ2_mem _ (hBy i hx))
          | inC i => exact hNP _ (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).1
          | inD i => exact hMP _ (hfM_mem _ (List.mem_append_left _ (by simp [allD])))
          | inS i => exact hMP _ (hfM_mem _ (hS_in_DVzu i hx))
        · intro x hx y hy hxy
          cases x with
          | inA i => cases y with
            | inA j => exact hfQ1_inj _ (hAx i hx) _ (hAx j hy) hxy
            | inB j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfQ1_mem _ (hAx i hx)) (fun hm => hQ12 _ hm (hfQ2_mem _ (hBy j hy)))
            | inC j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfQ1_mem _ (hAx i hx)) (fun hm => hNQ1 _ (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).1 hm)
            | inD j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfQ1_mem _ (hAx i hx)) (fun hm => hMQ1 _ (hfM_mem _ (List.mem_append_left _ (by simp [allD]))) hm)
            | inS j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfQ1_mem _ (hAx i hx)) (fun hm => hMQ1 _ (hfM_mem _ (hS_in_DVzu j hy)) hm)
          | inB i => cases y with
            | inA j => simp only [g] at hxy; exact absurd (hxy ▸ hfQ1_mem _ (hAx j hy)) (fun hm => hQ12 _ hm (hfQ2_mem _ (hBy i hx)))
            | inB j => exact hfQ2_inj _ (hBy i hx) _ (hBy j hy) hxy
            | inC j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfQ2_mem _ (hBy i hx)) (fun hm => hNQ2 _ (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).1 hm)
            | inD j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfQ2_mem _ (hBy i hx)) (fun hm => hMQ2 _ (hfM_mem _ (List.mem_append_left _ (by simp [allD]))) hm)
            | inS j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfQ2_mem _ (hBy i hx)) (fun hm => hMQ2 _ (hfM_mem _ (hS_in_DVzu j hy)) hm)
          | inC i => cases y with
            | inA j => simp only [g] at hxy; exact absurd (hxy ▸ hfQ1_mem _ (hAx j hy)) (fun hm => hNQ1 _ (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).1 hm)
            | inB j => simp only [g] at hxy; exact absurd (hxy ▸ hfQ2_mem _ (hBy j hy)) (fun hm => hNQ2 _ (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).1 hm)
            | inC j => exact hfN_inj _ (by simp [allC]) _ (by simp [allC]) hxy
            | inD j => simp only [g] at hxy; exact absurd (hxy ▸ hfM_mem _ (List.mem_append_left _ (by simp [allD]))) (of_decide_eq_true (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).2)
            | inS j => simp only [g] at hxy; exact absurd (hxy ▸ hfM_mem _ (hS_in_DVzu j hy)) (of_decide_eq_true (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).2)
          | inD i => cases y with
            | inA j => simp only [g] at hxy; exact absurd (hxy ▸ hfQ1_mem _ (hAx j hy)) (fun hm => hMQ1 _ (hfM_mem _ (List.mem_append_left _ (by simp [allD]))) hm)
            | inB j => simp only [g] at hxy; exact absurd (hxy ▸ hfQ2_mem _ (hBy j hy)) (fun hm => hMQ2 _ (hfM_mem _ (List.mem_append_left _ (by simp [allD]))) hm)
            | inC j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfM_mem _ (List.mem_append_left _ (by simp [allD]))) (of_decide_eq_true (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).2)
            | inD j => exact hfM_inj _ (List.mem_append_left _ (by simp [allD])) _ (List.mem_append_left _ (by simp [allD])) hxy
            | inS j => exact hfM_inj _ (List.mem_append_left _ (by simp [allD])) _ (hS_in_DVzu j hy) hxy
          | inS i => cases y with
            | inA j => simp only [g] at hxy; exact absurd (hxy ▸ hfQ1_mem _ (hAx j hy)) (fun hm => hMQ1 _ (hfM_mem _ (hS_in_DVzu i hx)) hm)
            | inB j => simp only [g] at hxy; exact absurd (hxy ▸ hfQ2_mem _ (hBy j hy)) (fun hm => hMQ2 _ (hfM_mem _ (hS_in_DVzu i hx)) hm)
            | inC j => simp only [g] at hxy; exact absurd (hxy.symm ▸ hfM_mem _ (hS_in_DVzu i hx)) (of_decide_eq_true (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).2)
            | inD j => exact hfM_inj _ (hS_in_DVzu i hx) _ (List.mem_append_left _ (by simp [allD])) hxy
            | inS j => exact hfM_inj _ (hS_in_DVzu i hx) _ (hS_in_DVzu j hy) hxy
        · intro x y hx hy hxy
          cases x with
          | inA i => cases y with
            | inA j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hQ1.1.2 _ (hfQ1_mem _ (hAx i hx)) _ (hfQ1_mem _ (hAx j hy))
                (fun heq => hne (by injection (hfQ1_inj _ (hAx i hx) _ (hAx j hy) heq)))
            | inB j =>
              have ⟨hi0, _⟩ : i.val = 0 ∧ j.val = 0 := by simp only [hAdj, hAdjB, decide_eq_true_eq] at hxy; exact hxy
              exact absurd (by simp [T, allA, isX, hi0, List.mem_append, List.mem_filter, List.mem_map]) hx
            | inC j => simp [hAdj, hAdjB] at hxy
            | inD j => simp [hAdj, hAdjB] at hxy
            | inS j =>
              have hi3 : i.val < 3 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allA, isX, hi3, List.mem_append, List.mem_filter, List.mem_map]) hx
          | inB i => cases y with
            | inA j =>
              have ⟨hj0, _⟩ : j.val = 0 ∧ i.val = 0 := by simp only [hAdj, hAdjB, decide_eq_true_eq] at hxy; exact hxy
              exact absurd (by simp [T, allA, isX, hj0, List.mem_append, List.mem_filter, List.mem_map]) hy
            | inB j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hQ2.1.2 _ (hfQ2_mem _ (hBy i hx)) _ (hfQ2_mem _ (hBy j hy))
                (fun heq => hne (by injection (hfQ2_inj _ (hBy i hx) _ (hBy j hy) heq)))
            | inC j => simp [hAdj, hAdjB] at hxy
            | inD j => simp [hAdj, hAdjB] at hxy
            | inS j =>
              have hi3 : i.val < 3 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allB, isY, hi3, List.mem_append, List.mem_filter, List.mem_map]) hx
          | inC i => cases y with
            | inA j => simp [hAdj, hAdjB] at hxy
            | inB j => simp [hAdj, hAdjB] at hxy
            | inC j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hN.2 _ (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).1 _ (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).1
                (fun heq => hne (by injection (hfN_inj _ (by simp [allC]) _ (by simp [allC]) heq)))
            | inD j => simp [hAdj, hAdjB] at hxy
            | inS j =>
              have hj5 : j.val < 5 := by simp [hAdj, hAdjB] at hxy; exact hxy
              have hj0 : j.val = 0 := by
                by_cases h0 : j.val = 0; exact h0
                exact absurd (by simp [T, subU', allS, u0, isU, hj5, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inr (Or.inr (fun he => h0 (congrArg Fin.val he)))) hy
              have hju0 : HVert.inS j = u0 := congrArg HVert.inS (Fin.ext hj0)
              have hfg : fM (.inS j) = m0 := by rw [hju0]; exact hfM_u0
              simp only [g, hfg]
              exact hN.2 _ (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).1 _ hm0N (fun heq =>
                of_decide_eq_true (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).2 (heq ▸ hm0M))
          | inD i => cases y with
            | inA j => simp [hAdj, hAdjB] at hxy
            | inB j => simp [hAdj, hAdjB] at hxy
            | inC j => simp [hAdj, hAdjB] at hxy
            | inD j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hM.2 _ (hfM_mem _ (List.mem_append_left _ (by simp [allD]))) _ (hfM_mem _ (List.mem_append_left _ (by simp [allD])))
                (fun heq => hne (by injection (hfM_inj _ (List.mem_append_left _ (by simp [allD])) _ (List.mem_append_left _ (by simp [allD])) heq)))
            | inS j =>
              have hne : HVert.inD i ≠ HVert.inS j := by intro h; cases h
              exact hM.2 _ (hfM_mem _ (List.mem_append_left _ (by simp [allD]))) _ (hfM_mem _ (hS_in_DVzu j hy))
                (fun heq => hne (hfM_inj _ (List.mem_append_left _ (by simp [allD])) _ (hS_in_DVzu j hy) heq))
          | inS i => cases y with
            | inA j =>
              have hj3 : j.val < 3 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allA, isX, hj3, List.mem_append, List.mem_filter, List.mem_map]) hy
            | inB j =>
              have hj3 : j.val < 3 := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact absurd (by simp [T, allB, isY, hj3, List.mem_append, List.mem_filter, List.mem_map]) hy
            | inC j =>
              have hi5 : i.val < 5 := by simp [hAdj, hAdjB] at hxy; exact hxy
              have hi0 : i.val = 0 := by
                by_cases h0 : i.val = 0; exact h0
                exact absurd (by simp [T, subU', allS, u0, isU, hi5, List.mem_append, List.mem_filter, List.mem_map]; exact Or.inr (Or.inr (fun he => h0 (congrArg Fin.val he)))) hx
              have hiu0 : HVert.inS i = u0 := congrArg HVert.inS (Fin.ext hi0)
              have hfg : fM (.inS i) = m0 := by rw [hiu0]; exact hfM_u0
              simp only [g, hfg]
              exact hN.2 _ hm0N _ (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).1 (fun heq =>
                of_decide_eq_true (List.mem_filter.mp (hfN_mem _ (by simp [allC]))).2 (heq.symm ▸ hm0M))
            | inD j =>
              have hne : HVert.inS i ≠ HVert.inD j := by intro h; cases h
              exact hM.2 _ (hfM_mem _ (hS_in_DVzu i hx)) _ (hfM_mem _ (List.mem_append_left _ (by simp [allD])))
                (fun heq => hne (hfM_inj _ (hS_in_DVzu i hx) _ (List.mem_append_left _ (by simp [allD])) heq))
            | inS j =>
              have hne : i ≠ j := by simp [hAdj, hAdjB] at hxy; exact hxy
              exact hM.2 _ (hfM_mem _ (hS_in_DVzu i hx)) _ (hfM_mem _ (hS_in_DVzu j hy))
                (fun heq => hne (by injection (hfM_inj _ (hS_in_DVzu i hx) _ (hS_in_DVzu j hy) heq)))
  exact ⟨fun m hm hn => hmain ⟨m, hm, m, hn, Or.inl rfl⟩,
         fun m hm k hk hadj => hmain ⟨m, hm, k, hk, Or.inr hadj⟩⟩


/-! ## Section 9: Complete Section 3 Proof (`lem_types`, `lem_II`, `lem_I`, Gap Bound, Non-Convergence) -/

/-- Exact equality in `lem_weight` + `saturated_pair_eq` for a tight vertex `v ∈ R`. -/
theorem tight_pair_eq {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (hfree : IsHFree G) (u v : Fin n) (huv : u ≠ v) (hnadj : ¬ G.adj u v)
    (hmin : gDeg G u ≤ gDeg G v)
    (htight : gDeg G v + gCodeg G u v = 47)
    (f : HVert → Fin n) (hinj : ∀ x y, f x = f y → x = y)
    (hadj : ∀ x y, hAdj x y → (G.addEdge u v huv).adj (f x) (f y)) :
    ∃ i j : HVert, hAdj i j ∧ f i = u ∧ f j = v ∧
      isWt48Edge i j ∧
      max (hDeg i) (hDeg j) = gDeg G v + 1 ∧
      hCodeg i j = gCodeg G u v := by
  obtain ⟨i, j, hij, hfi, hfj, hm, hc, h48, hle⟩ :=
    saturated_pair_eq G hfree u v huv hnadj f hinj hadj
  have hmax_uv : max (gDeg G u) (gDeg G v) = gDeg G v := by omega
  have hw48 : hWeight i j = 48 := by omega
  have hwt := (lem_weight i j hij).2.2.2.mp hw48
  refine ⟨i, j, hij, hfi, hfj, hwt, ?_, ?_⟩ <;> (unfold hWeight at hw48; omega)

/-- Clique induction helper: if `f` embeds `H` into `G + uv`, and `K` is a clique in `H` not
    containing both `i` and `j`, then `f(K)` is a clique in `G`. -/
theorem image_clique_in_G {n : Nat} (G : SGraph n) (u v : Fin n) (huv : u ≠ v)
    (f : HVert → Fin n) (hinj : ∀ x y, f x = f y → x = y)
    (hadj : ∀ x y, hAdj x y → (G.addEdge u v huv).adj (f x) (f y))
    (x y : HVert) (hxy : hAdj x y)
    (hnot1 : ¬ (f x = u ∧ f y = v)) (hnot2 : ¬ (f x = v ∧ f y = u)) :
    G.adj (f x) (f y) := by
  rcases hadj x y hxy with h | h1 | h2
  · exact h
  · exact absurd h1 hnot1
  · exact absurd h2 hnot2

/-- Image of a subset of `H` of size `k` contained in a vertex set `S` of size `k` exhausts `S`. -/
theorem image_exhausts_fin {n : Nat} (f : HVert → Fin n)
    (hinj : ∀ x y, f x = f y → x = y)
    (p : HVert → Prop) [DecidablePred p]
    (q : Fin n → Prop) [DecidablePred q]
    (hsub : ∀ x, p x → q (f x))
    (heq : fcard allHVerts p = fcard (List.finRange n) q) :
    ∀ w : Fin n, q w → ∃ x : HVert, p x ∧ f x = w := by
  intro w hw
  by_cases hex : ∃ x : HVert, p x ∧ f x = w
  · exact hex
  · exfalso
    have hsub' : ∀ x, p x → q (f x) ∧ f x ≠ w := fun x hx =>
      ⟨hsub x hx, fun he => hex ⟨x, hx, he⟩⟩
    have hle := fcard_image_le_fin f hinj p (fun y => q y ∧ y ≠ w) hsub'
    have hdisj : ∀ y ∈ List.finRange n, ¬ ((q y ∧ y ≠ w) ∧ y = w) :=
      fun _ _ ⟨⟨_, hne⟩, he⟩ => hne he
    have hu := fcard_disjoint_union (List.finRange n) (fun y => q y ∧ y ≠ w) (fun y => y = w) hdisj
    have hce : fcard (List.finRange n) (fun y => (q y ∧ y ≠ w) ∨ y = w) = fcard (List.finRange n) q :=
      fcard_congr (fun y _ => by
        constructor
        · rintro (⟨h1, _⟩ | rfl); exact h1; exact hw
        · intro h1; by_cases hy : y = w; exact Or.inr hy; exact Or.inl ⟨h1, hy⟩)
    rw [hce, fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n w)] at hu
    omega

/-- Exact type classification of a tight vertex `v ∈ R`. -/
def IsTypeI {n : Nat} (G : SGraph n) [DecidableRel G.adj] (u v : Fin n) : Prop :=
  gDeg G u = 37 ∧ gDeg G v = 37 ∧ gCodeg G u v = 10

def IsTypeII {n : Nat} (G : SGraph n) [DecidableRel G.adj] (u v : Fin n) : Prop :=
  gDeg G v = 36 ∧ gCodeg G u v = 11

/-- Helper: `isX` / `isY` / `isS` / `isA` / `isB` cardinalities. -/
theorem fcard_isS : fcard allHVerts (fun w => isS w = true) = 10 := by
  rw [fcard_allHVerts]
  simp only [isS, Bool.false_eq_true, fcard_fin_true, fcard_fin_false]

theorem fcard_isA_ne_a0 : fcard allHVerts (fun w => isA w = true ∧ w ≠ vA0) = 27 := by
  rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun i => isA (.inA i) = true ∧ HVert.inA i ≠ vA0) = 27 := by
    have := fcard_congr (l := List.finRange 28) (p := fun i => isA (.inA i) = true ∧ HVert.inA i ≠ vA0)
      (q := fun i => i ≠ ⟨0, by omega⟩) (fun i _ => by
        simp [isA, vA0])
    rw [this, fcard_fin_ne]
  have hB : fcard (List.finRange 28) (fun i => isA (.inB i) = true ∧ HVert.inB i ≠ vA0) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isA] at h)
  have hC : fcard (List.finRange 23) (fun i => isA (.inC i) = true ∧ HVert.inC i ≠ vA0) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isA] at h)
  have hD : fcard (List.finRange 22) (fun i => isA (.inD i) = true ∧ HVert.inD i ≠ vA0) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isA] at h)
  have hS : fcard (List.finRange 10) (fun i => isA (.inS i) = true ∧ HVert.inS i ≠ vA0) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isA] at h)
  omega

theorem fcard_isB_ne_b0 : fcard allHVerts (fun w => isB w = true ∧ w ≠ vB0) = 27 := by
  rw [fcard_allHVerts]
  have hB : fcard (List.finRange 28) (fun i => isB (.inB i) = true ∧ HVert.inB i ≠ vB0) = 27 := by
    have := fcard_congr (l := List.finRange 28) (p := fun i => isB (.inB i) = true ∧ HVert.inB i ≠ vB0)
      (q := fun i => i ≠ ⟨0, by omega⟩) (fun i _ => by simp [isB, vB0])
    rw [this, fcard_fin_ne]
  have hA : fcard (List.finRange 28) (fun i => isB (.inA i) = true ∧ HVert.inA i ≠ vB0) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isB] at h)
  have hC : fcard (List.finRange 23) (fun i => isB (.inC i) = true ∧ HVert.inC i ≠ vB0) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isB] at h)
  have hD : fcard (List.finRange 22) (fun i => isB (.inD i) = true ∧ HVert.inD i ≠ vB0) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isB] at h)
  have hS : fcard (List.finRange 10) (fun i => isB (.inS i) = true ∧ HVert.inS i ≠ vB0) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isB] at h)
  omega

/-- Helper: Lemma 3.2 (`lem_types`): for any tight vertex `v`, either Type (I) or Type (II),
    and in Type (I), `N(v) ∩ W` is a `K_10` and `N(v) ∩ R` is a `K_27` in `G`. -/
theorem lem_types_one {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (hfree : IsHFree G) (u v : Fin n) (huv : u ≠ v) (hnadj : ¬ G.adj u v)
    (hmin : ∀ w : Fin n, gDeg G u ≤ gDeg G w)
    (htight : gDeg G v + gCodeg G u v = 47)
    (f : HVert → Fin n) (hinj : ∀ x y, f x = f y → x = y)
    (hadj : ∀ x y, hAdj x y → (G.addEdge u v huv).adj (f x) (f y)) :
    IsTypeI G u v ∨ IsTypeII G u v := by
  obtain ⟨i, j, hij, hfi, hfj, hwt, hmax, hc⟩ :=
    tight_pair_eq G hfree u v huv hnadj (hmin v) htight f hinj hadj
  have hmax38_or_37 :
      (max (hDeg i) (hDeg j) = 38 ∧ hCodeg i j = 10) ∨
      (max (hDeg i) (hDeg j) = 37 ∧ hCodeg i j = 11) := by
    rcases hwt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, ht, hna, hnb⟩ | ⟨hs, ht, hna, hnb⟩
    · left; rw [hCodeg_A0B0]; unfold vA0 vB0; rw [hDeg_A, hDeg_B]; simp
    · left; rw [hCodeg_symm, hCodeg_A0B0]; unfold vA0 vB0; rw [hDeg_A, hDeg_B]; simp
    · right
      cases i with
      | inS si =>
        have hnot5 : ¬ si.val < 5 := by
          simp only [isV, isZ, decide_eq_true_eq, Bool.or_eq_true] at hs
          rcases hs with ⟨h1, _⟩ | h1 <;> omega
        have hdS := hDeg_S si; simp only [hnot5, ite_false] at hdS
        cases j with
        | inA tj =>
          have ht3 : tj.val < 3 := by simp [isX, isY] at ht; exact ht
          have ht0 : tj.val ≠ 0 := fun h => hna (congrArg HVert.inA (Fin.ext h))
          have hdA := hDeg_A tj; simp only [ht0, ite_false, ht3, ite_true] at hdA
          have hco := hCodeg_AS tj si ht3; simp only [ht0, ite_false] at hco
          rw [hCodeg_symm, hco, hdA]; split at hdS <;> omega
        | inB tj =>
          have ht3 : tj.val < 3 := by simp [isX, isY] at ht; exact ht
          have ht0 : tj.val ≠ 0 := fun h => hnb (congrArg HVert.inB (Fin.ext h))
          have hdB := hDeg_B tj; simp only [ht0, ite_false, ht3, ite_true] at hdB
          have hco := hCodeg_BS tj si ht3; simp only [ht0, ite_false] at hco
          rw [hCodeg_symm, hco, hdB]; split at hdS <;> omega
        | _ => simp [isX, isY] at ht
      | _ => simp [isV, isZ] at hs
    · right
      cases j with
      | inS sj =>
        have hnot5 : ¬ sj.val < 5 := by
          simp only [isV, isZ, decide_eq_true_eq, Bool.or_eq_true] at hs
          rcases hs with ⟨h1, _⟩ | h1 <;> omega
        have hdS := hDeg_S sj; simp only [hnot5, ite_false] at hdS
        cases i with
        | inA ti =>
          have ht3 : ti.val < 3 := by simp [isX, isY] at ht; exact ht
          have ht0 : ti.val ≠ 0 := fun h => hna (congrArg HVert.inA (Fin.ext h))
          have hdA := hDeg_A ti; simp only [ht0, ite_false, ht3, ite_true] at hdA
          have hco := hCodeg_AS ti sj ht3; simp only [ht0, ite_false] at hco
          rw [hco, hdA]; split at hdS <;> omega
        | inB ti =>
          have ht3 : ti.val < 3 := by simp [isX, isY] at ht; exact ht
          have ht0 : ti.val ≠ 0 := fun h => hnb (congrArg HVert.inB (Fin.ext h))
          have hdB := hDeg_B ti; simp only [ht0, ite_false, ht3, ite_true] at hdB
          have hco := hCodeg_BS ti sj ht3; simp only [ht0, ite_false] at hco
          rw [hco, hdB]; split at hdS <;> omega
        | _ => simp [isX, isY] at ht
      | _ => simp [isV, isZ] at hs
  rcases hmax38_or_37 with ⟨h38, h10⟩ | ⟨h37, h11⟩
  · left
    have hdu : 38 ≤ gDeg G u + 1 := by
      rcases hwt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, ht, hna, hnb⟩ | ⟨hs, ht, hna, hnb⟩
      · have := embedding_deg_le (G.addEdge u v huv) f hinj hadj vA0
        rw [hfi, addEdge_deg_left G u v huv hnadj] at this
        have hdA : hDeg vA0 = 38 := by unfold vA0; rw [hDeg_A]; simp
        omega
      · have := embedding_deg_le (G.addEdge u v huv) f hinj hadj vB0
        rw [hfi, addEdge_deg_left G u v huv hnadj] at this
        have hdB : hDeg vB0 = 38 := by unfold vB0; rw [hDeg_B]; simp
        omega
      · exfalso
        cases i with
        | inS si =>
          have hnot5 : ¬ si.val < 5 := by
            simp only [isV, isZ, decide_eq_true_eq, Bool.or_eq_true] at hs
            rcases hs with ⟨h1, _⟩ | h1 <;> omega
          have hdS := hDeg_S si; simp only [hnot5, ite_false] at hdS
          cases j with
          | inA tj =>
            have ht3 : tj.val < 3 := by simp [isX, isY] at ht; exact ht
            have ht0 : tj.val ≠ 0 := fun h => hna (congrArg HVert.inA (Fin.ext h))
            have hdA := hDeg_A tj; simp only [ht0, ite_false, ht3, ite_true] at hdA
            split at hdS <;> omega
          | inB tj =>
            have ht3 : tj.val < 3 := by simp [isX, isY] at ht; exact ht
            have ht0 : tj.val ≠ 0 := fun h => hnb (congrArg HVert.inB (Fin.ext h))
            have hdB := hDeg_B tj; simp only [ht0, ite_false, ht3, ite_true] at hdB
            split at hdS <;> omega
          | _ => simp [isX, isY] at ht
        | _ => simp [isV, isZ] at hs
      · exfalso
        cases j with
        | inS sj =>
          have hnot5 : ¬ sj.val < 5 := by
            simp only [isV, isZ, decide_eq_true_eq, Bool.or_eq_true] at hs
            rcases hs with ⟨h1, _⟩ | h1 <;> omega
          have hdS := hDeg_S sj; simp only [hnot5, ite_false] at hdS
          cases i with
          | inA ti =>
            have ht3 : ti.val < 3 := by simp [isX, isY] at ht; exact ht
            have ht0 : ti.val ≠ 0 := fun h => hna (congrArg HVert.inA (Fin.ext h))
            have hdA := hDeg_A ti; simp only [ht0, ite_false, ht3, ite_true] at hdA
            split at hdS <;> omega
          | inB ti =>
            have ht3 : ti.val < 3 := by simp [isX, isY] at ht; exact ht
            have ht0 : ti.val ≠ 0 := fun h => hnb (congrArg HVert.inB (Fin.ext h))
            have hdB := hDeg_B ti; simp only [ht0, ite_false, ht3, ite_true] at hdB
            split at hdS <;> omega
          | _ => simp [isX, isY] at ht
        | _ => simp [isV, isZ] at hs
    have hmin_v := hmin v
    exact ⟨by omega, by omega, by omega⟩
  · right
    exact ⟨by omega, by omega⟩

/-- Mutual exclusion of Type (I) and Type (II) across all tight vertices:
    Type (I) forces `gDeg G u = 37`, while Type (II) produces a vertex of degree `36`. -/
theorem lem_types_exclusive {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (u v1 v2 : Fin n) (hmin : ∀ w : Fin n, gDeg G u ≤ gDeg G w)
    (h1 : IsTypeI G u v1) (h2 : IsTypeII G u v2) : False := by
  have hm := hmin v2
  have := h1.1; have := h2.1
  omega

/-- Helper: in a `H`-free graph with minimum degree `d`, for any tight vertex `v` of Type (I),
    `N(v) ∩ W` induces a `K_10` and `N(v) ∩ R` induces a `K_27` in `G`. -/
theorem typeI_neighborhood_cliques {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (hfree : IsHFree G) (u v : Fin n) (huv : u ≠ v) (hnadj : ¬ G.adj u v)
    (hmin : ∀ w : Fin n, gDeg G u ≤ gDeg G w)
    (htypeI : IsTypeI G u v)
    (f : HVert → Fin n) (hinj : ∀ x y, f x = f y → x = y)
    (hadj : ∀ x y, hAdj x y → (G.addEdge u v huv).adj (f x) (f y)) :
    let W := fun x => x = u ∨ G.adj u x
    (∀ x y, (W x ∧ G.adj v x) → (W y ∧ G.adj v y) → x ≠ y → G.adj x y) ∧
    (∀ x y, (¬ W x ∧ G.adj v x) → (¬ W y ∧ G.adj v y) → x ≠ y → G.adj x y) := by
  have htight : gDeg G v + gCodeg G u v = 47 := by have := htypeI.2.1; have := htypeI.2.2; omega
  obtain ⟨i, j, hij, hfi, hfj, hwt, hmax, hc⟩ :=
    tight_pair_eq G hfree u v huv hnadj (hmin v) htight f hinj hadj
  -- Must be {i, j} = {vA0, vB0} because codegree is 10.
  have h10 : hCodeg i j = 10 := by rw [hc, htypeI.2.2]
  have hab : (i = vA0 ∧ j = vB0) ∨ (i = vB0 ∧ j = vA0) := (lem_weight i j hij).2.1.mp h10
  have hS_sub : ∀ s : HVert, isS s = true → G.adj u (f s) ∧ G.adj v (f s) := by
    intro s hs
    have hsu : hAdj i s := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, hAdj, hAdjB, vA0, vB0] at hs ⊢)
    have hsv : hAdj j s := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, hAdj, hAdjB, vA0, vB0] at hs ⊢)
    have hne_u : f s ≠ u := fun he => by
      have := hinj s i (he.trans hfi.symm)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, vA0, vB0] at hs this)
    have hne_v : f s ≠ v := fun he => by
      have := hinj s j (he.trans hfj.symm)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, vA0, vB0] at hs this)
    refine ⟨?_, ?_⟩
    · rw [← hfi]
      exact image_clique_in_G G u v huv f hinj hadj i s hsu
        (fun ⟨_, h2⟩ => hne_v h2) (fun ⟨h1, _⟩ => huv (hfi ▸ h1))
    · rw [← hfj]
      exact image_clique_in_G G u v huv f hinj hadj j s hsv
        (fun ⟨h1, _⟩ => huv.symm (hfj ▸ h1)) (fun ⟨_, h2⟩ => hne_u h2)
  -- f(S) exhausts N_G(u) ∩ N_G(v) (both size 10).
  have hS_exh : ∀ w : Fin n, (G.adj u w ∧ G.adj v w) → ∃ s : HVert, isS s = true ∧ f s = w :=
    image_exhausts_fin f hinj (fun s => isS s = true) (fun w => G.adj u w ∧ G.adj v w) hS_sub
      (by rw [fcard_isS]; exact htypeI.2.2.symm)
  -- Helper: S is a clique in G.
  have hS_clique : ∀ x y, (G.adj u x ∧ G.adj v x) → (G.adj u y ∧ G.adj v y) → x ≠ y → G.adj x y := by
    intro x y hx hy hne
    obtain ⟨sx, hsx, hfx⟩ := hS_exh x hx
    obtain ⟨sy, hsy, hfy⟩ := hS_exh y hy
    have hns : sx ≠ sy := fun he => hne (by rw [← hfx, ← hfy, he])
    have hadj_s : hAdj sx sy := by cases sx <;> cases sy <;> simp [isS, hAdj, hAdjB] at hsx hsy hns ⊢; exact hns
    have hne_xu : x ≠ u := fun h => G.loopless u (h ▸ hx.1)
    have hne_xv : x ≠ v := fun h => G.loopless v (h ▸ hx.2)
    have hne_yu : y ≠ u := fun h => G.loopless u (h ▸ hy.1)
    have hne_yv : y ≠ v := fun h => G.loopless v (h ▸ hy.2)
    rw [← hfx, ← hfy]
    exact image_clique_in_G G u v huv f hinj hadj sx sy hadj_s
      (fun ⟨h1, _⟩ => hne_xu (hfx ▸ h1)) (fun ⟨h1, _⟩ => hne_xv (hfx ▸ h1))
  -- Helper: f(W) = f(N(u) ∩ N(v)) because u is not adjacent to v.
  have hW_eq : ∀ x, ((x = u ∨ G.adj u x) ∧ G.adj v x) ↔ (G.adj u x ∧ G.adj v x) := fun x => by
    constructor
    · rintro ⟨rfl | h1, h2⟩
      · exact absurd (G.symm v x h2) hnadj
      · exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
  refine ⟨fun x y hx hy hne => hS_clique x y ((hW_eq x).mp hx) ((hW_eq y).mp hy) hne, ?_⟩
  -- For N(v) ∩ R (size 27), use the clique B \ {b0} (if j = vB0) or A \ {a0} (if j = vA0).
  have hR_card : fcard (List.finRange n) (fun x => ¬ (x = u ∨ G.adj u x) ∧ G.adj v x) = 27 := by
    have hdisj : ∀ x ∈ List.finRange n,
        ¬ (((x = u ∨ G.adj u x) ∧ G.adj v x) ∧ (¬ (x = u ∨ G.adj u x) ∧ G.adj v x)) :=
      fun _ _ ⟨⟨h1, _⟩, h2, _⟩ => h2 h1
    have hu := fcard_disjoint_union (List.finRange n)
      (fun x => (x = u ∨ G.adj u x) ∧ G.adj v x) (fun x => ¬ (x = u ∨ G.adj u x) ∧ G.adj v x) hdisj
    have hce : fcard (List.finRange n)
        (fun x => ((x = u ∨ G.adj u x) ∧ G.adj v x) ∨ (¬ (x = u ∨ G.adj u x) ∧ G.adj v x)) = gDeg G v :=
      fcard_congr (fun x _ => by
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; by_cases hw : x = u ∨ G.adj u x; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩)
    have hwc : fcard (List.finRange n) (fun x => (x = u ∨ G.adj u x) ∧ G.adj v x) = 10 := by
      rw [fcard_congr (fun x _ => hW_eq x)]; exact htypeI.2.2
    rw [hce, hwc, htypeI.2.1] at hu; omega
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- j = vB0, i = vA0: B \ {b0} embeds into N(v) ∩ R.
    have hB_sub : ∀ x : HVert, (isB x = true ∧ x ≠ vB0) → ¬ (f x = u ∨ G.adj u (f x)) ∧ G.adj v (f x) := by
      intro x ⟨hxB, hxne⟩
      have hadj_bx : hAdj vB0 x := by cases x <;> simp [isB, vB0, hAdj, hAdjB] at hxB hxne ⊢; exact fun h => hxne (by rw [← h])
      have hne_xu : f x ≠ u := fun he => by
        have := hinj x vA0 (he.trans hfi.symm)
        cases x <;> simp [isB, vA0] at hxB this
      have hne_xv : f x ≠ v := fun he => hxne (hinj x vB0 (he.trans hfj.symm))
      have hvx : G.adj v (f x) := by
        rw [← hfj]
        exact image_clique_in_G G u v huv f hinj hadj vB0 x hadj_bx
          (fun ⟨h1, _⟩ => huv.symm (hfj ▸ h1)) (fun ⟨_, h2⟩ => hne_xu h2)
      have hnotu : ¬ G.adj u (f x) := fun hu => by
        obtain ⟨s, hs, hfs⟩ := hS_exh (f x) ⟨hu, hvx⟩
        have := hinj x s hfs.symm
        cases x <;> cases s <;> simp [isB, isS] at hxB hs this
      exact ⟨by rintro (he | hu); exact hne_xu he; exact hnotu hu, hvx⟩
    have hB_exh := image_exhausts_fin f hinj (fun x => isB x = true ∧ x ≠ vB0)
      (fun x => ¬ (x = u ∨ G.adj u x) ∧ G.adj v x) hB_sub (by rw [fcard_isB_ne_b0, hR_card])
    intro x y hx hy hne
    obtain ⟨bx, hbx, hfx⟩ := hB_exh x hx
    obtain ⟨by_, hby, hfy⟩ := hB_exh y hy
    have hnb : bx ≠ by_ := fun he => hne (by rw [← hfx, ← hfy, he])
    have hadj_bb : hAdj bx by_ := by cases bx <;> cases by_ <;> simp [isB, hAdj, hAdjB] at hbx hby hnb ⊢; exact hnb
    have hne_xu : x ≠ u := fun h => hx.1 (Or.inl h)
    have hne_xv : x ≠ v := fun h => G.loopless v (h ▸ hx.2)
    rw [← hfx, ← hfy]
    exact image_clique_in_G G u v huv f hinj hadj bx by_ hadj_bb
      (fun ⟨h1, _⟩ => hne_xu (hfx ▸ h1)) (fun ⟨h1, _⟩ => hne_xv (hfx ▸ h1))
  · -- j = vA0, i = vB0: A \ {a0} embeds into N(v) ∩ R.
    have hA_sub : ∀ x : HVert, (isA x = true ∧ x ≠ vA0) → ¬ (f x = u ∨ G.adj u (f x)) ∧ G.adj v (f x) := by
      intro x ⟨hxA, hxne⟩
      have hadj_ax : hAdj vA0 x := by cases x <;> simp [isA, vA0, hAdj, hAdjB] at hxA hxne ⊢; exact fun h => hxne (by rw [← h])
      have hne_xu : f x ≠ u := fun he => by
        have := hinj x vB0 (he.trans hfi.symm)
        cases x <;> simp [isA, vB0] at hxA this
      have hne_xv : f x ≠ v := fun he => hxne (hinj x vA0 (he.trans hfj.symm))
      have hvx : G.adj v (f x) := by
        rw [← hfj]
        exact image_clique_in_G G u v huv f hinj hadj vA0 x hadj_ax
          (fun ⟨h1, _⟩ => huv.symm (hfj ▸ h1)) (fun ⟨_, h2⟩ => hne_xu h2)
      have hnotu : ¬ G.adj u (f x) := fun hu => by
        obtain ⟨s, hs, hfs⟩ := hS_exh (f x) ⟨hu, hvx⟩
        have := hinj x s hfs.symm
        cases x <;> cases s <;> simp [isA, isS] at hxA hs this
      exact ⟨by rintro (he | hu); exact hne_xu he; exact hnotu hu, hvx⟩
    have hA_exh := image_exhausts_fin f hinj (fun x => isA x = true ∧ x ≠ vA0)
      (fun x => ¬ (x = u ∨ G.adj u x) ∧ G.adj v x) hA_sub (by rw [fcard_isA_ne_a0, hR_card])
    intro x y hx hy hne
    obtain ⟨ax, hax, hfx⟩ := hA_exh x hx
    obtain ⟨ay, hay, hfy⟩ := hA_exh y hy
    have hna : ax ≠ ay := fun he => hne (by rw [← hfx, ← hfy, he])
    have hadj_aa : hAdj ax ay := by cases ax <;> cases ay <;> simp [isA, hAdj, hAdjB] at hax hay hna ⊢; exact hna
    have hne_xu : x ≠ u := fun h => hx.1 (Or.inl h)
    have hne_xv : x ≠ v := fun h => G.loopless v (h ▸ hx.2)
    rw [← hfx, ← hfy]
    exact image_clique_in_G G u v huv f hinj hadj ax ay hadj_aa
      (fun ⟨h1, _⟩ => hne_xu (hfx ▸ h1)) (fun ⟨h1, _⟩ => hne_xv (hfx ▸ h1))

/-- Exact `isWt48Edge` classification when `hWeight i j = 48` and `hCodeg i j = 11`:
    one endpoint is `s ∈ V ∪ {z}` and the other is `t ∈ (X \ {a}) ∪ (Y \ {b})`. -/
theorem wt48_codeg11_cases (i j : HVert) (hij : hAdj i j) (hwt : isWt48Edge i j) (hc : hCodeg i j = 11) :
    ((isV i = true ∨ isZ i = true) ∧ (isX j = true ∨ isY j = true) ∧ j ≠ vA0 ∧ j ≠ vB0) ∨
    ((isV j = true ∨ isZ j = true) ∧ (isX i = true ∨ isY i = true) ∧ i ≠ vA0 ∧ i ≠ vB0) := by
  rcases hwt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h1 | h2
  · rw [hCodeg_A0B0] at hc; omega
  · rw [hCodeg_symm, hCodeg_A0B0] at hc; omega
  · exact Or.inl h1
  · exact Or.inr h2

/-- Common-neighbor cardinality of `s ∈ V ∪ {z}` and `t ∈ (X \ {a}) ∪ (Y \ {b})` is 11,
    and every `s` is adjacent to `b` (if `t ∈ X \ {a}`) or `a` (if `t ∈ Y \ {b}`),
    which is NOT in `N(s) ∩ N(t)` and has degree `>= 38` in any embedding into `G + uv`. -/
theorem typeII_high_deg_neighbor {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (u v : Fin n) (huv : u ≠ v) (hnadj : ¬ G.adj u v)
    (htypeII : IsTypeII G u v)
    (f : HVert → Fin n) (hinj : ∀ x y, f x = f y → x = y)
    (hadj : ∀ x y, hAdj x y → (G.addEdge u v huv).adj (f x) (f y))
    (s t : HVert) (hs : isV s = true ∨ isZ s = true)
    (ht : (isX t = true ∨ isY t = true) ∧ t ≠ vA0 ∧ t ≠ vB0)
    (hf_s : f s = v) (hf_t : f t = u) :
    ∃ z : Fin n, G.adj v z ∧ ¬ (z = u ∨ G.adj u z) ∧ 38 ≤ gDeg G z := by
  have hst : hAdj s t := by
    cases s <;> cases t <;> simp [isV, isZ, isX, isY, hAdj, hAdjB] at hs ht ⊢
    all_goals exact ht.1
  have hne_s_a0 : s ≠ vA0 := by intro h; subst h; simp [isV, isZ, vA0] at hs
  have hne_s_b0 : s ≠ vB0 := by intro h; subst h; simp [isV, isZ, vB0] at hs
  rcases ht with ⟨hXY, ht_na, ht_nb⟩
  rcases hXY with hX | hY
  · -- t ∈ X \ {a}, take z = f(vB0)
    have hsb : hAdj s vB0 := by cases s <;> simp [isV, isZ, vB0, hAdj, hAdjB] at hs ⊢
    have htb : ¬ hAdj t vB0 := by cases t <;> simp [isX, vB0, hAdj, hAdjB] at hX ht_na ⊢; exact fun h => ht_na (congrArg HVert.inA h)
    have hne_zu : f vB0 ≠ u := fun he => ht_nb (hinj t vB0 (hf_t.trans he.symm))
    have hne_zv : f vB0 ≠ v := fun he => hne_s_b0 (hinj s vB0 (hf_s.trans he.symm))
    have hvz : G.adj v (f vB0) := by
      rw [← hf_s]
      exact image_clique_in_G G u v huv f hinj hadj s vB0 hsb
        (fun ⟨h1, _⟩ => huv.symm (hf_s ▸ h1)) (fun ⟨_, h2⟩ => hne_zu h2)
    -- Every common neighbor of s and t maps into N(u) ∩ N(v) (size 11) and is distinct from vB0.
    have hcn_sub : ∀ w : HVert, (hAdj s w ∧ hAdj t w) → (G.adj u (f w) ∧ G.adj v (f w)) := by
      intro w ⟨h1, h2⟩
      have hne_wu : f w ≠ u := fun he => hAdj_loopless t (hinj w t (he.trans hf_t.symm) ▸ h2)
      have hne_wv : f w ≠ v := fun he => hAdj_loopless s (hinj w s (he.trans hf_s.symm) ▸ h1)
      exact ⟨(by rw [← hf_t]; exact image_clique_in_G G u v huv f hinj hadj t w h2 (fun ⟨_, h⟩ => hne_wv h) (fun ⟨h, _⟩ => huv (hf_t ▸ h))),
             (by rw [← hf_s]; exact image_clique_in_G G u v huv f hinj hadj s w h1 (fun ⟨h, _⟩ => huv.symm (hf_s ▸ h)) (fun ⟨_, h⟩ => hne_wu h))⟩
    have hco11 : hCodeg s t = 11 := by
      cases s with
      | inS si =>
        cases t with
        | inA ti =>
          have ht3 : ti.val < 3 := by simp [isX] at hX; exact hX
          have ht0 : ti.val ≠ 0 := fun h => ht_na (congrArg HVert.inA (Fin.ext h))
          change hCodeg (.inS si) (.inA ti) = 11
          rw [hCodeg_symm, hCodeg_AS ti si ht3]; simp [ht0]
        | _ => simp [isX] at hX
      | _ => simp [isV, isZ] at hs
    have hexh := image_exhausts_fin f hinj (fun w => hAdj s w ∧ hAdj t w)
      (fun w => G.adj u w ∧ G.adj v w) hcn_sub (by change hCodeg s t = gCodeg G u v; rw [hco11, htypeII.2])
    have hnotu : ¬ G.adj u (f vB0) := fun hu => by
      obtain ⟨w, ⟨_, htw⟩, hfw⟩ := hexh (f vB0) ⟨hu, hvz⟩
      exact htb (hinj w vB0 hfw ▸ htw)
    have hd_ge : 38 ≤ gDeg G (f vB0) := by
      have hd := embedding_deg_le (G.addEdge u v huv) f hinj hadj vB0
      have hd_eq : gDeg (G.addEdge u v huv) (f vB0) = gDeg G (f vB0) := by
        unfold gDeg
        apply fcard_congr; intro w _
        simp only [SGraph.addEdge]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd h1 hne_zu
          · exact absurd h1 hne_zv
        · exact Or.inl
      have hdB : hDeg vB0 = 38 := by unfold vB0; rw [hDeg_B]; simp
      omega
    exact ⟨f vB0, hvz, by rintro (he | hu); exact hne_zu he; exact hnotu hu, hd_ge⟩
  · -- Symmetric: t ∈ Y \ {b}, take z = f(vA0)
    have hsa : hAdj s vA0 := by cases s <;> simp [isV, isZ, vA0, hAdj, hAdjB] at hs ⊢
    have hta : ¬ hAdj t vA0 := by cases t <;> simp [isY, vA0, hAdj, hAdjB] at hY ht_nb ⊢; exact fun h => ht_nb (congrArg HVert.inB h)
    have hne_zu : f vA0 ≠ u := fun he => ht_na (hinj t vA0 (hf_t.trans he.symm))
    have hne_zv : f vA0 ≠ v := fun he => hne_s_a0 (hinj s vA0 (hf_s.trans he.symm))
    have hvz : G.adj v (f vA0) := by
      rw [← hf_s]
      exact image_clique_in_G G u v huv f hinj hadj s vA0 hsa
        (fun ⟨h1, _⟩ => huv.symm (hf_s ▸ h1)) (fun ⟨_, h2⟩ => hne_zu h2)
    have hcn_sub : ∀ w : HVert, (hAdj s w ∧ hAdj t w) → (G.adj u (f w) ∧ G.adj v (f w)) := by
      intro w ⟨h1, h2⟩
      have hne_wu : f w ≠ u := fun he => hAdj_loopless t (hinj w t (he.trans hf_t.symm) ▸ h2)
      have hne_wv : f w ≠ v := fun he => hAdj_loopless s (hinj w s (he.trans hf_s.symm) ▸ h1)
      exact ⟨(by rw [← hf_t]; exact image_clique_in_G G u v huv f hinj hadj t w h2 (fun ⟨_, h⟩ => hne_wv h) (fun ⟨h, _⟩ => huv (hf_t ▸ h))),
             (by rw [← hf_s]; exact image_clique_in_G G u v huv f hinj hadj s w h1 (fun ⟨h, _⟩ => huv.symm (hf_s ▸ h)) (fun ⟨_, h⟩ => hne_wu h))⟩
    have hco11 : hCodeg s t = 11 := by
      cases s with
      | inS si =>
        cases t with
        | inB ti =>
          have ht3 : ti.val < 3 := by simp [isY] at hY; exact hY
          have ht0 : ti.val ≠ 0 := fun h => ht_nb (congrArg HVert.inB (Fin.ext h))
          change hCodeg (.inS si) (.inB ti) = 11
          rw [hCodeg_symm, hCodeg_BS ti si ht3]; simp [ht0]
        | _ => simp [isY] at hY
      | _ => simp [isV, isZ] at hs
    have hexh := image_exhausts_fin f hinj (fun w => hAdj s w ∧ hAdj t w)
      (fun w => G.adj u w ∧ G.adj v w) hcn_sub (by change hCodeg s t = gCodeg G u v; rw [hco11, htypeII.2])
    have hnotu : ¬ G.adj u (f vA0) := fun hu => by
      obtain ⟨w, ⟨_, htw⟩, hfw⟩ := hexh (f vA0) ⟨hu, hvz⟩
      exact hta (hinj w vA0 hfw ▸ htw)
    have hd_ge : 38 ≤ gDeg G (f vA0) := by
      have hd := embedding_deg_le (G.addEdge u v huv) f hinj hadj vA0
      have hd_eq : gDeg (G.addEdge u v huv) (f vA0) = gDeg G (f vA0) := by
        unfold gDeg
        apply fcard_congr; intro w _
        simp only [SGraph.addEdge]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd h1 hne_zu
          · exact absurd h1 hne_zv
        · exact Or.inl
      have hdA : hDeg vA0 = 38 := by unfold vA0; rw [hDeg_A]; simp
      omega
    exact ⟨f vA0, hvz, by rintro (he | hu); exact hne_zu he; exact hnotu hu, hd_ge⟩

/-- Main counting step of Theorem 1.1: if `G` is `H`-saturated on `n` vertices and has
    at most `56` good vertices relative to a minimum-degree vertex `u`, then
    `29 * (2 * e(G)) + 65528 >= 1364 * n` (i.e. `sat(n, H) / n >= 47/2 + 1/58 - O(1/n)`). -/
theorem tuza_gap_of_good_le_56 {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (hsat : IsHSaturated G) (u : Fin n) (hmin : ∀ w : Fin n, gDeg G u ≤ gDeg G w)
    (hgood_le : fcard (List.finRange n)
      (fun v => (¬ (v = u ∨ G.adj u v) ∧
                  gDeg G v + fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj v w) = 47) ∧
                 ∀ z : Fin n, ¬ (z = u ∨ G.adj u z) → G.adj v z →
                  gDeg G z + fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj z w) = 47) ≤ 56) :
    1364 * n ≤ 29 * twoEdges G + 65528 := by
  let d := gDeg G u
  by_cases hd : 48 ≤ d
  · have hsum : n * 48 ≤ twoEdges G := by
      unfold twoEdges
      have := fsum_const_le (l := List.finRange n) (f := fun v => gDeg G v) (c := 48)
        (fun v hv => Nat.le_trans hd (hmin v))
      rw [List.length_finRange] at this; exact this
    omega
  · let W : Fin n → Prop := fun x => x = u ∨ G.adj u x
    let R : Fin n → Prop := fun x => ¬ W x
    let bv : Fin n → Nat := fun v => fcard (List.finRange n) (fun w => W w ∧ G.adj v w)
    let cv : Fin n → Nat := fun v => gDeg G v + bv v
    let dR : Fin n → Nat := fun v => fcard (List.finRange n) (fun w => R w ∧ G.adj v w)
    let IsGood : Fin n → Prop := fun v => (R v ∧ cv v = 47) ∧ ∀ z, R z → G.adj v z → cv z = 47
    have hW_card : fcard (List.finRange n) W = d + 1 := by
      have hdisj : ∀ x ∈ List.finRange n, ¬ (x = u ∧ G.adj u x) := fun _ _ ⟨rfl, h⟩ => G.loopless _ h
      have hu := fcard_disjoint_union (List.finRange n) (fun x => x = u) (fun x => G.adj u x) hdisj
      rw [fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n u)] at hu
      show fcard (List.finRange n) (fun x => x = u ∨ G.adj u x) = gDeg G u + 1
      rw [hu]; unfold gDeg; rw [Nat.add_comm]
    have hR_card : fcard (List.finRange n) R + (d + 1) = n := by
      have h := fcard_add_compl (List.finRange n) W
      rw [hW_card, List.length_finRange] at h
      have heq : fcard (List.finRange n) R = fcard (List.finRange n) (fun x => ¬ W x) := rfl
      omega
    have hbv_cv : ∀ v : Fin n, R v → 10 ≤ bv v ∧ 47 ≤ cv v := by
      intro v hv
      have huv : u ≠ v := fun he => hv (Or.inl he.symm)
      have hnadj : ¬ G.adj u v := fun h => hv (Or.inr h)
      obtain ⟨f, hinj, hadj⟩ := hsat.2 u v huv hnadj
      obtain ⟨i, j, hij, _, _, _, hc, h48, hle⟩ := saturated_pair_eq G hsat.1 u v huv hnadj f hinj hadj
      have hmax_eq : max (gDeg G u) (gDeg G v) = gDeg G v := by have := hmin v; omega
      have hb_eq : gCodeg G u v = bv v := by
        unfold gCodeg bv
        apply fcard_congr; intro w _
        constructor
        · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨hw | h1, h2⟩
          · subst hw; exact absurd (G.symm v w h2) hnadj
          · exact ⟨h1, h2⟩
      have h10 := (lem_weight i j hij).1
      have h48_le : 48 ≤ gDeg G v + 1 + bv v := by
        have := Nat.le_trans h48 hle
        rw [hmax_eq, hb_eq] at this; exact this
      exact ⟨by rw [← hb_eq]; exact Nat.le_trans h10 hc, by show 47 ≤ gDeg G v + bv v; omega⟩
    have hdeg_split : ∀ v : Fin n, gDeg G v = bv v + dR v := by
      intro v
      unfold gDeg bv dR
      have hdisj : ∀ w ∈ List.finRange n, ¬ ((W w ∧ G.adj v w) ∧ (R w ∧ G.adj v w)) :=
        fun _ _ ⟨⟨h1, _⟩, h2, _⟩ => h2 h1
      have hu := fcard_disjoint_union (List.finRange n) (fun w => W w ∧ G.adj v w) (fun w => R w ∧ G.adj v w) hdisj
      have hce : fcard (List.finRange n) (fun w => (W w ∧ G.adj v w) ∨ (R w ∧ G.adj v w)) =
                 fcard (List.finRange n) (fun w => G.adj v w) :=
        fcard_congr (fun w _ => by
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h; by_cases hw : W w; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩)
      rw [hce] at hu; exact hu
    let E : Nat := fsum (List.finRange n) (fun v => if R v then cv v - 47 else 0)
    have hbad_le : fcard (List.finRange n) (fun v => R v ∧ ¬ IsGood v) ≤
                   fsum (List.finRange n) (fun w => if R w ∧ 47 < cv w then 1 + dR w else 0) := by
      have hpt : ∀ v ∈ List.finRange n, (if R v ∧ ¬ IsGood v then 1 else 0) ≤
          fsum (List.finRange n) (fun w => if (R w ∧ 47 < cv w) ∧ (R v ∧ (w = v ∨ G.adj w v)) then 1 else 0) := by
        intro v _
        by_cases hbad : R v ∧ ¬ IsGood v
        · simp only [hbad, ite_true]
          have hbv := hbv_cv v hbad.1
          by_cases hgt : 47 < cv v
          · have hpos : 0 < fcard (List.finRange n) (fun w => (R w ∧ 47 < cv w) ∧ (R v ∧ (w = v ∨ G.adj w v))) :=
              (fcard_pos_iff _ _).mpr ⟨v, mem_finRange n v, ⟨⟨hbad.1, hgt⟩, hbad.1, Or.inl rfl⟩⟩
            rw [fsum_indicator]; simp only [hbad.1, true_and] at hpos ⊢; exact Nat.succ_le_of_lt hpos
          · have heq47 : cv v = 47 := by omega
            have hex : ∃ z : Fin n, R z ∧ G.adj v z ∧ cv z ≠ 47 := by
              by_cases h : ∃ z : Fin n, R z ∧ G.adj v z ∧ cv z ≠ 47
              · exact h
              · exact absurd ⟨⟨hbad.1, heq47⟩, fun z hz hadj => by
                  by_cases hc : cv z = 47; exact hc; exact absurd ⟨z, hz, hadj, hc⟩ h⟩ hbad.2
            rcases hex with ⟨z, hzR, hvz, hzne⟩
            have hgz : 47 < cv z := by have := (hbv_cv z hzR).2; omega
            have hpos : 0 < fcard (List.finRange n) (fun w => (R w ∧ 47 < cv w) ∧ (R v ∧ (w = v ∨ G.adj w v))) :=
              (fcard_pos_iff _ _).mpr ⟨z, mem_finRange n z, ⟨⟨hzR, hgz⟩, hbad.1, Or.inr (G.symm v z hvz)⟩⟩
            rw [fsum_indicator]; simp only [hbad.1, true_and] at hpos ⊢; exact Nat.succ_le_of_lt hpos
        · simp only [hbad, ite_false]; exact Nat.zero_le _
      have h1 := fsum_le_fsum hpt
      have h1' : fcard (List.finRange n) (fun v => R v ∧ ¬ IsGood v) ≤
                 fsum (List.finRange n) (fun w => fsum (List.finRange n) (fun v => if (R w ∧ 47 < cv w) ∧ (R v ∧ (w = v ∨ G.adj w v)) then 1 else 0)) := by
        rw [← fsum_indicator, ← fsum_fin_swap]; exact h1
      have h2 : fsum (List.finRange n) (fun w => fsum (List.finRange n) (fun v => if (R w ∧ 47 < cv w) ∧ (R v ∧ (w = v ∨ G.adj w v)) then 1 else 0)) =
                fsum (List.finRange n) (fun w => if R w ∧ 47 < cv w then 1 + dR w else 0) := by
        apply fsum_congr; intro w _
        by_cases hw : R w ∧ 47 < cv w
        · have h_ind : fsum (List.finRange n) (fun v => if (R w ∧ 47 < cv w) ∧ (R v ∧ (w = v ∨ G.adj w v)) then 1 else 0) =
                       fcard (List.finRange n) (fun v => R v ∧ (w = v ∨ G.adj w v)) := by
            rw [← fsum_indicator]
            exact fsum_congr (fun v _ => by simp only [hw, true_and])
          rw [h_ind, if_pos hw]
          have hdisj : ∀ v ∈ List.finRange n, ¬ (v = w ∧ (R v ∧ G.adj w v)) :=
            fun _ _ ⟨rfl, _, h⟩ => G.loopless _ h
          have hu := fcard_disjoint_union (List.finRange n) (fun v => v = w) (fun v => R v ∧ G.adj w v) hdisj
          have hce : fcard (List.finRange n) (fun v => R v ∧ (w = v ∨ G.adj w v)) =
                     fcard (List.finRange n) (fun v => v = w ∨ (R v ∧ G.adj w v)) :=
            fcard_congr (fun v _ => by
              constructor
              · rintro ⟨hvR, he | hadj⟩
                · exact Or.inl he.symm
                · exact Or.inr ⟨hvR, hadj⟩
              · rintro (he | ⟨hvR, hadj⟩)
                · exact ⟨he ▸ hw.1, Or.inl he.symm⟩
                · exact ⟨hvR, Or.inr hadj⟩)
          rw [hce, hu, fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n w)]
        · simp only [hw, false_and, ite_false]
          rw [fsum_const, Nat.mul_zero]
      exact Nat.le_trans h1' (Nat.le_of_eq h2)
    have hE_ge : fcard (List.finRange n) R ≤ 29 * E + 56 := by
      have hdisj : ∀ v ∈ List.finRange n, ¬ (IsGood v ∧ (R v ∧ ¬ IsGood v)) :=
        fun _ _ ⟨h1, _, h2⟩ => h2 h1
      have hu := fcard_disjoint_union (List.finRange n) IsGood (fun v => R v ∧ ¬ IsGood v) hdisj
      have hce : fcard (List.finRange n) (fun v => IsGood v ∨ (R v ∧ ¬ IsGood v)) = fcard (List.finRange n) R :=
        fcard_congr (fun v _ => by
          constructor
          · rintro (h | ⟨h, _⟩); exact h.1.1; exact h
          · intro h; by_cases hg : IsGood v; exact Or.inl hg; exact Or.inr ⟨h, hg⟩)
      rw [hce] at hu
      have h29 : fsum (List.finRange n) (fun w => if R w ∧ 47 < cv w then 1 + dR w else 0) ≤ 29 * E := by
        have hmul_sum : ∀ (l : List (Fin n)) (c : Nat) (f : Fin n → Nat),
            c * fsum l f = fsum l (fun x => c * f x) := by
          intro l c f
          induction l with
          | nil => simp [fsum]
          | cons x xs ih => rw [fsum_cons, fsum_cons, Nat.mul_add, ih]
        rw [show E = fsum (List.finRange n) (fun v => if R v then cv v - 47 else 0) from rfl, hmul_sum]
        apply fsum_le_fsum
        intro w _
        by_cases hw : R w ∧ 47 < cv w
        · simp only [hw, hw.1, ite_true]
          have hb := (hbv_cv w hw.1).1
          have hsp := hdeg_split w
          have hcv_def : cv w = bv w + dR w + bv w := by show gDeg G w + bv w = _; rw [hsp]
          have hdR_le : 1 + dR w ≤ 28 + (cv w - 47) := by omega
          have h47 : 1 ≤ cv w - 47 := by have := hw.2; omega
          have hmul : 28 + (cv w - 47) ≤ 29 * (cv w - 47) := by omega
          exact Nat.le_trans hdR_le hmul
        · simp only [hw, ite_false]; exact Nat.zero_le _
      have hgood' : fcard (List.finRange n) IsGood ≤ 56 := by
        have hcongr := fcard_congr (l := List.finRange n) (p := IsGood)
          (q := fun v => (¬ (v = u ∨ G.adj u v) ∧
                           gDeg G v + fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj v w) = 47) ∧
                          ∀ z : Fin n, ¬ (z = u ∨ G.adj u z) → G.adj v z →
                           gDeg G z + fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj z w) = 47)
          (fun _ _ => Iff.rfl)
        rw [hcongr]; exact hgood_le
      have hle_sum : fcard (List.finRange n) IsGood + fcard (List.finRange n) (fun v => R v ∧ ¬ IsGood v) ≤ 56 + 29 * E :=
        Nat.add_le_add hgood' (Nat.le_trans hbad_le h29)
      rw [← hu] at hle_sum
      omega
    have hR_sum : 47 * fcard (List.finRange n) R + E ≤
                  fsum (List.finRange n) (fun v => if R v then cv v else 0) := by
      have hmul_sum : ∀ (l : List (Fin n)),
          47 * fcard l R + fsum l (fun v => if R v then cv v - 47 else 0) ≤
          fsum l (fun v => if R v then cv v else 0) := by
        intro l
        induction l with
        | nil => simp [fcard, fsum]
        | cons x xs ih =>
          rw [fcard_cons, fsum_cons, fsum_cons]
          by_cases hx : R x
          · have hcx := (hbv_cv x hx).2
            simp only [hx, ite_true]
            rw [Nat.mul_add, Nat.mul_one]; omega
          · simp only [hx, ite_false, Nat.zero_add]; exact ih
      exact hmul_sum (List.finRange n)
    have hdecomp := twoEdges_decomp G W
    have hle_two : 47 * fcard (List.finRange n) R + E ≤ twoEdges G := by
      have hR_eq : fsum (List.finRange n) (fun v => if R v then cv v else 0) =
                   fsum (List.finRange n) (fun v => if ¬ W v then gDeg G v + fcard (List.finRange n) (fun w => W w ∧ G.adj v w) else 0) :=
        fsum_congr (fun _ _ => rfl)
      omega
    have hR_ge : n ≤ fcard (List.finRange n) R + 48 := by omega
    have h1364 : 1364 * fcard (List.finRange n) R ≤ 29 * (47 * fcard (List.finRange n) R + E) + 56 := by omega
    omega


/-! ## Section 10: Complete `lem_II`, `lem_I`, `tuza_gap_bound`, and `tuza_saturation_not_converges` -/

/-- Generalization of `typeII_high_deg_neighbor` to any pair `(x, y)` with `gDeg y = 36`,
    `gCodeg x y = 11`, `N(x) ∩ N(y) ⊆ W`, and `N(y) ∩ W ⊆ N(x) ∩ N(y)` (equivalently
    `b_y = 11`). -/
theorem typeII_pair_high_deg_in_R {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (u x y : Fin n) (hxy : x ≠ y)
    (hco : gCodeg G x y = 11)
    (hsub_xy : ∀ w : Fin n, (w = u ∨ G.adj u w) → G.adj y w → G.adj x w)
    (f : HVert → Fin n) (hinj : ∀ a b, f a = f b → a = b)
    (hadj : ∀ a b, hAdj a b → (G.addEdge x y hxy).adj (f a) (f b))
    (s t : HVert) (hs : isV s = true ∨ isZ s = true)
    (ht : (isX t = true ∨ isY t = true) ∧ t ≠ vA0 ∧ t ≠ vB0)
    (hf_s : f s = y) (hf_t : f t = x) :
    ∃ z : Fin n, G.adj y z ∧ ¬ (z = u ∨ G.adj u z) ∧ 38 ≤ gDeg G z := by
  have hne_s_a0 : s ≠ vA0 := by intro h; subst h; simp [isV, isZ, vA0] at hs
  have hne_s_b0 : s ≠ vB0 := by intro h; subst h; simp [isV, isZ, vB0] at hs
  rcases ht with ⟨hXY, ht_na, ht_nb⟩
  rcases hXY with hX | hY
  · have hsb : hAdj s vB0 := by cases s <;> simp [isV, isZ, vB0, hAdj, hAdjB] at hs ⊢
    have htb : ¬ hAdj t vB0 := by cases t <;> simp [isX, vB0, hAdj, hAdjB] at hX ht_na ⊢; exact fun h => ht_na (congrArg HVert.inA h)
    have hne_zx : f vB0 ≠ x := fun he => ht_nb (hinj t vB0 (hf_t.trans he.symm))
    have hne_zy : f vB0 ≠ y := fun he => hne_s_b0 (hinj s vB0 (hf_s.trans he.symm))
    have hyz : G.adj y (f vB0) := by
      rw [← hf_s]
      exact image_clique_in_G G x y hxy f hinj hadj s vB0 hsb
        (fun ⟨h1, _⟩ => hxy.symm (hf_s ▸ h1)) (fun ⟨_, h2⟩ => hne_zx h2)
    have hcn_sub : ∀ w : HVert, (hAdj s w ∧ hAdj t w) → (G.adj x (f w) ∧ G.adj y (f w)) := by
      intro w ⟨h1, h2⟩
      have hne_wx : f w ≠ x := fun he => hAdj_loopless t (hinj w t (he.trans hf_t.symm) ▸ h2)
      have hne_wy : f w ≠ y := fun he => hAdj_loopless s (hinj w s (he.trans hf_s.symm) ▸ h1)
      exact ⟨by rw [← hf_t]; exact image_clique_in_G G x y hxy f hinj hadj t w h2 (fun ⟨_, h⟩ => hne_wy h) (fun ⟨h, _⟩ => hxy (hf_t ▸ h)),
             by rw [← hf_s]; exact image_clique_in_G G x y hxy f hinj hadj s w h1 (fun ⟨h, _⟩ => hxy.symm (hf_s ▸ h)) (fun ⟨_, h⟩ => hne_wx h)⟩
    have hco11 : hCodeg s t = 11 := by
      cases s with
      | inS si =>
        cases t with
        | inA ti =>
          have ht3 : ti.val < 3 := by simp [isX] at hX; exact hX
          have ht0 : ti.val ≠ 0 := fun h => ht_na (congrArg HVert.inA (Fin.ext h))
          change hCodeg (.inS si) (.inA ti) = 11
          rw [hCodeg_symm, hCodeg_AS ti si ht3]; simp [ht0]
        | _ => simp [isX] at hX
      | _ => simp [isV, isZ] at hs
    have hexh := image_exhausts_fin f hinj (fun w => hAdj s w ∧ hAdj t w)
      (fun w => G.adj x w ∧ G.adj y w) hcn_sub (by change hCodeg s t = gCodeg G x y; rw [hco11, hco])
    have hnotW : ¬ (f vB0 = u ∨ G.adj u (f vB0)) := fun hW => by
      have hx := hsub_xy (f vB0) hW hyz
      obtain ⟨w, ⟨_, htw⟩, hfw⟩ := hexh (f vB0) ⟨hx, hyz⟩
      exact htb (hinj w vB0 hfw ▸ htw)
    have hd_ge : 38 ≤ gDeg G (f vB0) := by
      have hd := embedding_deg_le (G.addEdge x y hxy) f hinj hadj vB0
      have hd_eq : gDeg (G.addEdge x y hxy) (f vB0) = gDeg G (f vB0) := by
        unfold gDeg
        apply fcard_congr; intro w _
        simp only [SGraph.addEdge]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd h1 hne_zx
          · exact absurd h1 hne_zy
        · exact Or.inl
      have hdB : hDeg vB0 = 38 := by unfold vB0; rw [hDeg_B]; simp
      omega
    exact ⟨f vB0, hyz, hnotW, hd_ge⟩
  · have hsa : hAdj s vA0 := by cases s <;> simp [isV, isZ, vA0, hAdj, hAdjB] at hs ⊢
    have hta : ¬ hAdj t vA0 := by cases t <;> simp [isY, vA0, hAdj, hAdjB] at hY ht_nb ⊢; exact fun h => ht_nb (congrArg HVert.inB h)
    have hne_zx : f vA0 ≠ x := fun he => ht_na (hinj t vA0 (hf_t.trans he.symm))
    have hne_zy : f vA0 ≠ y := fun he => hne_s_a0 (hinj s vA0 (hf_s.trans he.symm))
    have hyz : G.adj y (f vA0) := by
      rw [← hf_s]
      exact image_clique_in_G G x y hxy f hinj hadj s vA0 hsa
        (fun ⟨h1, _⟩ => hxy.symm (hf_s ▸ h1)) (fun ⟨_, h2⟩ => hne_zx h2)
    have hcn_sub : ∀ w : HVert, (hAdj s w ∧ hAdj t w) → (G.adj x (f w) ∧ G.adj y (f w)) := by
      intro w ⟨h1, h2⟩
      have hne_wx : f w ≠ x := fun he => hAdj_loopless t (hinj w t (he.trans hf_t.symm) ▸ h2)
      have hne_wy : f w ≠ y := fun he => hAdj_loopless s (hinj w s (he.trans hf_s.symm) ▸ h1)
      exact ⟨by rw [← hf_t]; exact image_clique_in_G G x y hxy f hinj hadj t w h2 (fun ⟨_, h⟩ => hne_wy h) (fun ⟨h, _⟩ => hxy (hf_t ▸ h)),
             by rw [← hf_s]; exact image_clique_in_G G x y hxy f hinj hadj s w h1 (fun ⟨h, _⟩ => hxy.symm (hf_s ▸ h)) (fun ⟨_, h⟩ => hne_wx h)⟩
    have hco11 : hCodeg s t = 11 := by
      cases s with
      | inS si =>
        cases t with
        | inB ti =>
          have ht3 : ti.val < 3 := by simp [isY] at hY; exact hY
          have ht0 : ti.val ≠ 0 := fun h => ht_nb (congrArg HVert.inB (Fin.ext h))
          change hCodeg (.inS si) (.inB ti) = 11
          rw [hCodeg_symm, hCodeg_BS ti si ht3]; simp [ht0]
        | _ => simp [isY] at hY
      | _ => simp [isV, isZ] at hs
    have hexh := image_exhausts_fin f hinj (fun w => hAdj s w ∧ hAdj t w)
      (fun w => G.adj x w ∧ G.adj y w) hcn_sub (by change hCodeg s t = gCodeg G x y; rw [hco11, hco])
    have hnotW : ¬ (f vA0 = u ∨ G.adj u (f vA0)) := fun hW => by
      have hx := hsub_xy (f vA0) hW hyz
      obtain ⟨w, ⟨_, htw⟩, hfw⟩ := hexh (f vA0) ⟨hx, hyz⟩
      exact hta (hinj w vA0 hfw ▸ htw)
    have hd_ge : 38 ≤ gDeg G (f vA0) := by
      have hd := embedding_deg_le (G.addEdge x y hxy) f hinj hadj vA0
      have hd_eq : gDeg (G.addEdge x y hxy) (f vA0) = gDeg G (f vA0) := by
        unfold gDeg
        apply fcard_congr; intro w _
        simp only [SGraph.addEdge]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd h1 hne_zx
          · exact absurd h1 hne_zy
        · exact Or.inl
      have hdA : hDeg vA0 = 38 := by unfold vA0; rw [hDeg_A]; simp
      omega
    exact ⟨f vA0, hyz, hnotW, hd_ge⟩

theorem fcard_isA_notX : fcard allHVerts (fun w => isA w = true ∧ isX w = false) = 25 := by
  rw [fcard_allHVerts]
  have hA : fcard (List.finRange 28) (fun i => isA (.inA i) = true ∧ isX (.inA i) = false) = 25 := by
    have := fcard_congr (l := List.finRange 28) (p := fun i => isA (.inA i) = true ∧ isX (.inA i) = false)
      (q := fun i => 3 ≤ i.val) (fun i _ => by simp [isA, isX])
    rw [this, fcard_ge_finRange 28 3 (by omega)]
  have hB : fcard (List.finRange 28) (fun i => isA (.inB i) = true ∧ isX (.inB i) = false) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isA] at h)
  have hC : fcard (List.finRange 23) (fun i => isA (.inC i) = true ∧ isX (.inC i) = false) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isA] at h)
  have hD : fcard (List.finRange 22) (fun i => isA (.inD i) = true ∧ isX (.inD i) = false) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isA] at h)
  have hS : fcard (List.finRange 10) (fun i => isA (.inS i) = true ∧ isX (.inS i) = false) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isA] at h)
  omega

theorem fcard_isB_notY : fcard allHVerts (fun w => isB w = true ∧ isY w = false) = 25 := by
  rw [fcard_allHVerts]
  have hB : fcard (List.finRange 28) (fun i => isB (.inB i) = true ∧ isY (.inB i) = false) = 25 := by
    have := fcard_congr (l := List.finRange 28) (p := fun i => isB (.inB i) = true ∧ isY (.inB i) = false)
      (q := fun i => 3 ≤ i.val) (fun i _ => by simp [isB, isY])
    rw [this, fcard_ge_finRange 28 3 (by omega)]
  have hA : fcard (List.finRange 28) (fun i => isB (.inA i) = true ∧ isY (.inA i) = false) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isB] at h)
  have hC : fcard (List.finRange 23) (fun i => isB (.inC i) = true ∧ isY (.inC i) = false) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isB] at h)
  have hD : fcard (List.finRange 22) (fun i => isB (.inD i) = true ∧ isY (.inD i) = false) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isB] at h)
  have hS : fcard (List.finRange 10) (fun i => isB (.inS i) = true ∧ isY (.inS i) = false) = 0 :=
    (fcard_eq_zero_iff _ _).mpr (fun _ _ ⟨h, _⟩ => by simp [isB] at h)
  omega

/-- Helper: `bv = fcard W (adj v ·)` equals `gCodeg G u v` for any `v ∈ R`. -/
theorem bv_eq_codeg {n : Nat} (G : SGraph n) [DecidableRel G.adj] (u v : Fin n)
    (hv : ¬ (v = u ∨ G.adj u v)) :
    fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj v w) = gCodeg G u v := by
  unfold gCodeg
  apply fcard_congr; intro w _
  constructor
  · rintro ⟨hw | h1, h2⟩
    · subst hw; exact absurd (G.symm v w h2) (fun h => hv (Or.inr h))
    · exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩

/-- Helper: `deg_G(v) = bv + dR` for any vertex `v`. -/
theorem deg_eq_bv_add_dR {n : Nat} (G : SGraph n) [DecidableRel G.adj] (u v : Fin n) :
    gDeg G v =
      fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj v w) +
      fcard (List.finRange n) (fun w => ¬ (w = u ∨ G.adj u w) ∧ G.adj v w) := by
  unfold gDeg
  have hdisj : ∀ w ∈ List.finRange n,
      ¬ (((w = u ∨ G.adj u w) ∧ G.adj v w) ∧ (¬ (w = u ∨ G.adj u w) ∧ G.adj v w)) :=
    fun _ _ ⟨⟨h1, _⟩, h2, _⟩ => h2 h1
  have hu := fcard_disjoint_union (List.finRange n)
    (fun w => (w = u ∨ G.adj u w) ∧ G.adj v w) (fun w => ¬ (w = u ∨ G.adj u w) ∧ G.adj v w) hdisj
  have hce : fcard (List.finRange n)
      (fun w => ((w = u ∨ G.adj u w) ∧ G.adj v w) ∨ (¬ (w = u ∨ G.adj u w) ∧ G.adj v w)) =
      fcard (List.finRange n) (fun w => G.adj v w) :=
    fcard_congr (fun w _ => by
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; by_cases hw : w = u ∨ G.adj u w; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩)
  rw [hce] at hu; exact hu

/-- Helper: in any graph, if `Q` is a clique containing `v` of size `dR(v) + 1` where every `w ∈ Q`
    satisfies `dR(w) ≤ |Q| - 1`, then NO edge inside `R` leaves `Q`. -/
theorem clique_isolated_in_R {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (u : Fin n) (Q : List (Fin n)) (hQnd : Q.Nodup)
    (hQR : ∀ w ∈ Q, ¬ (w = u ∨ G.adj u w))
    (hQcl : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.adj x y)
    (hdR_le : ∀ w ∈ Q, fcard (List.finRange n) (fun z => ¬ (z = u ∨ G.adj u z) ∧ G.adj w z) ≤ Q.length - 1) :
    ∀ w ∈ Q, ∀ z : Fin n, ¬ (z = u ∨ G.adj u z) → z ∉ Q → ¬ G.adj w z := by
  intro w hwQ z hzR hzQ hwz
  have hsub : ∀ x ∈ Q, x ≠ w → (¬ (x = u ∨ G.adj u x) ∧ G.adj w x) :=
    fun x hx hne => ⟨hQR x hx, hQcl w hwQ x hx (Ne.symm hne)⟩
  let Qw := Q.erase w
  have hQw_nd : Qw.Nodup := nodup_erase Q w hQnd
  have hQw_len : Qw.length = Q.length - 1 := List.length_erase_of_mem hwQ
  have hz_not_Qw : z ∉ Qw := fun hm => hzQ (List.mem_of_mem_erase hm)
  have hlen_le := fcard_mem_eq_length (List.finRange n) (z :: Qw) (nodup_finRange n)
    (List.nodup_cons.mpr ⟨hz_not_Qw, hQw_nd⟩) (fun x _ => mem_finRange n x)
  have hmono : fcard (List.finRange n) (fun x => x ∈ z :: Qw) ≤
               fcard (List.finRange n) (fun x => ¬ (x = u ∨ G.adj u x) ∧ G.adj w x) := by
    apply fcard_mono
    intro x _ hx
    rcases List.mem_cons.mp hx with rfl | hxQw
    · exact ⟨hzR, hwz⟩
    · have hxQ := List.mem_of_mem_erase hxQw
      have hne : x ≠ w := fun he => not_mem_erase_of_nodup Q w hQnd (by dsimp only [Qw] at hxQw; exact he ▸ hxQw)
      exact hsub x hxQ hne
  have := hdR_le w hwQ
  simp only [List.length_cons] at hlen_le
  have hpos := List.length_pos_of_mem hwQ
  omega

theorem hCodeg_of_wt48_st (s t : HVert) (hs : isV s = true ∨ isZ s = true)
    (ht : (isX t = true ∨ isY t = true) ∧ t ≠ vA0 ∧ t ≠ vB0) :
    hCodeg s t = 11 := by
  rcases ht with ⟨hX | hY, ht_na, ht_nb⟩
  · cases s with
    | inS si =>
      cases t with
      | inA ti =>
        have ht3 : ti.val < 3 := by simp [isX] at hX; exact hX
        have ht0 : ti.val ≠ 0 := fun h => ht_na (congrArg HVert.inA (Fin.ext h))
        rw [hCodeg_symm, hCodeg_AS ti si ht3]; simp [ht0]
      | _ => simp [isX] at hX
    | _ => simp [isV, isZ] at hs
  · cases s with
    | inS si =>
      cases t with
      | inB ti =>
        have ht3 : ti.val < 3 := by simp [isY] at hY; exact hY
        have ht0 : ti.val ≠ 0 := fun h => ht_nb (congrArg HVert.inB (Fin.ext h))
        rw [hCodeg_symm, hCodeg_BS ti si ht3]; simp [ht0]
      | _ => simp [isY] at hY
    | _ => simp [isV, isZ] at hs

/-- Helper: Lemma 3.3 (`lem_II`): if every tight vertex in `R` has Type (II), then at most `26`
    vertices are good. -/
theorem lem_II {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (hsat : IsHSaturated G) (u : Fin n) (hmin : ∀ w : Fin n, gDeg G u ≤ gDeg G w)
    (hallII : ∀ v : Fin n, ¬ (v = u ∨ G.adj u v) →
      gDeg G v + gCodeg G u v = 47 → IsTypeII G u v) :
    fcard (List.finRange n)
      (fun v => (¬ (v = u ∨ G.adj u v) ∧ gDeg G v + gCodeg G u v = 47) ∧
                 ∀ z : Fin n, ¬ (z = u ∨ G.adj u z) → G.adj v z →
                  gDeg G z + gCodeg G u z = 47) ≤ 26 := by
  let W : Fin n → Prop := fun x => x = u ∨ G.adj u x
  let R : Fin n → Prop := fun x => ¬ W x
  let IsTight : Fin n → Prop := fun v => R v ∧ gDeg G v + gCodeg G u v = 47
  let IsGood : Fin n → Prop := fun v => IsTight v ∧ ∀ z : Fin n, R z → G.adj v z → gDeg G z + gCodeg G u z = 47
  by_cases hle : fcard (List.finRange n) IsGood ≤ 26
  · exact hle
  · exfalso
    have hgt : 26 < fcard (List.finRange n) IsGood := by omega
    obtain ⟨v1, _, hv1G⟩ := (fcard_pos_iff (List.finRange n) IsGood).mp (by omega)
    have hv1R : R v1 := hv1G.1.1
    have hv1II : IsTypeII G u v1 := hallII v1 hv1R hv1G.1.2
    have huv1 : u ≠ v1 := fun he => hv1R (Or.inl he.symm)
    have hnadj1 : ¬ G.adj u v1 := fun h => hv1R (Or.inr h)
    obtain ⟨f, hinj, hadj⟩ := hsat.2 u v1 huv1 hnadj1
    obtain ⟨i, j, hij, hfi, hfj, hwt, _, hc⟩ :=
      tight_pair_eq G hsat.1 u v1 huv1 hnadj1 (hmin v1) hv1G.1.2 f hinj hadj
    have hco11 : hCodeg i j = 11 := by rw [hc, hv1II.2]
    have hst := wt48_codeg11_cases i j hij hwt hco11
    -- `s` cannot map to `v1` (else `v1` has a neighbor in `R` of degree >= 38, contradicting `hv1G`).
    have hjt : (isX j = true ∨ isY j = true) ∧ j ≠ vA0 ∧ j ≠ vB0 ∧ (isV i = true ∨ isZ i = true) := by
      rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact ⟨ht.1, ht.2.1, ht.2.2, hs⟩
      · exfalso
        obtain ⟨z, hv1z, hzR, hdz⟩ := typeII_high_deg_neighbor G u v1 huv1 hnadj1 hv1II f hinj hadj j i hs ht hfj hfi
        have hzT := hv1G.2 z hzR hv1z
        have hzII := hallII z hzR hzT
        have := hzII.1; omega
    -- `f` sends `A \ X` (or `B \ Y`, size 25) onto `N(v1) ∩ R` (size 25), forming a K_26 with `v1`.
    let Q1 : List (Fin n) := (List.finRange n).filter (fun w => decide (w = v1 ∨ (R w ∧ G.adj v1 w)))
    have hQ1_nd : Q1.Nodup := nodup_filter _ _ (nodup_finRange n)
    have hbv1 : fcard (List.finRange n) (fun w => W w ∧ G.adj v1 w) = 11 := by
      rw [bv_eq_codeg G u v1 hv1R, hv1II.2]
    have hdR1 : fcard (List.finRange n) (fun w => R w ∧ G.adj v1 w) = 25 := by
      have hsp := deg_eq_bv_add_dR G u v1
      have hbv1' : fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj v1 w) = 11 := hbv1
      have hd1 := hv1II.1
      change fcard (List.finRange n) (fun w => ¬ (w = u ∨ G.adj u w) ∧ G.adj v1 w) = 25
      omega
    have hQ1_len : Q1.length = 26 := by
      have hdisj : ∀ w ∈ List.finRange n, ¬ (w = v1 ∧ (R w ∧ G.adj v1 w)) :=
        fun _ _ ⟨rfl, _, h⟩ => G.loopless _ h
      have hu := fcard_disjoint_union (List.finRange n) (fun w => w = v1) (fun w => R w ∧ G.adj v1 w) hdisj
      rw [fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n v1), hdR1] at hu
      exact hu
    have hQ1_R : ∀ w ∈ Q1, R w := by
      intro w hw
      rcases of_decide_eq_true (List.mem_filter.mp hw).2 with rfl | ⟨hwR, _⟩
      · exact hv1R
      · exact hwR
    have hNR_clique : ∀ x y, (R x ∧ G.adj v1 x) → (R y ∧ G.adj v1 y) → x ≠ y → G.adj x y := by
      -- First show common neighbors of i, j exhaust N(u) ∩ N(v1) (size 11).
      have hcn_sub : ∀ w : HVert, (hAdj i w ∧ hAdj j w) → (G.adj u (f w) ∧ G.adj v1 (f w)) := by
        intro w ⟨h1, h2⟩
        have hne_wu : f w ≠ u := fun he => hAdj_loopless i (hinj w i (he.trans hfi.symm) ▸ h1)
        have hne_wv : f w ≠ v1 := fun he => hAdj_loopless j (hinj w j (he.trans hfj.symm) ▸ h2)
        exact ⟨by rw [← hfi]; exact image_clique_in_G G u v1 huv1 f hinj hadj i w h1 (fun ⟨_, h⟩ => hne_wv h) (fun ⟨h, _⟩ => huv1 (hfi ▸ h)),
               by rw [← hfj]; exact image_clique_in_G G u v1 huv1 f hinj hadj j w h2 (fun ⟨h, _⟩ => huv1.symm (hfj ▸ h)) (fun ⟨_, h⟩ => hne_wu h)⟩
      have hexh_cn := image_exhausts_fin f hinj (fun w => hAdj i w ∧ hAdj j w)
        (fun w => G.adj u w ∧ G.adj v1 w) hcn_sub (by change hCodeg i j = gCodeg G u v1; rw [hco11, hv1II.2])
      rcases hjt with ⟨hX | hY, hj_na, hj_nb, hiS⟩
      · have hAX_sub : ∀ x : HVert, (isA x = true ∧ isX x = false) → (R (f x) ∧ G.adj v1 (f x)) := by
          intro x ⟨hxA, hxX⟩
          have hne_x_i : x ≠ i := fun h => by subst h; cases x <;> simp [isA, isV, isZ] at hxA hiS
          have hne_x_j : x ≠ j := fun h => by subst h; rw [hX] at hxX; cases hxX
          have hadj_jx : hAdj j x := by cases j <;> cases x <;> simp [isX, isA, hAdj, hAdjB] at hX hxA hxX ⊢; omega
          have hne_xu : f x ≠ u := fun he => hne_x_i (hinj x i (he.trans hfi.symm))
          have hvx : G.adj v1 (f x) := by
            rw [← hfj]
            exact image_clique_in_G G u v1 huv1 f hinj hadj j x hadj_jx
              (fun ⟨h, _⟩ => huv1.symm (hfj ▸ h)) (fun ⟨_, h⟩ => hne_xu h)
          have hnotu : ¬ G.adj u (f x) := fun hu => by
            obtain ⟨w, ⟨hiw, hjw⟩, hfw⟩ := hexh_cn (f x) ⟨hu, hvx⟩
            have hwx : w = x := hinj w x hfw
            subst hwx
            cases i <;> cases w <;> simp [isV, isZ, isA, isX, hAdj, hAdjB] at hiS hxA hxX hiw
            omega
          exact ⟨by rintro (he | hu); exact hne_xu he; exact hnotu hu, hvx⟩
        have hexh := image_exhausts_fin f hinj (fun x => isA x = true ∧ isX x = false)
          (fun w => R w ∧ G.adj v1 w) hAX_sub (by rw [fcard_isA_notX, hdR1])
        intro x y hx hy hne
        obtain ⟨ax, hax, hfx⟩ := hexh x hx
        obtain ⟨ay, hay, hfy⟩ := hexh y hy
        have hna : ax ≠ ay := fun he => hne (by rw [← hfx, ← hfy, he])
        have hadj_aa : hAdj ax ay := by cases ax <;> cases ay <;> simp [isA, hAdj, hAdjB] at hax hay hna ⊢; exact hna
        have hne_xu : x ≠ u := fun h => hx.1 (Or.inl h)
        have hne_xv : x ≠ v1 := fun h => G.loopless v1 (h ▸ hx.2)
        rw [← hfx, ← hfy]
        exact image_clique_in_G G u v1 huv1 f hinj hadj ax ay hadj_aa
          (fun ⟨h, _⟩ => hne_xu (hfx ▸ h)) (fun ⟨h, _⟩ => hne_xv (hfx ▸ h))
      · have hBY_sub : ∀ x : HVert, (isB x = true ∧ isY x = false) → (R (f x) ∧ G.adj v1 (f x)) := by
          intro x ⟨hxB, hxY⟩
          have hne_x_i : x ≠ i := fun h => by subst h; cases x <;> simp [isB, isV, isZ] at hxB hiS
          have hne_x_j : x ≠ j := fun h => by subst h; rw [hY] at hxY; cases hxY
          have hadj_jx : hAdj j x := by cases j <;> cases x <;> simp [isY, isB, hAdj, hAdjB] at hY hxB hxY ⊢; omega
          have hne_xu : f x ≠ u := fun he => hne_x_i (hinj x i (he.trans hfi.symm))
          have hvx : G.adj v1 (f x) := by
            rw [← hfj]
            exact image_clique_in_G G u v1 huv1 f hinj hadj j x hadj_jx
              (fun ⟨h, _⟩ => huv1.symm (hfj ▸ h)) (fun ⟨_, h⟩ => hne_xu h)
          have hnotu : ¬ G.adj u (f x) := fun hu => by
            obtain ⟨w, ⟨hiw, hjw⟩, hfw⟩ := hexh_cn (f x) ⟨hu, hvx⟩
            have hwx : w = x := hinj w x hfw
            subst hwx
            cases i <;> cases w <;> simp [isV, isZ, isB, isY, hAdj, hAdjB] at hiS hxB hxY hiw
            omega
          exact ⟨by rintro (he | hu); exact hne_xu he; exact hnotu hu, hvx⟩
        have hexh := image_exhausts_fin f hinj (fun x => isB x = true ∧ isY x = false)
          (fun w => R w ∧ G.adj v1 w) hBY_sub (by rw [fcard_isB_notY, hdR1])
        intro x y hx hy hne
        obtain ⟨bx, hbx, hfx⟩ := hexh x hx
        obtain ⟨by_, hby, hfy⟩ := hexh y hy
        have hnb : bx ≠ by_ := fun he => hne (by rw [← hfx, ← hfy, he])
        have hadj_bb : hAdj bx by_ := by cases bx <;> cases by_ <;> simp [isB, hAdj, hAdjB] at hbx hby hnb ⊢; exact hnb
        have hne_xu : x ≠ u := fun h => hx.1 (Or.inl h)
        have hne_xv : x ≠ v1 := fun h => G.loopless v1 (h ▸ hx.2)
        rw [← hfx, ← hfy]
        exact image_clique_in_G G u v1 huv1 f hinj hadj bx by_ hadj_bb
          (fun ⟨h, _⟩ => hne_xu (hfx ▸ h)) (fun ⟨h, _⟩ => hne_xv (hfx ▸ h))
    have hQ1_cl : ∀ x ∈ Q1, ∀ y ∈ Q1, x ≠ y → G.adj x y := by
      intro x hx y hy hne
      rcases of_decide_eq_true (List.mem_filter.mp hx).2 with rfl | hxR
      · rcases of_decide_eq_true (List.mem_filter.mp hy).2 with rfl | hyR
        · exact absurd rfl hne
        · exact hyR.2
      · rcases of_decide_eq_true (List.mem_filter.mp hy).2 with rfl | hyR
        · exact G.symm _ _ hxR.2
        · exact hNR_clique x y hxR hyR hne
    have hQ1_dR : ∀ w ∈ Q1, fcard (List.finRange n) (fun z => R z ∧ G.adj w z) ≤ Q1.length - 1 := by
      intro w hw
      have hwT : gDeg G w + gCodeg G u w = 47 := by
        rcases of_decide_eq_true (List.mem_filter.mp hw).2 with rfl | ⟨hwR, hv1w⟩
        · exact hv1G.1.2
        · exact hv1G.2 w hwR hv1w
      have hwII := hallII w (hQ1_R w hw) hwT
      have hbw : fcard (List.finRange n) (fun z => W z ∧ G.adj w z) = 11 := by
        rw [bv_eq_codeg G u w (hQ1_R w hw), hwII.2]
      have hsp := deg_eq_bv_add_dR G u w
      have hbw' : fcard (List.finRange n) (fun z => (z = u ∨ G.adj u z) ∧ G.adj w z) = 11 := hbw
      have hdw := hwII.1
      rw [hQ1_len]
      change fcard (List.finRange n) (fun z => ¬ (z = u ∨ G.adj u z) ∧ G.adj w z) ≤ 25
      omega
    have hQ1_iso := clique_isolated_in_R G u Q1 hQ1_nd hQ1_R hQ1_cl hQ1_dR
    -- Since |Q1| = 26 < fcard IsGood, pick a second good vertex v2 ∉ Q1.
    obtain ⟨v2, _, hv2G, hv2_notQ1⟩ :=
      exists_of_fcard_gt (List.finRange n) IsGood (fun w => w ∈ Q1)
        (by rw [fcard_mem_eq_length (List.finRange n) Q1 (nodup_finRange n) hQ1_nd (fun x _ => mem_finRange n x), hQ1_len]; exact hgt)
    have hv2R : R v2 := hv2G.1.1
    have hv2II : IsTypeII G u v2 := hallII v2 hv2R hv2G.1.2
    have hv12_ne : v1 ≠ v2 := fun he => hv2_notQ1 (List.mem_filter.mpr ⟨mem_finRange n v2, decide_eq_true (Or.inl he.symm)⟩)
    have hv12_nadj : ¬ G.adj v1 v2 :=
      hQ1_iso v1 (List.mem_filter.mpr ⟨mem_finRange n v1, decide_eq_true (Or.inl rfl)⟩) v2 hv2R hv2_notQ1
    -- Common neighbors of v1 and v2 lie in W (so codegree <= b_{v1} = 11).
    have hcn_subW : ∀ w : Fin n, G.adj v1 w → G.adj v2 w → W w := by
      intro w h1 h2
      by_cases hw : W w
      · exact hw
      · have hwQ1 : w ∈ Q1 := List.mem_filter.mpr ⟨mem_finRange n w, decide_eq_true (Or.inr ⟨hw, h1⟩)⟩
        exact absurd (G.symm v2 w h2) (hQ1_iso w hwQ1 v2 hv2R hv2_notQ1)
    have hco_le : gCodeg G v1 v2 ≤ 11 := by
      rw [← hbv1]
      unfold gCodeg
      apply fcard_mono
      intro w _ ⟨h1, h2⟩
      exact ⟨hcn_subW w h1 h2, h1⟩
    -- Embed H into G + v1 v2; forced weight 48, codegree 11, {i', j'} = {s', t'}.
    obtain ⟨f', hinj', hadj'⟩ := hsat.2 v1 v2 hv12_ne hv12_nadj
    obtain ⟨i', j', hij', hfi', hfj', _, hc', h48', hle'⟩ :=
      saturated_pair_eq G hsat.1 v1 v2 hv12_ne hv12_nadj f' hinj' hadj'
    have hmax12 : max (gDeg G v1) (gDeg G v2) = 36 := by rw [hv1II.1, hv2II.1]; exact Nat.max_self 36
    have hw48' : hWeight i' j' = 48 := by
      rw [hmax12] at hle'
      omega
    have hco11' : hCodeg i' j' = 11 := by
      have hwt' := (lem_weight i' j' hij').2.2.2.mp hw48'
      rcases hwt' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
      · have hd := embedding_deg_le (G.addEdge v1 v2 hv12_ne) f' hinj' hadj' vA0
        rw [hfi', addEdge_deg_left G v1 v2 hv12_ne hv12_nadj, hv1II.1] at hd
        have hdA : hDeg vA0 = 38 := by unfold vA0; rw [hDeg_A]; simp
        omega
      · have hd := embedding_deg_le (G.addEdge v1 v2 hv12_ne) f' hinj' hadj' vB0
        rw [hfi', addEdge_deg_left G v1 v2 hv12_ne hv12_nadj, hv1II.1] at hd
        have hdB : hDeg vB0 = 38 := by unfold vB0; rw [hDeg_B]; simp
        omega
      · exact hCodeg_of_wt48_st i' j' hs ht
      · rw [hCodeg_symm]; exact hCodeg_of_wt48_st j' i' hs ht
    have hco_eq11 : gCodeg G v1 v2 = 11 := by omega
    have hsub_12 : ∀ w : Fin n, W w → G.adj v2 w → G.adj v1 w := by
      have hbv2 : fcard (List.finRange n) (fun w => W w ∧ G.adj v2 w) = 11 := by
        rw [bv_eq_codeg G u v2 hv2R, hv2II.2]
      have hsub_e : ∀ w, (G.adj v1 w ∧ G.adj v2 w) → (W w ∧ G.adj v2 w) := fun w ⟨h1, h2⟩ => ⟨hcn_subW w h1 h2, h2⟩
      intro w hWw hv2w
      by_cases h1 : G.adj v1 w
      · exact h1
      · exfalso
        have hdisj : ∀ x ∈ List.finRange n, ¬ ((G.adj v1 x ∧ G.adj v2 x) ∧ x = w) :=
          fun _ _ ⟨⟨ha, _⟩, he⟩ => h1 (he ▸ ha)
        have hu := fcard_disjoint_union (List.finRange n) (fun x => G.adj v1 x ∧ G.adj v2 x) (fun x => x = w) hdisj
        have hmono := fcard_mono (l := List.finRange n)
          (p := fun x => (G.adj v1 x ∧ G.adj v2 x) ∨ x = w) (q := fun x => W x ∧ G.adj v2 x)
          (fun x _ hx => by rcases hx with h | rfl; exact hsub_e x h; exact ⟨hWw, hv2w⟩)
        rw [fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n w)] at hu
        have hco_v : fcard (List.finRange n) (fun x => G.adj v1 x ∧ G.adj v2 x) = 11 := hco_eq11
        omega
    have hsub_21 : ∀ w : Fin n, W w → G.adj v1 w → G.adj v2 w := by
      intro w hWw hv1w
      by_cases h2 : G.adj v2 w
      · exact h2
      · exfalso
        have hdisj : ∀ x ∈ List.finRange n, ¬ ((G.adj v1 x ∧ G.adj v2 x) ∧ x = w) :=
          fun _ _ ⟨⟨_, hb⟩, he⟩ => h2 (he ▸ hb)
        have hu := fcard_disjoint_union (List.finRange n) (fun x => G.adj v1 x ∧ G.adj v2 x) (fun x => x = w) hdisj
        have hmono := fcard_mono (l := List.finRange n)
          (p := fun x => (G.adj v1 x ∧ G.adj v2 x) ∨ x = w) (q := fun x => W x ∧ G.adj v1 x)
          (fun x _ hx => by rcases hx with h | rfl; exact ⟨hcn_subW x h.1 h.2, h.1⟩; exact ⟨hWw, hv1w⟩)
        rw [fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n w)] at hu
        have hco_v : fcard (List.finRange n) (fun x => G.adj v1 x ∧ G.adj v2 x) = 11 := hco_eq11
        omega
    have hwt' := (lem_weight i' j' hij').2.2.2.mp hw48'
    rcases wt48_codeg11_cases i' j' hij' hwt' hco11' with ⟨hiS', hjT'⟩ | ⟨hjS', hiT'⟩
    · have hco_sym : gCodeg G v2 v1 = 11 := by rw [← hco_eq11]; exact fcard_congr (fun _ _ => And.comm)
      obtain ⟨z, hv1z, hzR, hdz⟩ :=
        typeII_pair_high_deg_in_R G u v2 v1 hv12_ne.symm hco_sym hsub_21
          f' hinj' (fun a b hab => by
            rcases hadj' a b hab with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
            · exact Or.inr (Or.inl h3))
          i' j' hiS' hjT' hfi' hfj'
      have hzT := hv1G.2 z hzR hv1z
      have hzII := hallII z hzR hzT
      have := hzII.1; omega
    · obtain ⟨z, hv2z, hzR, hdz⟩ :=
        typeII_pair_high_deg_in_R G u v1 v2 hv12_ne hco_eq11 hsub_12
          f' hinj' hadj' j' i' hjS' hiT' hfj' hfi'
      have hzT := hv2G.2 z hzR hv2z
      have hzII := hallII z hzR hzT
      have := hzII.1; omega

/-- Helper: if a duplicate-free list `L` is covered by `28`-cliques in `G - P` that are pairwise
    equal or disjoint, then `28 ∣ L.length`. -/
theorem dvd28_of_partition {n : Nat} (G : SGraph n) (P : List (Fin n))
    (hno_touch : ∀ M N : List (Fin n),
      IsCliqueList G M → M.length = 28 → ListsDisj M P →
      IsCliqueList G N → N.length = 28 → ListsDisj N P →
      (∃ x ∈ N, x ∉ M) → ListsDisj M N)
    (hcover : ∀ v : Fin n, v ∉ P → ∃ M : List (Fin n),
      v ∈ M ∧ IsCliqueList G M ∧ M.length = 28 ∧ ListsDisj M P) :
    ∀ k (L : List (Fin n)), L.length = k → L.Nodup →
      (∀ v ∈ L, v ∉ P) →
      (∀ M : List (Fin n), IsCliqueList G M → M.length = 28 → ListsDisj M P →
        (∃ v ∈ L, v ∈ M) → ∀ x ∈ M, x ∈ L) →
      28 ∣ L.length := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro L hlen hnd hLP hclosed
    cases L with
    | nil => exact ⟨0, rfl⟩
    | cons v vs =>
      have hvL : v ∈ v :: vs := List.mem_cons_self ..
      obtain ⟨M, hvM, hMcl, hMlen, hMP⟩ := hcover v (hLP v hvL)
      have hM_sub : ∀ x ∈ M, x ∈ v :: vs := hclosed M hMcl hMlen hMP ⟨v, hvL, hvM⟩
      let L' := (v :: vs).filter (fun x => decide (x ∉ M))
      have hL'_nd : L'.Nodup := nodup_filter _ _ hnd
      have hsum : L'.length + M.length = (v :: vs).length := by
        have h := fcard_add_compl (v :: vs) (fun x => x ∈ M)
        rw [fcard_mem_eq_length (v :: vs) M hnd hMcl.1 hM_sub] at h
        have hL'_eq : L'.length = fcard (v :: vs) (fun x => x ∉ M) := rfl
        omega
      have hL'_lt : L'.length < k := by rw [hMlen] at hsum; omega
      have hL'_P : ∀ w ∈ L', w ∉ P := fun w hw => hLP w (List.mem_filter.mp hw).1
      have hL'_cl : ∀ N : List (Fin n), IsCliqueList G N → N.length = 28 → ListsDisj N P →
          (∃ w ∈ L', w ∈ N) → ∀ x ∈ N, x ∈ L' := by
        intro N hNcl hNlen hNP ⟨w, hwL', hwN⟩ x hxN
        have hwL : w ∈ v :: vs := (List.mem_filter.mp hwL').1
        have hw_notM : w ∉ M := of_decide_eq_true (List.mem_filter.mp hwL').2
        have hxL : x ∈ v :: vs := hclosed N hNcl hNlen hNP ⟨w, hwL, hwN⟩ x hxN
        have hdisjMN := hno_touch M N hMcl hMlen hMP hNcl hNlen hNP ⟨w, hwN, hw_notM⟩
        have hx_notM : x ∉ M := fun hxM => hdisjMN x hxM hxN
        exact List.mem_filter.mpr ⟨hxL, decide_eq_true hx_notM⟩
      obtain ⟨m, hm⟩ := ih L'.length hL'_lt L' rfl hL'_nd hL'_P hL'_cl
      exact ⟨m + 1, by rw [← hsum, hm, hMlen]; omega⟩

/-- Helper: Lemma 3.4 (`lem_I`): if every tight vertex in `R` has Type (I) and more than `56`
    vertices are good, then `n % 28 = 10`. -/
theorem lem_I {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (hsat : IsHSaturated G) (u : Fin n) (hmin : ∀ w : Fin n, gDeg G u ≤ gDeg G w)
    (hallI : ∀ v : Fin n, ¬ (v = u ∨ G.adj u v) →
      gDeg G v + gCodeg G u v = 47 → IsTypeI G u v)
    (hgt : 56 < fcard (List.finRange n)
      (fun v => (¬ (v = u ∨ G.adj u v) ∧ gDeg G v + gCodeg G u v = 47) ∧
                 ∀ z : Fin n, ¬ (z = u ∨ G.adj u z) → G.adj v z →
                  gDeg G z + gCodeg G u z = 47)) :
    n % 28 = 10 := by
  let W : Fin n → Prop := fun x => x = u ∨ G.adj u x
  let R : Fin n → Prop := fun x => ¬ W x
  let IsTight : Fin n → Prop := fun v => R v ∧ gDeg G v + gCodeg G u v = 47
  let IsGood : Fin n → Prop := fun v => IsTight v ∧ ∀ z : Fin n, R z → G.adj v z → gDeg G z + gCodeg G u z = 47
  -- Helper: each good vertex `v` yields an isolated 28-clique `Q(v)` in `R`, all of whose vertices are good.
  have mk_Q : ∀ v : Fin n, IsGood v →
      ∃ Q : List (Fin n),
        v ∈ Q ∧ Q.Nodup ∧ Q.length = 28 ∧
        (∀ w, w ∈ Q ↔ (w = v ∨ (R w ∧ G.adj v w))) ∧
        (∀ w ∈ Q, R w) ∧ IsCliqueList G Q ∧
        (∀ w ∈ Q, ∀ z : Fin n, R z → z ∉ Q → ¬ G.adj w z) ∧
        (∀ w ∈ Q, IsGood w) := by
    intro v hvG
    have hvR : R v := hvG.1.1
    have hvI : IsTypeI G u v := hallI v hvR hvG.1.2
    have huv : u ≠ v := fun he => hvR (Or.inl he.symm)
    have hnadj : ¬ G.adj u v := fun h => hvR (Or.inr h)
    obtain ⟨f, hinj, hadj⟩ := hsat.2 u v huv hnadj
    have hcl := typeI_neighborhood_cliques G hsat.1 u v huv hnadj hmin hvI f hinj hadj
    let Q := (List.finRange n).filter (fun w => decide (w = v ∨ (R w ∧ G.adj v w)))
    have hQnd : Q.Nodup := nodup_filter _ _ (nodup_finRange n)
    have hvQ : v ∈ Q := List.mem_filter.mpr ⟨mem_finRange n v, decide_eq_true (Or.inl rfl)⟩
    have hbv : fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj v w) = 10 := by
      rw [bv_eq_codeg G u v hvR, hvI.2.2]
    have hdR : fcard (List.finRange n) (fun w => R w ∧ G.adj v w) = 27 := by
      have hsp := deg_eq_bv_add_dR G u v
      have hdv := hvI.2.1
      change fcard (List.finRange n) (fun w => ¬ (w = u ∨ G.adj u w) ∧ G.adj v w) = 27
      omega
    have hQlen : Q.length = 28 := by
      have hdisj : ∀ w ∈ List.finRange n, ¬ (w = v ∧ (R w ∧ G.adj v w)) :=
        fun _ _ ⟨rfl, _, h⟩ => G.loopless _ h
      have hu := fcard_disjoint_union (List.finRange n) (fun w => w = v) (fun w => R w ∧ G.adj v w) hdisj
      rw [fcard_eq_one_of_nodup (nodup_finRange n) (mem_finRange n v), hdR] at hu
      exact hu
    have hQR : ∀ w ∈ Q, R w := by
      intro w hw
      rcases of_decide_eq_true (List.mem_filter.mp hw).2 with rfl | ⟨hwR, _⟩
      · exact hvR
      · exact hwR
    have hQcl : IsCliqueList G Q := by
      refine ⟨hQnd, ?_⟩
      intro x hx y hy hne
      rcases of_decide_eq_true (List.mem_filter.mp hx).2 with rfl | hxR
      · rcases of_decide_eq_true (List.mem_filter.mp hy).2 with rfl | hyR
        · exact absurd rfl hne
        · exact hyR.2
      · rcases of_decide_eq_true (List.mem_filter.mp hy).2 with rfl | hyR
        · exact G.symm _ _ hxR.2
        · exact hcl.2 x y hxR hyR hne
    have hQdR : ∀ w ∈ Q, fcard (List.finRange n) (fun z => ¬ (z = u ∨ G.adj u z) ∧ G.adj w z) ≤ Q.length - 1 := by
      intro w hw
      have hwT : gDeg G w + gCodeg G u w = 47 := by
        rcases of_decide_eq_true (List.mem_filter.mp hw).2 with rfl | ⟨hwR, hvw⟩
        · exact hvG.1.2
        · exact hvG.2 w hwR hvw
      have hwI := hallI w (hQR w hw) hwT
      have hbw : fcard (List.finRange n) (fun z => (z = u ∨ G.adj u z) ∧ G.adj w z) = 10 := by
        rw [bv_eq_codeg G u w (hQR w hw), hwI.2.2]
      have hsp := deg_eq_bv_add_dR G u w
      have hdw := hwI.2.1
      rw [hQlen]; omega
    have hQiso := clique_isolated_in_R G u Q hQnd hQR hQcl.2 hQdR
    have hQgood : ∀ w ∈ Q, IsGood w := by
      intro w hw
      have hwT : gDeg G w + gCodeg G u w = 47 := by
        rcases of_decide_eq_true (List.mem_filter.mp hw).2 with rfl | ⟨hwR, hvw⟩
        · exact hvG.1.2
        · exact hvG.2 w hwR hvw
      refine ⟨⟨hQR w hw, hwT⟩, ?_⟩
      intro z hzR hwz
      have hzQ : z ∈ Q := by
        by_cases hmem : z ∈ Q
        · exact hmem
        · exact absurd hwz (hQiso w hw z hzR hmem)
      rcases of_decide_eq_true (List.mem_filter.mp hzQ).2 with rfl | ⟨hzR', hvz⟩
      · exact hvG.1.2
      · exact hvG.2 z hzR' hvz
    have hQmem : ∀ w, w ∈ Q ↔ (w = v ∨ (R w ∧ G.adj v w)) := by
      intro w; simp only [Q, List.mem_filter, mem_finRange, true_and, decide_eq_true_iff]
    exact ⟨Q, hvQ, hQnd, hQlen, hQmem, hQR, hQcl, hQiso, hQgood⟩
  -- Pick 3 disjoint isolated 28-clique components Q1, Q2, Q3 in R.
  obtain ⟨v1, _, hv1G⟩ := (fcard_pos_iff (List.finRange n) IsGood).mp (Nat.lt_of_le_of_lt (Nat.zero_le 56) hgt)
  obtain ⟨Q1, hv1Q1, hQ1nd, hQ1len, hQ1mem, hQ1R, hQ1cl, hQ1iso, hQ1good⟩ := mk_Q v1 hv1G
  obtain ⟨v2, _, hv2G, hv2_notQ1⟩ :=
    exists_of_fcard_gt (List.finRange n) IsGood (fun w => w ∈ Q1)
      (by rw [fcard_mem_eq_length (List.finRange n) Q1 (nodup_finRange n) hQ1nd (fun x _ => mem_finRange n x), hQ1len]
          exact Nat.lt_of_lt_of_le (by omega : 28 < 57) hgt)
  obtain ⟨Q2, hv2Q2, hQ2nd, hQ2len, _, hQ2R, hQ2cl, hQ2iso, hQ2good⟩ := mk_Q v2 hv2G
  have hQ12 : ListsDisj Q1 Q2 := by
    intro x hx1 hx2
    by_cases he : x = v2
    · exact hv2_notQ1 (he ▸ hx1)
    · exact hQ1iso x hx1 v2 (hQ2R v2 hv2Q2) hv2_notQ1 (hQ2cl.2 x hx2 v2 hv2Q2 he)
  have hQ12_card : fcard (List.finRange n) (fun w => w ∈ Q1 ∨ w ∈ Q2) = 56 := by
    have hdisj : ∀ w ∈ List.finRange n, ¬ (w ∈ Q1 ∧ w ∈ Q2) := fun w _ ⟨h1, h2⟩ => hQ12 w h1 h2
    have hu := fcard_disjoint_union (List.finRange n) (fun w => w ∈ Q1) (fun w => w ∈ Q2) hdisj
    rw [fcard_mem_eq_length (List.finRange n) Q1 (nodup_finRange n) hQ1nd (fun x _ => mem_finRange n x),
        fcard_mem_eq_length (List.finRange n) Q2 (nodup_finRange n) hQ2nd (fun x _ => mem_finRange n x),
        hQ1len, hQ2len] at hu
    exact hu
  obtain ⟨v3, _, hv3G, hv3_notQ12⟩ :=
    exists_of_fcard_gt (List.finRange n) IsGood (fun w => w ∈ Q1 ∨ w ∈ Q2)
      (by rw [hQ12_card]; exact hgt)
  obtain ⟨Q3, hv3Q3, hQ3nd, hQ3len, _, hQ3R, hQ3cl, hQ3iso, hQ3good⟩ := mk_Q v3 hv3G
  have hv3_notQ1 : v3 ∉ Q1 := fun h => hv3_notQ12 (Or.inl h)
  have hv3_notQ2 : v3 ∉ Q2 := fun h => hv3_notQ12 (Or.inr h)
  have hQ13 : ListsDisj Q1 Q3 := by
    intro x hx1 hx3
    by_cases he : x = v3
    · exact hv3_notQ1 (he ▸ hx1)
    · exact hQ1iso x hx1 v3 (hQ3R v3 hv3Q3) hv3_notQ1 (hQ3cl.2 x hx3 v3 hv3Q3 he)
  have hQ23 : ListsDisj Q2 Q3 := by
    intro x hx2 hx3
    by_cases he : x = v3
    · exact hv3_notQ2 (he ▸ hx2)
    · exact hQ2iso x hx2 v3 (hQ3R v3 hv3Q3) hv3_notQ2 (hQ3cl.2 x hx3 v3 hv3Q3 he)
  -- Helper: any two nonadjacent vertices in distinct components share the exact same neighborhood in W.
  have same_W_nbrs : ∀ x y : Fin n, IsGood x → IsGood y → x ≠ y → ¬ G.adj x y →
      (∀ w : Fin n, G.adj x w → G.adj y w → W w) →
      ∀ p : Fin n, (W p ∧ G.adj x p) ↔ (W p ∧ G.adj y p) := by
    intro x y hxG hyG hxy hnxy hcnW
    have hxI := hallI x hxG.1.1 hxG.1.2
    have hyI := hallI y hyG.1.1 hyG.1.2
    have hbx : fcard (List.finRange n) (fun w => W w ∧ G.adj x w) = 10 := by
      rw [bv_eq_codeg G u x hxG.1.1, hxI.2.2]
    have hby : fcard (List.finRange n) (fun w => W w ∧ G.adj y w) = 10 := by
      rw [bv_eq_codeg G u y hyG.1.1, hyI.2.2]
    have hco_le : gCodeg G x y ≤ 10 := by
      rw [← hbx]; unfold gCodeg; apply fcard_mono
      intro w _ ⟨h1, h2⟩; exact ⟨hcnW w h1 h2, h1⟩
    obtain ⟨f, hinj, hadj⟩ := hsat.2 x y hxy hnxy
    obtain ⟨i, j, hij, hfi, hfj, _, hc, _, _⟩ := saturated_pair_eq G hsat.1 x y hxy hnxy f hinj hadj
    have h10_le := (lem_weight i j hij).1
    have h10 : hCodeg i j = 10 := by omega
    have hco_eq10 : gCodeg G x y = 10 := by omega
    have hab := (lem_weight i j hij).2.1.mp h10
    have hS_sub : ∀ s : HVert, isS s = true → G.adj x (f s) ∧ G.adj y (f s) := by
      intro s hs
      have hsi : hAdj i s := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, hAdj, hAdjB, vA0, vB0] at hs ⊢)
      have hsj : hAdj j s := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, hAdj, hAdjB, vA0, vB0] at hs ⊢)
      have hne_x : f s ≠ x := fun he => by
        have := hinj s i (he.trans hfi.symm)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, vA0, vB0] at hs this)
      have hne_y : f s ≠ y := fun he => by
        have := hinj s j (he.trans hfj.symm)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, vA0, vB0] at hs this)
      exact ⟨by rw [← hfi]; exact image_clique_in_G G x y hxy f hinj hadj i s hsi (fun ⟨_, h⟩ => hne_y h) (fun ⟨h, _⟩ => hxy (hfi ▸ h)),
             by rw [← hfj]; exact image_clique_in_G G x y hxy f hinj hadj j s hsj (fun ⟨h, _⟩ => hxy.symm (hfj ▸ h)) (fun ⟨_, h⟩ => hne_x h)⟩
    have hexh_x := image_exhausts_fin f hinj (fun s => isS s = true) (fun w => W w ∧ G.adj x w)
      (fun s hs => ⟨hcnW (f s) (hS_sub s hs).1 (hS_sub s hs).2, (hS_sub s hs).1⟩)
      (by rw [fcard_isS, hbx])
    have hexh_y := image_exhausts_fin f hinj (fun s => isS s = true) (fun w => W w ∧ G.adj y w)
      (fun s hs => ⟨hcnW (f s) (hS_sub s hs).1 (hS_sub s hs).2, (hS_sub s hs).2⟩)
      (by rw [fcard_isS, hby])
    intro p
    constructor
    · intro hp; obtain ⟨s, hs, hfs⟩ := hexh_x p hp
      exact ⟨hp.1, hfs ▸ (hS_sub s hs).2⟩
    · intro hp; obtain ⟨s, hs, hfs⟩ := hexh_y p hp
      exact ⟨hp.1, hfs ▸ (hS_sub s hs).1⟩
  -- Let P = N(v1) ∩ W (size 10).
  let P : List (Fin n) := (List.finRange n).filter (fun w => decide (W w ∧ G.adj v1 w))
  have hPnd : P.Nodup := nodup_filter _ _ (nodup_finRange n)
  have hPlen : P.length = 10 := by
    have hv1I := hallI v1 hv1G.1.1 hv1G.1.2
    change fcard (List.finRange n) (fun w => W w ∧ G.adj v1 w) = 10
    rw [bv_eq_codeg G u v1 hv1G.1.1, hv1I.2.2]
  have hPW : ∀ p ∈ P, W p := fun p hp => (of_decide_eq_true (List.mem_filter.mp hp).2).1
  have hP_v1 : ∀ p : Fin n, p ∈ P ↔ (W p ∧ G.adj v1 p) := by
    intro p; simp only [P, List.mem_filter, mem_finRange, true_and, decide_eq_true_iff]
  have hP_Q1 : ∀ q ∈ Q1, ∀ p : Fin n, p ∈ P ↔ (W p ∧ G.adj q p) := by
    intro q hq p
    have hq_notQ2 : q ∉ Q2 := fun h => hQ12 q hq h
    have hn12 : ¬ G.adj v1 v2 := hQ1iso v1 hv1Q1 v2 (hQ2R v2 hv2Q2) hv2_notQ1
    have hnq2 : ¬ G.adj q v2 := hQ1iso q hq v2 (hQ2R v2 hv2Q2) hv2_notQ1
    have hcn12 : ∀ w, G.adj v1 w → G.adj v2 w → W w := by
      intro w h1 h2
      by_cases hw : W w
      · exact hw
      · exact absurd (G.symm _ _ h2) (hQ1iso w ((hQ1mem w).mpr (Or.inr ⟨hw, h1⟩)) v2 (hQ2R v2 hv2Q2) hv2_notQ1)
    have hcnq2 : ∀ w, G.adj q w → G.adj v2 w → W w := by
      intro w h1 h2
      by_cases hw : W w
      · exact hw
      · exact absurd h1 (hQ1iso q hq w hw (fun hwQ1 => hQ1iso w hwQ1 v2 (hQ2R v2 hv2Q2) hv2_notQ1 (G.symm _ _ h2)))
    have h1 := same_W_nbrs v1 v2 hv1G (hQ2good v2 hv2Q2) (fun he => hv2_notQ1 (he ▸ hv1Q1)) hn12 hcn12 p
    have h2 := same_W_nbrs q v2 (hQ1good q hq) (hQ2good v2 hv2Q2) (fun he => hv2_notQ1 (he ▸ hq)) hnq2 hcnq2 p
    rw [hP_v1]; exact h1.trans h2.symm
  have hP_Q2 : ∀ q ∈ Q2, ∀ p : Fin n, p ∈ P ↔ (W p ∧ G.adj q p) := by
    intro q hq p
    have hnq1 : ¬ G.adj v1 q := hQ1iso v1 hv1Q1 q (hQ2R q hq) (fun h => hQ12 q h hq)
    have hcn1q : ∀ w, G.adj v1 w → G.adj q w → W w := by
      intro w h1 h2
      by_cases hw : W w
      · exact hw
      · exact absurd (G.symm _ _ h2) (hQ1iso w ((hQ1mem w).mpr (Or.inr ⟨hw, h1⟩)) q (hQ2R q hq) (fun h => hQ12 q h hq))
    rw [hP_v1]
    exact same_W_nbrs v1 q hv1G (hQ2good q hq) (fun he => hQ12 v1 hv1Q1 (he ▸ hq)) hnq1 hcn1q p
  have hP_Q3 : ∀ q ∈ Q3, ∀ p : Fin n, p ∈ P ↔ (W p ∧ G.adj q p) := by
    intro q hq p
    have hnq1 : ¬ G.adj v1 q := hQ1iso v1 hv1Q1 q (hQ3R q hq) (fun h => hQ13 q h hq)
    have hcn1q : ∀ w, G.adj v1 w → G.adj q w → W w := by
      intro w h1 h2
      by_cases hw : W w
      · exact hw
      · exact absurd (G.symm _ _ h2) (hQ1iso w ((hQ1mem w).mpr (Or.inr ⟨hw, h1⟩)) q (hQ3R q hq) (fun h => hQ13 q h hq))
    rw [hP_v1]
    exact same_W_nbrs v1 q hv1G (hQ3good q hq) (fun he => hQ13 v1 hv1Q1 (he ▸ hq)) hnq1 hcn1q p
  have hQ1_isoP : IsIso28In G P Q1 := by
    refine ⟨hQ1cl, hQ1len, fun x hx hp => hQ1R x hx (hPW x hp), ?_⟩
    intro q hq v hvP hvQ1 hqv
    by_cases hvW : W v
    · exact hvP ((hP_Q1 q hq v).mpr ⟨hvW, hqv⟩)
    · exact hQ1iso q hq v hvW hvQ1 hqv
  have hQ2_isoP : IsIso28In G P Q2 := by
    refine ⟨hQ2cl, hQ2len, fun x hx hp => hQ2R x hx (hPW x hp), ?_⟩
    intro q hq v hvP hvQ2 hqv
    by_cases hvW : W v
    · exact hvP ((hP_Q2 q hq v).mpr ⟨hvW, hqv⟩)
    · exact hQ2iso q hq v hvW hvQ2 hqv
  have hQ3_isoP : IsIso28In G P Q3 := by
    refine ⟨hQ3cl, hQ3len, fun x hx hp => hQ3R x hx (hPW x hp), ?_⟩
    intro q hq v hvP hvQ3 hqv
    by_cases hvW : W v
    · exact hvP ((hP_Q3 q hq v).mpr ⟨hvW, hqv⟩)
    · exact hQ3iso q hq v hvW hvQ3 hqv
  -- Every vertex v ∉ P is adjacent to all of P and lies in a 28-clique in G - P.
  have hv_all_and_cover : ∀ v : Fin n, v ∉ P →
      (∀ p ∈ P, G.adj p v) ∧
      (∃ M : List (Fin n), v ∈ M ∧ IsCliqueList G M ∧ M.length = 28 ∧ ListsDisj M P) := by
    intro v hvP
    by_cases hvQ1 : v ∈ Q1
    · exact ⟨fun p hp => G.symm _ _ ((hP_Q1 v hvQ1 p).mp hp).2, ⟨Q1, hvQ1, hQ1cl, hQ1len, hQ1_isoP.2.2.1⟩⟩
    · have hv1v : v1 ≠ v := fun he => hvQ1 (he ▸ hv1Q1)
      have hnv1v : ¬ G.adj v1 v := hQ1_isoP.2.2.2 v1 hv1Q1 v hvP hvQ1
      have hcn_subP : ∀ w : Fin n, G.adj v1 w → G.adj v w → w ∈ P := by
        intro w h1 h2
        by_cases hwP : w ∈ P
        · exact hwP
        · exfalso
          by_cases hwQ1 : w ∈ Q1
          · exact hQ1_isoP.2.2.2 w hwQ1 v hvP hvQ1 (G.symm _ _ h2)
          · exact hQ1_isoP.2.2.2 v1 hv1Q1 w hwP hwQ1 h1
      have hco_le : gCodeg G v1 v ≤ 10 := by
        rw [← hPlen, ← fcard_mem_eq_length (List.finRange n) P (nodup_finRange n) hPnd (fun x _ => mem_finRange n x)]
        unfold gCodeg; apply fcard_mono
        intro w _ ⟨h1, h2⟩; exact hcn_subP w h1 h2
      obtain ⟨f, hinj, hadj⟩ := hsat.2 v1 v hv1v hnv1v
      obtain ⟨i, j, hij, hfi, hfj, _, hc, _, _⟩ := saturated_pair_eq G hsat.1 v1 v hv1v hnv1v f hinj hadj
      have h10_le := (lem_weight i j hij).1
      have h10 : hCodeg i j = 10 := by omega
      have hco_eq10 : gCodeg G v1 v = 10 := by omega
      have hab := (lem_weight i j hij).2.1.mp h10
      have hS_sub : ∀ s : HVert, isS s = true → G.adj v1 (f s) ∧ G.adj v (f s) := by
        intro s hs
        have hsi : hAdj i s := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, hAdj, hAdjB, vA0, vB0] at hs ⊢)
        have hsj : hAdj j s := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, hAdj, hAdjB, vA0, vB0] at hs ⊢)
        have hne_1 : f s ≠ v1 := fun he => by
          have := hinj s i (he.trans hfi.symm)
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, vA0, vB0] at hs this)
        have hne_v : f s ≠ v := fun he => by
          have := hinj s j (he.trans hfj.symm)
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases s <;> simp [isS, vA0, vB0] at hs this)
        exact ⟨by rw [← hfi]; exact image_clique_in_G G v1 v hv1v f hinj hadj i s hsi (fun ⟨_, h⟩ => hne_v h) (fun ⟨h, _⟩ => hv1v (hfi ▸ h)),
               by rw [← hfj]; exact image_clique_in_G G v1 v hv1v f hinj hadj j s hsj (fun ⟨h, _⟩ => hv1v.symm (hfj ▸ h)) (fun ⟨_, h⟩ => hne_1 h)⟩
      have hexh_P := image_exhausts_fin f hinj (fun s => isS s = true) (fun w => w ∈ P)
        (fun s hs => hcn_subP (f s) (hS_sub s hs).1 (hS_sub s hs).2)
        (by rw [fcard_isS, fcard_mem_eq_length (List.finRange n) P (nodup_finRange n) hPnd (fun x _ => mem_finRange n x), hPlen])
      have hPv : ∀ p ∈ P, G.adj p v := by
        intro p hp; obtain ⟨s, hs, hfs⟩ := hexh_P p hp
        exact G.symm _ _ (hfs ▸ (hS_sub s hs).2)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let M := (List.finRange 28).map (fun k => f (.inB k))
        have nodup_map_inj : ∀ (l : List (Fin 28)) (g : Fin 28 → Fin n), l.Nodup → (∀ a b, g a = g b → a = b) → (l.map g).Nodup := by
          intro l g hl hgi; induction l with
          | nil => exact List.nodup_nil
          | cons a as ih =>
            rcases List.nodup_cons.mp hl with ⟨ha, has⟩
            refine List.nodup_cons.mpr ⟨?_, ih has⟩
            intro hm; obtain ⟨b, hb, hgb⟩ := List.mem_map.mp hm
            exact ha (hgi b a hgb ▸ hb)
        have hMnd : M.Nodup := nodup_map_inj (List.finRange 28) (fun k => f (.inB k)) (nodup_finRange 28) (fun a b h => by injection (hinj _ _ h))
        have hvM : v ∈ M := by rw [← hfj]; exact List.mem_map.mpr ⟨⟨0, by omega⟩, mem_finRange 28 _, rfl⟩
        have hMlen : M.length = 28 := by simp [M]
        have hMP : ListsDisj M P := by
          intro x hx hp
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨s, hs, hfs⟩ := hexh_P (f (.inB k)) hp
          have := hinj s (.inB k) hfs
          cases s <;> simp [isS] at hs this
        have hMcl : IsCliqueList G M := by
          refine ⟨hMnd, ?_⟩
          intro x hx y hy hne
          obtain ⟨k1, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨k2, _, rfl⟩ := List.mem_map.mp hy
          have hk : k1 ≠ k2 := fun h => hne (by rw [h])
          have hne_1 : f (.inB k1) ≠ v1 := fun h => by
            have := hinj (.inB k1) vA0 (h.trans hfi.symm); cases this
          have hne_2 : f (.inB k2) ≠ v1 := fun h => by
            have := hinj (.inB k2) vA0 (h.trans hfi.symm); cases this
          exact image_clique_in_G G v1 v hv1v f hinj hadj (.inB k1) (.inB k2) (by simp [hAdj, hAdjB]; exact hk)
            (fun ⟨h, _⟩ => hne_1 h) (fun ⟨_, h⟩ => hne_2 h)
        exact ⟨hPv, ⟨M, hvM, hMcl, hMlen, hMP⟩⟩
      · let M := (List.finRange 28).map (fun k => f (.inA k))
        have nodup_map_inj : ∀ (l : List (Fin 28)) (g : Fin 28 → Fin n), l.Nodup → (∀ a b, g a = g b → a = b) → (l.map g).Nodup := by
          intro l g hl hgi; induction l with
          | nil => exact List.nodup_nil
          | cons a as ih =>
            rcases List.nodup_cons.mp hl with ⟨ha, has⟩
            refine List.nodup_cons.mpr ⟨?_, ih has⟩
            intro hm; obtain ⟨b, hb, hgb⟩ := List.mem_map.mp hm
            exact ha (hgi b a hgb ▸ hb)
        have hMnd : M.Nodup := nodup_map_inj (List.finRange 28) (fun k => f (.inA k)) (nodup_finRange 28) (fun a b h => by injection (hinj _ _ h))
        have hvM : v ∈ M := by rw [← hfj]; exact List.mem_map.mpr ⟨⟨0, by omega⟩, mem_finRange 28 _, rfl⟩
        have hMlen : M.length = 28 := by simp [M]
        have hMP : ListsDisj M P := by
          intro x hx hp
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨s, hs, hfs⟩ := hexh_P (f (.inA k)) hp
          have := hinj s (.inA k) hfs
          cases s <;> simp [isS] at hs this
        have hMcl : IsCliqueList G M := by
          refine ⟨hMnd, ?_⟩
          intro x hx y hy hne
          obtain ⟨k1, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨k2, _, rfl⟩ := List.mem_map.mp hy
          have hk : k1 ≠ k2 := fun h => hne (by rw [h])
          have hne_1 : f (.inA k1) ≠ v1 := fun h => by
            have := hinj (.inA k1) vB0 (h.trans hfi.symm); cases this
          have hne_2 : f (.inA k2) ≠ v1 := fun h => by
            have := hinj (.inA k2) vB0 (h.trans hfi.symm); cases this
          exact image_clique_in_G G v1 v hv1v f hinj hadj (.inA k1) (.inA k2) (by simp [hAdj, hAdjB]; exact hk)
            (fun ⟨h, _⟩ => hne_1 h) (fun ⟨_, h⟩ => hne_2 h)
        exact ⟨hPv, ⟨M, hvM, hMcl, hMlen, hMP⟩⟩
  have hPuniv : ∀ p ∈ P, ∀ v : Fin n, v ≠ p → G.adj p v := by
    intro p hp v hvp
    by_cases hvP : v ∈ P
    · have hcl1 := typeI_neighborhood_cliques G hsat.1 u v1 (fun he => hv1G.1.1 (Or.inl he.symm))
        (fun h => hv1G.1.1 (Or.inr h)) hmin (hallI v1 hv1G.1.1 hv1G.1.2)
      obtain ⟨f1, hinj1, hadj1⟩ := hsat.2 u v1 (fun he => hv1G.1.1 (Or.inl he.symm)) (fun h => hv1G.1.1 (Or.inr h))
      exact (hcl1 f1 hinj1 hadj1).1 p v ((hP_v1 p).mp hp) ((hP_v1 v).mp hvP) hvp.symm
    · exact (hv_all_and_cover v hvP).1 p hp
  have hno_touch := fun M N hM hMlen hMP hN hNlen hNP hne =>
    (lem_cover_no_touch G hsat.1 P hPnd hPlen hPuniv Q1 Q2 Q3 hQ1_isoP hQ2_isoP hQ3_isoP
      hQ12 hQ13 hQ23 M N hM hMlen hMP hN hNlen hNP hne).1
  let L0 := (List.finRange n).filter (fun x => decide (x ∉ P))
  have hL0nd : L0.Nodup := nodup_filter _ _ (nodup_finRange n)
  have hL0len : L0.length + 10 = n := by
    have h := fcard_add_compl (List.finRange n) (fun x => x ∈ P)
    rw [fcard_mem_eq_length (List.finRange n) P (nodup_finRange n) hPnd (fun x _ => mem_finRange n x),
        hPlen, List.length_finRange] at h
    have hL0_eq : L0.length = fcard (List.finRange n) (fun x => x ∉ P) := rfl
    omega
  have hdvd : 28 ∣ L0.length := dvd28_of_partition G P hno_touch (fun v hv => (hv_all_and_cover v hv).2)
    L0.length L0 rfl hL0nd
    (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2)
    (fun M _ _ hMP _ x hxM => List.mem_filter.mpr ⟨mem_finRange n x, decide_eq_true (hMP x hxM)⟩)
  obtain ⟨m, hm⟩ := hdvd
  omega

/-- Main Gap Bound (Theorem 1.1 of arXiv:2612.41430): every `H`-saturated graph `G` on `n`
    vertices with `n % 28 ≠ 10` satisfies `1364 * n ≤ 29 * twoEdges G + 65528`. -/
theorem tuza_gap_bound {n : Nat} (G : SGraph n) [DecidableRel G.adj]
    (hsat : IsHSaturated G) (hmod : n % 28 ≠ 10) :
    1364 * n ≤ 29 * twoEdges G + 65528 := by
  by_cases hn : n = 0
  · subst hn; omega
  · have hne : List.finRange n ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    obtain ⟨u, _, hmin'⟩ := exists_min_deg_list (List.finRange n) hne (gDeg G)
    have hmin : ∀ w : Fin n, gDeg G u ≤ gDeg G w := fun w => hmin' w (mem_finRange n w)
    let IsGoodBv : Fin n → Prop := fun v =>
      (¬ (v = u ∨ G.adj u v) ∧
        gDeg G v + fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj v w) = 47) ∧
      ∀ z : Fin n, ¬ (z = u ∨ G.adj u z) → G.adj v z →
        gDeg G z + fcard (List.finRange n) (fun w => (w = u ∨ G.adj u w) ∧ G.adj z w) = 47
    let IsGoodCo : Fin n → Prop := fun v =>
      (¬ (v = u ∨ G.adj u v) ∧ gDeg G v + gCodeg G u v = 47) ∧
      ∀ z : Fin n, ¬ (z = u ∨ G.adj u z) → G.adj v z → gDeg G z + gCodeg G u z = 47
    have hgood_eq : fcard (List.finRange n) IsGoodBv = fcard (List.finRange n) IsGoodCo := by
      apply fcard_congr
      intro v _
      constructor
      · rintro ⟨⟨hvR, hvt⟩, hvn⟩
        rw [bv_eq_codeg G u v hvR] at hvt
        exact ⟨⟨hvR, hvt⟩, fun z hzR hvz => by rw [← bv_eq_codeg G u z hzR]; exact hvn z hzR hvz⟩
      · rintro ⟨⟨hvR, hvt⟩, hvn⟩
        rw [← bv_eq_codeg G u v hvR] at hvt
        exact ⟨⟨hvR, hvt⟩, fun z hzR hvz => by rw [bv_eq_codeg G u z hzR]; exact hvn z hzR hvz⟩
    have hgood_le : fcard (List.finRange n) IsGoodCo ≤ 56 := by
      by_cases hex : ∃ v : Fin n, ¬ (v = u ∨ G.adj u v) ∧ gDeg G v + gCodeg G u v = 47
      · obtain ⟨v0, hv0R, hv0T⟩ := hex
        have huv0 : u ≠ v0 := fun he => hv0R (Or.inl he.symm)
        have hnadj0 : ¬ G.adj u v0 := fun h => hv0R (Or.inr h)
        obtain ⟨f0, hinj0, hadj0⟩ := hsat.2 u v0 huv0 hnadj0
        rcases lem_types_one G hsat.1 u v0 huv0 hnadj0 hmin hv0T f0 hinj0 hadj0 with hI0 | hII0
        · have hallI : ∀ v : Fin n, ¬ (v = u ∨ G.adj u v) → gDeg G v + gCodeg G u v = 47 → IsTypeI G u v := by
            intro v hvR hvT
            have huv : u ≠ v := fun he => hvR (Or.inl he.symm)
            have hnadj : ¬ G.adj u v := fun h => hvR (Or.inr h)
            obtain ⟨f, hinj, hadj⟩ := hsat.2 u v huv hnadj
            rcases lem_types_one G hsat.1 u v huv hnadj hmin hvT f hinj hadj with hI | hII
            · exact hI
            · exact absurd (lem_types_exclusive G u v0 v hmin hI0 hII) id
          by_cases hgt : 56 < fcard (List.finRange n) IsGoodCo
          · exact absurd (lem_I G hsat u hmin hallI hgt) hmod
          · omega
        · have hallII : ∀ v : Fin n, ¬ (v = u ∨ G.adj u v) → gDeg G v + gCodeg G u v = 47 → IsTypeII G u v := by
            intro v hvR hvT
            have huv : u ≠ v := fun he => hvR (Or.inl he.symm)
            have hnadj : ¬ G.adj u v := fun h => hvR (Or.inr h)
            obtain ⟨f, hinj, hadj⟩ := hsat.2 u v huv hnadj
            rcases lem_types_one G hsat.1 u v huv hnadj hmin hvT f hinj hadj with hI | hII
            · exact absurd (lem_types_exclusive G u v v0 hmin hI hII0) id
            · exact hII
          have hle26 : fcard (List.finRange n) IsGoodCo ≤ 26 := lem_II G hsat u hmin hallII
          exact Nat.le_trans hle26 (by omega)
      · have hzero : fcard (List.finRange n) IsGoodCo = 0 :=
          (fcard_eq_zero_iff _ _).mpr (fun v _ hv => hex ⟨v, hv.1.1, hv.1.2⟩)
        omega
    exact tuza_gap_of_good_le_56 G hsat u hmin (by rw [hgood_eq]; exact hgood_le)

/-- Refutation of Tuza's saturation conjecture (Theorem 1.1 of arXiv:2612.41430):
    the ratio `sat(n, H) / n` does not converge to any rational limit `cNum / cDen`
    (with `0 < cDen`), quantified directly with `ε = 1 / 200` (since the gap between
    `liminf = 47/2` and `limsup ≥ 47/2 + 1/58` exceeds `2 * (1 / 200)`). -/
theorem tuza_saturation_not_converges (cNum cDen : Nat) (hcDen : 0 < cDen) :
    ¬ ∃ N : Nat, ∀ n : Nat, N ≤ n →
      (∃ (G : SGraph n) (_ : DecidableRel G.adj),
        IsHSaturated G ∧ 100 * cDen * twoEdges G ≤ (200 * cNum + cDen) * n) ∧
      (∀ (G : SGraph n) (_ : DecidableRel G.adj),
        IsHSaturated G → 200 * cNum * n ≤ (100 * twoEdges G + n) * cDen) := by
  rintro ⟨N, hN⟩
  let m : Nat := max N 6000
  have hm4 : 4 ≤ m := by omega
  let n1 : Nat := 10 + 28 * m
  let n2 : Nat := 11 + 28 * m
  have hn1 : N ≤ n1 := by omega
  have hn2 : N ≤ n2 := by omega
  obtain ⟨G1, dec1, hsat1, he1⟩ := tuza_upper_jm m hm4
  have hup := (hN n1 hn1).2 G1 dec1 hsat1
  rw [he1] at hup
  have hup' : 200 * cNum * n1 ≤ 4701 * cDen * n1 := by
    have h1 : 100 * (47 * n1 - 380) + n1 ≤ 4701 * n1 := by omega
    have h2 : (100 * (47 * n1 - 380) + n1) * cDen ≤ 4701 * n1 * cDen := Nat.mul_le_mul_right cDen h1
    have h3 : 4701 * n1 * cDen = 4701 * cDen * n1 := Nat.mul_right_comm 4701 n1 cDen
    rw [h3] at h2
    exact Nat.le_trans hup h2
  have hc_le : 200 * cNum ≤ 4701 * cDen := by
    have hn1_pos : 0 < n1 := by omega
    exact Nat.le_of_mul_le_mul_right hup' hn1_pos
  obtain ⟨G2, dec2, hsat2, hlo⟩ := (hN n2 hn2).1
  have hgap : 1364 * n2 ≤ 29 * twoEdges G2 + 65528 :=
    tuza_gap_bound G2 hsat2 (by omega)
  have h1 : 100 * cDen * (1364 * n2) ≤ 100 * cDen * (29 * twoEdges G2 + 65528) :=
    Nat.mul_le_mul_left (100 * cDen) hgap
  have h2 : 29 * (100 * cDen * twoEdges G2) ≤ 29 * ((200 * cNum + cDen) * n2) :=
    Nat.mul_le_mul_left 29 hlo
  have h3 : (200 * cNum + cDen) * n2 ≤ 4702 * cDen * n2 := by
    have : 200 * cNum + cDen ≤ 4702 * cDen := by omega
    exact Nat.mul_le_mul_right n2 this
  have h4 : 136400 * (cDen * n2) ≤ 136358 * (cDen * n2) + 6552800 * cDen := by
    calc 136400 * (cDen * n2)
        = (100 * 1364) * (cDen * n2) := rfl
      _ = 100 * (1364 * (cDen * n2)) := by rw [Nat.mul_assoc]
      _ = 100 * (cDen * (1364 * n2)) := by rw [Nat.mul_left_comm 1364 cDen n2]
      _ = 100 * cDen * (1364 * n2) := by rw [← Nat.mul_assoc]
      _ ≤ 100 * cDen * (29 * twoEdges G2 + 65528) := h1
      _ = 29 * (100 * cDen * twoEdges G2) + 6552800 * cDen := by
          rw [Nat.mul_add]
          congr 1
          · exact Nat.mul_left_comm (100 * cDen) 29 (twoEdges G2)
          · rw [Nat.mul_assoc, Nat.mul_comm cDen 65528, ← Nat.mul_assoc]
      _ ≤ 29 * ((200 * cNum + cDen) * n2) + 6552800 * cDen := Nat.add_le_add_right h2 _
      _ ≤ 29 * (4702 * cDen * n2) + 6552800 * cDen := Nat.add_le_add_right (Nat.mul_le_mul_left 29 h3) _
      _ = 136358 * (cDen * n2) + 6552800 * cDen := by
          rw [Nat.mul_assoc 4702 cDen n2, ← Nat.mul_assoc 29 4702 (cDen * n2)]
  have h5 : 42 * n2 * cDen ≤ 6552800 * cDen := by
    have : 42 * (cDen * n2) ≤ 6552800 * cDen := by omega
    calc 42 * n2 * cDen = 42 * (cDen * n2) := by rw [Nat.mul_assoc, Nat.mul_comm n2 cDen]
      _ ≤ 6552800 * cDen := this
  have h6 : 42 * n2 ≤ 6552800 := Nat.le_of_mul_le_mul_right h5 hcDen
  omega

end TuzaSaturation
