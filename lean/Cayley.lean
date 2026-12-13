import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! ### 1. Bidirectional path indices -/

set_option autoImplicit false

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess

variable {α : Type}

/-- A nonempty indexed path, with both directions of the index map. -/
structure Index (P : α → Prop) (L : α → α → Prop) (a b : α) where
  count : ℕ
  atRank : ℕ → α
  rank : α → ℕ
  pos : 0 < count
  fits : ∀ i, i < count → P (atRank i)
  whereIs : ∀ x, P x → rank x < count
  read : ∀ x, P x → atRank (rank x) = x
  write : ∀ i, i < count → rank (atRank i) = i
  first : atRank 0 = a
  last : atRank (count - 1) = b
  jump : ∀ i, i+1 < count → L (atRank i) (atRank (i+1))

variable {P : α → Prop} {L : α → α → Prop} {a b : α}

theorem Index.card [Fintype α] (u : Index P L a b) :
    u.count = (univ.filter P).card := by
  let f : Fin u.count ≃ ↥(univ.filter P) :=
    ⟨fun i => ⟨u.atRank i, mem_filter.mpr ⟨mem_univ _,u.fits _ i.isLt⟩⟩,
     fun x => ⟨u.rank x,u.whereIs _ (mem_filter.mp x.property).2⟩,
     fun i => Fin.ext (u.write _ i.isLt),
     fun x => Subtype.ext (u.read _ (mem_filter.mp x.property).2)⟩
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr f

end RandomAccess
end

/-! ### 2. Routing instructions -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type}

/-- The local routing instructions need only two parent lookups,
    one membership test, a block size, and a direction bit.  The tree
    specifies a recursion; it is not an array to be materialized. -/
inductive Plan (V : Type)
  | leaf (p : V → V)
  | fork (width : ℕ) (back : Bool) (x y : V) (U : Finset (V × V))
      (left right : Plan V)

namespace Plan

def count : Plan V → ℕ
  | leaf _ => 1
  | fork n _ _ _ _ _ _ => n

def good : Plan V → Prop
  | leaf _ => True
  | fork n _ _ _ _ l r => n = l.count + r.count ∧ l.good ∧ r.good

def depth : Plan V → ℕ
  | leaf _ => 0
  | fork _ _ _ _ _ l r => max l.depth r.depth + 1

def flip : Plan V → Plan V
  | leaf a => leaf a
  | fork n b x y U l r => fork n (!b) x y U l r

def look : Plan V → ℕ → (V → V)
  | leaf p, _ => p
  | fork n b _ _ _ l r, i =>
    let j := if b then n-1-i else i
    if j < l.count then l.look j else r.look (j-l.count)

def find : Plan V → (V → V) → ℕ
  | leaf _, _ => 0
  | fork n b x y U l r, p =>
    let i := if (p x,p y) ∈ U then l.find p else l.count + r.find p
    if b then n-1-i else i

@[simp] lemma count_flip (t : Plan V) : t.flip.count = t.count := by cases t <;> rfl
@[simp] lemma good_flip (t : Plan V) : t.flip.good = t.good := by cases t <;> rfl
@[simp] lemma depth_flip (t : Plan V) : t.flip.depth = t.depth := by cases t <;> rfl

lemma look_flip (t : Plan V) {i : ℕ} (hi : i < t.count) :
    t.flip.look i = t.look (t.count-1-i) := by
  cases t with
  | leaf => rfl
  | fork n b =>
    change i < n at hi
    cases b <;> simp [look,flip,count,show n-1-(n-1-i) = i by omega]

lemma find_flip (t : Plan V) (p : V → V) (h : t.good) :
    t.flip.find p = t.count-1-t.find p := by
  have bound : ∀ u : Plan V, u.good → u.find p < u.count := by
    intro u
    induction u with
    | leaf => exact fun _ => Nat.zero_lt_one
    | fork n b x y U l r left right =>
      intro g
      obtain ⟨e,g₁,g₂⟩ := g
      have hl := left g₁
      have hr := right g₂
      rw [count]; simp only [find]
      split_ifs <;> omega
  cases t with
  | leaf => rfl
  | fork n b x y U l r =>
    obtain ⟨e,g₁,g₂⟩ := h
    have hl := bound _ g₁
    have hr := bound _ g₂
    rw [count]; cases b <;> simp only [flip,find,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_true,if_false]; split_ifs <;> omega

end Plan

end RandomAccess
end

/-! ### 3. Strict potential for two-entry tests -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type} [Fintype V]

def marked (P : (V → V) → Prop) (x y : V) : Finset (V × V) :=
  univ.filter fun z => ∃ p, P p ∧ (p x,p y) = z

def potential (P : (V → V) → Prop) :=
  (univ.filter fun a : (V × V) × (V × V) => a.2 ∈ marked P a.1.1 a.1.2).card

def Split (P Q : (V → V) → Prop) :=
  ∃ x y : V, ∀ p q, P p → Q q → p x = q x → p y = q y → False

structure Fast {P : (V → V) → Prop} {L : (V → V) → (V → V) → Prop}
    {a b : V → V} (f : Index P L a b) (t : Plan V) : Prop where
  width : t.count = f.count
  correct : t.good
  routable : t.depth ≤ potential P
  reader : ∀ i, i < f.count → t.look i = f.atRank i
  writer : ∀ p, P p → t.find p = f.rank p

def Path (P : (V → V) → Prop) (L : (V → V) → (V → V) → Prop) (a b : V → V) :=
  ∃ f : Index P L a b, ∃ t : Plan V, Fast f t

variable {P Q R : (V → V) → Prop} {L : (V → V) → (V → V) → Prop}
  {a b c d : V → V}

lemma potential_le : potential P ≤ Fintype.card V ^ 4 := by
  unfold potential
  apply le_trans (card_le_univ _)
  simp only [Fintype.card_prod]
  exact le_of_eq (by ring)

lemma inserts {x y : V} {p : V → V} (hp : P p) : (p x,p y) ∈ marked P x y :=
  mem_filter.mpr ⟨mem_univ _,p,hp,rfl⟩

lemma separates {x y : V} (h : ∀ p q, P p → Q q → p x = q x → p y = q y → False)
    {q : V → V} (hq : Q q) : (q x,q y) ∉ marked P x y := by
  intro hm
  obtain ⟨p,hp,e⟩ := (mem_filter.mp hm).2
  exact h p q hp hq (Prod.mk.inj e).1 (Prod.mk.inj e).2

lemma progress (s : Split P Q) (cover : ∀ p, P p → R p)
    {q : V → V} (hq : Q q) (hr : R q) : potential P < potential R := by
  obtain ⟨x,y,H⟩ := s
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨p,hp,e⟩ := (mem_filter.mp (mem_filter.mp hz).2).2
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,p,cover p hp,e⟩⟩
  intro bad
  exact separates H hq (mem_filter.mp (bad (x:=((x,y),(q x,q y)))
    (mem_filter.mpr ⟨mem_univ _,inserts (x:=x) (y:=y) hr⟩))).2

end RandomAccess
end

/-! ### 4. Concatenation and reversal -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type} [Fintype V]
variable {P Q R : (V → V) → Prop} {L : (V → V) → (V → V) → Prop}
  {a b c d : V → V}

theorem Path.single (h : ∀ u, P u ↔ u = a) : Path P L a a := by
  exact ⟨⟨1,fun _ => a,fun _ => 0,by decide,fun _ _ => (h a).mpr rfl,
    fun _ _ => by decide,fun u hu => ((h u).mp hu).symm,
    fun i hi => by omega,rfl,rfl,fun i hi => by omega⟩,Plan.leaf a, rfl,trivial,Nat.zero_le _,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Path.rewrite (p : Path P L a b) (h : ∀ x, Q x ↔ P x) : Path Q L a b :=
  (show Q = P from funext fun x => propext (h x)).symm ▸ p

theorem Path.reverse (p : Path P L a b) (sym : ∀ x y, L x y → L y x) : Path P L b a := by
  obtain ⟨f,t,ht⟩ := p
  have hp := f.pos
  refine ⟨⟨f.count, fun i => f.atRank (f.count-1-i), fun u => f.count-1-f.rank u, hp,
    ?_,?_,?_,?_,?_,?_,?_⟩,t.flip,?_⟩
  · exact fun _ _ => f.fits _ (by omega)
  · intro u _; omega
  · intro u hu
    have := f.whereIs u hu
    rw [show f.count-1-(f.count-1-f.rank u)=f.rank u by omega]
    exact f.read u hu
  · intro i hi
    rw [f.write _ (by omega)]
    omega
  · exact f.last
  · simpa only [Nat.sub_self] using f.first
  · intro i hi
    apply sym
    have := f.jump (f.count-1-(i+1)) (by omega)
    rwa [show f.count-1-(i+1)+1=f.count-1-i by omega] at this
  refine ⟨t.count_flip.trans ht.width,t.good_flip.symm ▸ ht.correct,?_,?_,?_⟩
  · rw [Plan.depth_flip]; exact ht.routable
  · intro i hi
    change i < f.count at hi
    rw [t.look_flip (ht.width.symm ▸ hi),ht.width]
    exact ht.reader _ (by omega)
  intro z hz
  rw [t.find_flip _ ht.correct,ht.width,ht.writer _ hz]

theorem Path.cat (p : Path P L a b) (q : Path Q L c d) (step : L b c)
    (uni : ∀ x, R x ↔ P x ∨ Q x) (dis : ∀ x, P x → Q x → False) (sep : Split P Q) :
    Path R L a d := by
  obtain ⟨f,l,hl⟩ := p
  obtain ⟨g,r,hr⟩ := q
  obtain ⟨x,y,hs⟩ := sep
  have hf := f.pos
  have hg := g.pos
  refine ⟨⟨f.count+g.count, fun i =>
    if i < f.count then f.atRank i else g.atRank (i-f.count),
    fun u => if P u then f.rank u else f.count+g.rank u, by omega,
    ?_,?_,?_,?_,?_,?_,?_⟩,Plan.fork (f.count+g.count) false x y (marked P x y) l r,?_⟩
  · intro i hi
    apply (uni _).mpr
    split
    · exact Or.inl (f.fits i ‹_›)
    · exact Or.inr (g.fits _ (by omega))
  · intro x hx
    split
    · have := f.whereIs x ‹_›; omega
    · have := g.whereIs x ((uni x).mp hx |>.resolve_left ‹_›); omega
  · intro x hx
    by_cases h : P x
    · rw [if_pos h, if_pos (f.whereIs _ h), f.read _ h]
    · have hy := (uni x).mp hx |>.resolve_left h
      rw [if_neg h, if_neg (by omega : ¬f.count+g.rank x < f.count),
         Nat.add_sub_cancel_left, g.read _ hy]
  · intro i hi
    by_cases h : i < f.count
    · rw [if_pos h, if_pos (f.fits _ h), f.write _ h]
    · have hy : i-f.count < g.count := by omega
      have hn : ¬P (g.atRank (i-f.count)) := fun hP => dis _ hP (g.fits _ hy)
      rw [if_neg h, if_neg hn, g.write _ hy]; omega
  · simpa only [if_pos hf] using f.first
  · rw [if_neg (by omega : ¬f.count+g.count-1 < f.count),
      show f.count+g.count-1-f.count=g.count-1 by omega, g.last]
  · intro i hi
    by_cases h : i+1 < f.count
    · rw [if_pos (by omega : i < f.count),if_pos h]
      exact f.jump _ h
    rw [if_neg h]
    by_cases h' : i < f.count
    · rw [if_pos h',show i+1-f.count=0 by omega, g.first,show i=f.count-1 by omega,f.last]
      exact step
    · rw [if_neg h',show i+1-f.count=i-f.count+1 by omega]
      exact g.jump _ (by omega)

  refine ⟨rfl,⟨by rw [hl.width,hr.width],hl.correct,hr.correct⟩,?_,?_,?_⟩
  · have h1 := g.fits _ g.pos
    have h2 := f.fits _ f.pos
    have v : potential P < potential R :=
      progress ⟨x,y,hs⟩ (fun u hu => (uni u).mpr (.inl hu)) h1 ((uni _).mpr (.inr h1))
    have w : potential Q < potential R :=
      progress ⟨x,y,fun u v hu hv e1 e2 => hs v u hv hu e1.symm e2.symm⟩
        (fun u hu => (uni u).mpr (.inr hu)) h2 ((uni _).mpr (.inl h2))
    exact max_lt (hl.routable.trans_lt v) (hr.routable.trans_lt w)
  · intro i hi
    change i < f.count+g.count at hi
    simp only [Plan.look,Bool.false_eq_true,if_false,hl.width]
    by_cases h : i < f.count
    · rw [if_pos h,if_pos h,hl.reader i h]
    rw [if_neg h,if_neg h,hr.reader _ (by omega)]
  intro z hz
  simp only [Plan.find,Bool.false_eq_true,if_false,hl.width]
  by_cases h : P z
  · rw [if_pos h,if_pos (inserts h),hl.writer _ h]
  have h' := (uni _).mp hz |>.resolve_left h
  rw [if_neg h,if_neg (separates hs h'),hr.writer _ h']

end RandomAccess
end

/-! ### 5. Compressed parent arrays -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess

variable {V : Type}

def Change (f g : V → V) : Prop :=
  ∃ x, f x ≠ g x ∧ ∀ y, y ≠ x → f y = g y

theorem symmChange (f g : V → V) (h : Change f g) : Change g f := by
  obtain ⟨x,hx,hh⟩ := h
  exact ⟨x,Ne.symm hx,fun y hy => (hh y hy).symm⟩

/-- Each active component has one free outgoing pointer. A label whose
    colour is not active lies in the exterior (the root component). -/
structure Node (V : Type) where
  A : Finset V
  col : V → V
  old : V → V
  fixed : ∀ x ∈ A, col x = x

namespace Node
variable (d : Node V)

def ok (p : V → V) : Prop :=
  (∀ x, x ∉ d.A → p x = d.old x) ∧
  ∀ S ⊆ d.A, S.Nonempty → ∃ x ∈ S, d.col (p x) ∉ S

def down (x u : V) : Node V where
  A := d.A.erase x
  col a := if d.col a = x then d.col u else d.col a
  old a := if a = x then u else d.old a
  fixed a ha := by
    obtain ⟨hn,hm⟩ := mem_erase.mp ha
    simp [d.fixed a hm, hn]

def make (h : V → V) : V → V := fun i => if i ∈ d.A then h i else d.old i
def fill (c : V) := d.make (fun _ => c)
def star (x r : V) := d.make (fun i => if i = x then r else x)

@[simp] lemma make_in {i : V} (hi : i ∈ d.A) (h : V → V) : d.make h i = h i :=
  if_pos hi
@[simp] lemma make_out {i : V} (hi : i ∉ d.A) (h : V → V) : d.make h i = d.old i :=
  if_neg hi

lemma valid_target {p : V → V} (hp : d.ok p) {x : V} (hx : x ∈ d.A) :
    d.col (p x) ≠ x := by
  obtain ⟨i,hi,hh⟩ := hp.2 {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)
  simpa only [mem_singleton.mp hi,mem_singleton] using hh

lemma lower {p : V → V} (hp : d.ok p) {x : V} (hx : x ∈ d.A) :
    (d.down x (p x)).ok p := by
  constructor
  · intro i hi
    by_cases h : i = x
    · simp [down,h]
    · have hn : i ∉ d.A := fun h' => hi (mem_erase.mpr ⟨h,h'⟩)
      simp [down,h,hp.1 _ hn]
  intro S hS hn
  have hs : S ⊆ d.A := hS.trans (erase_subset _ _)
  by_cases h : d.col (p x) ∈ S
  · obtain ⟨i,hi,ho⟩ := hp.2 (insert x S) (insert_subset hx hs) (insert_nonempty _ _)
    rcases mem_insert.mp hi with rfl|hi
    · exact False.elim (ho (mem_insert_of_mem h))
    have hne : d.col (p i) ≠ x := fun he => ho (by simp [he])
    exact ⟨i,hi,by simpa only [down,if_neg hne] using
      (show d.col (p i) ∉ S from fun h' => ho (mem_insert_of_mem h'))⟩
  · obtain ⟨i,hi,ho⟩ := hp.2 S hs hn
    exact ⟨i,hi,by simp only [down]; split <;> assumption⟩

lemma down_at {p : V → V} {x u : V} (hp : (d.down x u).ok p) : p x = u := by
  simpa only [down,if_true] using hp.1 x (notMem_erase _ _)

lemma raise {p : V → V} {x u : V} (hx : x ∈ d.A) (hu : d.col u ≠ x)
    (hp : (d.down x u).ok p) : d.ok p := by
  have hpx := d.down_at hp
  constructor
  · intro i hi
    have hne : i ≠ x := by rintro rfl; contradiction
    simpa only [down,if_neg hne] using hp.1 i (fun h => hi (mem_erase.mp h).2)
  intro S hS hn
  by_cases hxS : x ∈ S
  · by_cases hg : d.col u ∈ S
    · have hh : S.erase x ⊆ (d.down x u).A :=
        fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1,hS (mem_erase.mp h).2⟩
      obtain ⟨i,hi,he⟩ := hp.2 (S.erase x) hh ⟨d.col u,mem_erase.mpr ⟨hu,hg⟩⟩
      refine ⟨i,(mem_erase.mp hi).2,fun h => he ?_⟩
      by_cases e : d.col (p i) = x
      · simpa only [down,if_pos e] using mem_erase.mpr ⟨hu,hg⟩
      · simpa only [down,if_neg e] using mem_erase.mpr ⟨e,h⟩
    · exact ⟨x,hxS,by rwa [hpx]⟩
  · have hh : S ⊆ (d.down x u).A := by
      intro i hi
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,hS hi⟩
    obtain ⟨i,hi,he⟩ := hp.2 S hh hn
    refine ⟨i,hi,fun h => he ?_⟩
    have hne : d.col (p i) ≠ x := by rintro rfl; contradiction
    simpa only [down,if_neg hne] using h

lemma down_iff (p : V → V) {x u : V} (hx : x ∈ d.A) (hu : d.col u ≠ x) :
    (d.down x u).ok p ↔ d.ok p ∧ p x = u := by
  refine ⟨fun h => ⟨d.raise hx hu h,d.down_at h⟩, ?_⟩
  rintro ⟨h,rfl⟩
  exact d.lower h hx

lemma make_ok {h : V → V} (hh : ∀ i ∈ d.A, d.col (h i) ∉ d.A) :
    d.ok (d.make h) := by
  refine ⟨fun _ hi => d.make_out hi _, fun S hS hn => ?_⟩
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,hi,by rw [d.make_in (hS hi)]; exact fun g => hh _ (hS hi) (hS g)⟩

lemma fill_ok {c : V} (hc : d.col c ∉ d.A) : d.ok (d.fill c) :=
  d.make_ok (fun _ _ => hc)

lemma star_ok {x r : V} (hx : x ∈ d.A) (hr : d.col r ∉ d.A) : d.ok (d.star x r) := by
  refine ⟨fun _ hi => d.make_out hi _,fun S hS hn => ?_⟩
  by_cases hg : x ∈ S
  · exact ⟨x,hg,by simpa only [star,d.make_in hx,if_true] using
      (show d.col r ∉ S from fun h => hr (hS h))⟩
  obtain ⟨i,hi⟩ := hn
  have hi' : i ≠ x := by rintro rfl; contradiction
  exact ⟨i,hi,by simpa only [star,d.make_in (hS hi),if_neg hi',d.fixed x hx] using hg⟩

lemma alter {x u v : V} (hu : u ≠ v) (h : V → V) :
    Change ((d.down x u).make h) ((d.down x v).make h) := by
  refine ⟨x,by simp [make,down,hu],fun i hi => ?_⟩
  simp [make,down,hi]

end Node
end RandomAccess
end

/-! ### 6. Disjoint blocks -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type} [Fintype V]

theorem Path.clique {P : (V → V) → Prop} {L : (V → V) → (V → V) → Prop}
    {i j : V} (inj : ∀ p q, P p → P q → p i = q i → p j = q j → p = q)
    (h : ∀ u v, P u → P v → u ≠ v → L u v) (a : V → V) (ha : P a) :
    ∃ b, P b ∧ Path P L a b := by
  suffices ∀ S : Finset (V → V), (∀ x ∈ S, P x) → ∀ x ∈ S,
      ∃ y ∈ S, Path (fun z => z ∈ S) L x y by
    obtain ⟨b,hb,p⟩ := this (univ.filter P) (fun _ hi => (mem_filter.mp hi).2)
      a (mem_filter.mpr ⟨mem_univ _,ha⟩)
    exact ⟨b,(mem_filter.mp hb).2, p.rewrite (by simp)⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs x hx
    by_cases he : (S.erase x).Nonempty
    · obtain ⟨u,hu⟩ := he
      obtain ⟨y,hy,p⟩ := ih _ (erase_ssubset hx)
        (fun _ hi => hs _ (mem_erase.mp hi).2) u hu
      have p0 : Path (fun z => z=x) L x x := Path.single (by simp)
      refine ⟨y,(mem_erase.mp hy).2,p0.cat p
        (h _ _ (hs _ hx) (hs _ (mem_erase.mp hu).2) (mem_erase.mp hu).1.symm) ?_ ?_ ?_⟩
      · intro z; by_cases hz : z = x <;> simp [hz,hx]
      · intro z hz hm; exact (mem_erase.mp hm).1 hz
      · refine ⟨i,j,?_⟩
        intro p q hp hq e f
        subst p
        exact (mem_erase.mp hq).1 (inj _ _ (hs _ hx) (hs _ (mem_erase.mp hq).2) e f).symm
    · refine ⟨x,hx,Path.single ?_⟩
      intro u
      exact ⟨fun h' => by_contra fun h₀ => he ⟨u,mem_erase.mpr ⟨h₀,h'⟩⟩,
        fun e => e.symm ▸ hx⟩

namespace Node
variable (d : Node V)

def group (x : V) (U : Finset V) (p : V → V) := d.ok p ∧ p x ∈ U

lemma arm {x u : V} (hx : x ∈ d.A) (hu : d.col u ≠ x) {a b : V → V}
    (p : Path (d.down x u).ok Change a b) : Path (d.group x {u}) Change a b :=
  p.rewrite fun f => by simp only [group,mem_singleton,d.down_iff f hx hu]

lemma paste {x u : V} (hx : x ∈ d.A) (hu : d.col u ≠ x)
    {S : Finset V} (hn : u ∉ S) {a b c e : V → V}
    (p : Path (d.down x u).ok Change a b)
    (q : Path (d.group x S) Change c e) (h : Change b c) :
    Path (d.group x (insert u S)) Change a e := by
  apply (d.arm hx hu p).cat q h
  · intro f; simp only [group,mem_singleton,mem_insert]; tauto
  · rintro f ⟨_,hf⟩ ⟨_,hf'⟩
    exact hn ((mem_singleton.mp hf) ▸ hf')
  exact ⟨x,x,fun p q hp hq e _ => hn (by rw [← mem_singleton.mp hp.2,e]; exact hq.2)⟩

omit [Fintype V] in
lemma valid_sub {x u : V} (hx : x ∈ d.A) (hu : d.col u ∉ d.A) : d.col u ≠ x :=
  fun h => hu (h.symm ▸ hx)

omit [Fintype V] in
lemma keeps {x u c : V} (hx : x ∈ d.A) (hc : d.col c ∉ d.A) :
    (d.down x u).col c ∉ (d.down x u).A := by
  simp only [down,if_neg (d.valid_sub hx hc)]
  exact fun h => hc (mem_erase.mp h).2

omit [Fintype V] in
lemma line {p q : V → V} (hp : d.ok p) (hq : d.ok q)
    (hne : p ≠ q) {x : V} (he : ∀ i ∈ d.A, i ≠ x → p i = q i) :
    Change p q := by
  have hh : ∀ i, i ≠ x → p i = q i := by
    intro i hi
    by_cases h : i ∈ d.A
    · exact he i h hi
    · rw [hp.1 _ h,hq.1 _ h]
  refine ⟨x,fun h => hne (funext fun i => ?_),hh⟩
  by_cases hi : i=x
  · rwa [hi]
  exact hh i hi

omit [Fintype V] in
lemma singleton {x : V} (hA : d.A = {x}) {a b : V → V}
    (ha : d.ok a) (hb : d.ok b) (hab : a ≠ b) : Change a b := by
  exact d.line ha hb hab (fun _ hi hn => (hn (mem_singleton.mp (hA ▸ hi))).elim)

omit [Fintype V] in
lemma same {p q : V → V} (hp : d.ok p) (hq : d.ok q)
    (he : ∀ i ∈ d.A, p i = q i) : p = q := by
  funext i
  by_cases h : i ∈ d.A
  · exact he _ h
  rw [hp.1 _ h,hq.1 _ h]

omit [Fintype V] in
lemma active_eq {p q : V → V} (hp : d.ok p) (hq : d.ok q) {x y : V}
    (hA : d.A = {x,y}) (he : p x = q x) (hf : p y = q y) : p = q := by
  refine d.same hp hq ?_
  intro i hi
  rw [hA,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl <;> assumption

omit [Fintype V] in
lemma row {p q : V → V} (hp : d.ok p) (hq : d.ok q) {x y : V}
    (hA : d.A = {x,y}) (he : p x = q x) (hn : p ≠ q) : Change p q := by
  refine d.line hp hq hn (x:=y) (fun i hi hh => ?_)
  simp only [hA,mem_insert,mem_singleton,hh,or_false] at hi
  rwa [hi]

omit [Fintype V] in
lemma column {p q : V → V} (hp : d.ok p) (hq : d.ok q) {x y : V}
    (hA : d.A = {x,y}) (he : p y = q y) (hn : p ≠ q) : Change p q :=
  d.row hp hq (hA.trans (pair_comm _ _)) he hn

omit [Fintype V] in
lemma coord {x : V} (hx : x ∈ d.A) {t : V} (p : V → V) :
    (d.down x t).make p = d.make (fun i => if i=x then t else p i) := by
  funext i
  by_cases hi : i=x
  · simp [hi,make,down,hx]
  · simp [hi,make,down]

lemma singleton_path {x : V} (hA : d.A = {x}) {a b : V → V}
    (ha : d.ok a) (hb : d.ok b) (hab : a ≠ b) :
    Path d.ok Change a b := by
  have hj : ∀ p q, d.ok p → d.ok q → p x = q x → p = q := by
    intro p q hp hq he
    exact d.same hp hq (fun u hu => by rw [(show u = x from mem_singleton.mp (hA ▸ hu)),he])
  have hs : ∀ u v, d.ok u → d.ok v → u ≠ v → Change u v :=
    fun _ _ h h' hn => d.singleton hA h h' hn
  obtain ⟨c,hc,p⟩ := Path.clique
    (P:=fun u => d.ok u ∧ u ≠ b) (L:=Change)
    (i:=x) (j:=x) (fun _ _ h k e _ => hj _ _ h.1 k.1 e)
    (fun _ _ h h' hn => hs _ _ h.1 h'.1 hn) a ⟨ha,hab⟩
  have q : Path (fun u => u=b) Change b b := Path.single (by simp)
  apply p.cat q (hs _ _ hc.1 hb hc.2)
  · intro f; by_cases h : f=b <;> simp [h,hb]
  · exact fun _ h => h.2
  refine ⟨x,x,?_⟩
  intro p q hp hq e _
  subst q
  exact hp.2 (hj _ _ hp.1 hb e)

end Node
end RandomAccess
end

/-! ### 7. Tiles for two free coordinates -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type}
namespace Node
variable {d : Node V} {tag : (V → V) → ℕ}

def band (d : Node V) (tag : (V → V) → ℕ) (S : Finset ℕ) (p : V → V) :=
  d.ok p ∧ tag p ∈ S

variable {S : Finset ℕ} {a b c e : V → V} {t : ℕ}

lemma tiling [Fintype V] {x y : V} (hA : d.A = {x,y}) (p : Path (d.band tag {t}) Change a b)
    (q : Path (d.band tag S) Change c e) (step : Change b c) (hn : t ∉ S) :
    Path (d.band tag (insert t S)) Change a e := by
  apply p.cat q step
  · intro f; simp only [band,mem_insert,mem_singleton]; tauto
  · rintro f ⟨_,hf⟩ ⟨_,hf'⟩
    exact hn ((mem_singleton.mp hf) ▸ hf')
  refine ⟨x,y,?_⟩
  intro u v hu hv e f
  have he := d.active_eq hu.1 hv.1 hA e f
  exact hn (by rw [←mem_singleton.mp hu.2,he]; exact hv.2)

lemma tile [Fintype V] {a : V → V} (ha : d.ok a) (ht : tag a = t) (h : ∀ p, d.ok p → tag p = t → p = a) :
    Path (d.band tag {t}) Change a a := by
  apply Path.single
  intro u; simp only [band,mem_singleton]
  exact ⟨fun hu => h u hu.1 hu.2,by rintro rfl; exact ⟨ha,ht⟩⟩

lemma tileRow [Fintype V] {x y : V} (hA : d.A = {x,y}) (ha : d.ok a) (ht : tag a = t)
    (h : ∀ p, d.ok p → tag p = t → p x = a x) :
    ∃ b, d.ok b ∧ tag b = t ∧ b x = a x ∧ Path (d.band tag {t}) Change a b := by
  have hh : ∀ p, d.band tag {t} p → p x = a x :=
    fun _ hp => h _ hp.1 (mem_singleton.mp hp.2)
  obtain ⟨b,hb,g⟩ := Path.clique (L:=Change) (P:=d.band tag {t})
    (i:=x) (j:=y) (fun _ _ hp hq => d.active_eq hp.1 hq.1 hA)
    (fun _ _ hp hq => d.row hp.1 hq.1 hA ((hh _ hp).trans (hh _ hq).symm))
    a ⟨ha,mem_singleton.mpr ht⟩
  exact ⟨b,hb.1,mem_singleton.mp hb.2,hh _ hb,g⟩

lemma tileStep {x y : V} (hA : d.A = {x,y}) {t u : ℕ}
    (ha : d.ok a) (hb : d.ok b) (h : tag a = t) (k : tag b = u)
    (hne : t ≠ u) (hh : a x = b x ∨ a y = b y) : Change a b := by
  have hn : a ≠ b := fun e => hne (h.symm.trans ((congrArg tag e).trans k))
  exact hh.elim (fun g => d.row ha hb hA g hn) (fun g => d.column ha hb hA g hn)

lemma filled [Fintype V] (p : Path (d.band tag S) Change a b) (h : ∀ f, d.ok f → tag f ∈ S) :
    Path d.ok Change a b :=
  p.rewrite fun _ => ⟨fun hf => ⟨hf,h _ hf⟩,fun hh => hh.1⟩

variable (d)

def cell (x u v : V) := d.make (fun i => if i=x then u else v)

lemma cell_x {x : V} (hx : x ∈ d.A) (u v : V) : d.cell x u v x = u := by
  simp [cell,hx]

lemma cell_y {x y : V} (hy : y ∈ d.A) (hn : y ≠ x) (u v : V) : d.cell x u v y = v := by
  simp [cell,hy,hn]

lemma cell_legal {x y : V} (hA : d.A = {x,y}) (hn : x ≠ y)
    {u v : V} (hu : d.col u ≠ x) (hv : d.col v ≠ y)
    (he : d.col u ∉ d.A ∨ d.col v ∉ d.A) : d.ok (d.cell x u v) := by
  have hx : x ∈ d.A := by simp [hA]
  have hy : y ∈ d.A := by simp [hA]
  refine ⟨fun _ hi => d.make_out hi _,fun S hS hne => ?_⟩
  obtain ⟨i,hi⟩ := hne
  have hz : ∀ a ∈ S, a = x ∨ a = y := by simpa [hA,Finset.subset_iff] using hS
  by_cases h : x ∈ S
  · by_cases g : y ∈ S
    · rcases he with he|he
      · exact ⟨x,h,by rw [d.cell_x hx]; exact fun eq => he (hS eq)⟩
      · exact ⟨y,g,by rw [d.cell_y hy hn.symm]; exact fun eq => he (hS eq)⟩
    · refine ⟨x,h,?_⟩
      rw [d.cell_x hx]
      intro ha
      exact g (((hz _ ha).resolve_left hu) ▸ ha)
  have g : y ∈ S := by
    rcases hz _ hi with e|e
    · exact (h (e ▸ hi)).elim
    · exact e ▸ hi
  refine ⟨y,g,?_⟩
  rw [d.cell_y hy hn.symm]
  intro ha
  exact h (((hz _ ha).resolve_right hv) ▸ ha)

end Node
end RandomAccess
end

/-! ### 8. Single root, two free coordinates -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess.Node
variable {V : Type} [Fintype V] (d : Node V)

def exits := univ.filter (fun u => d.col u ∉ d.A)
def choices (x : V) := univ.filter (fun u => d.col u ≠ x)
def favours (y r : V) (b : V → V) :=
  d.ok b ∧ ∀ i ∈ d.A, b i = r ↔ i = y

@[simp] lemma exit {u : V} : u ∈ d.exits ↔ d.col u ∉ d.A := by simp [exits]
@[simp] lemma allowed {u x : V} : u ∈ d.choices x ↔ d.col u ≠ x := by simp [choices]

lemma different {x c : V} (hx : x ∈ d.A) (hc : c ∈ d.exits) : x ≠ c := by
  rintro rfl
  exact d.exit.mp hc (by rwa [d.fixed _ hx])

lemma contains {x : V} (hx : x ∈ d.A) : d.exits ⊆ d.choices x :=
  fun _ hm => d.allowed.mpr (d.valid_sub hx (d.exit.mp hm))

lemma finish {x : V} {a b : V → V}
    (p : Path (d.group x (d.choices x)) Change a b) : Path d.ok Change a b := by
  by_cases hx : x ∈ d.A
  · exact p.rewrite (fun _ => ⟨fun h => ⟨h,d.allowed.mpr (d.valid_target h hx)⟩,fun h => h.1⟩)
  · obtain ⟨idx,q,hq⟩ := p
    have hm := idx.fits _ idx.pos
    refine Path.rewrite ⟨idx,q,hq⟩ ?_
    exact fun _ => ⟨fun h => ⟨h,by rw [h.1 _ hx, ←hm.1.1 _ hx]; exact hm.2⟩,fun h => h.1⟩

lemma hits {p : V → V} (hp : d.ok p) (hne : d.A.Nonempty) :
    ∃ i ∈ d.A, p i ∈ d.exits := by
  simpa only [exit] using hp.2 d.A (Subset.refl _) hne

lemma narrow_two {x y r : V} (hA : d.A = {x,y}) (hne : x ≠ y)
    (hE : d.exits = {r}) {b : V → V} (hb : d.favours y r b) :
    Path d.ok Change (d.star x r) b := by
  have hx : x ∈ d.A := by simp [hA]
  have hy : y ∈ d.A := by simp [hA]
  have hr : r ∈ d.exits := by simp [hE]
  let tag := fun p : V → V => if p x = r then if p y = r then 1 else 0 else 2
  have covers : ∀ p, d.ok p → p x = r ∨ p y = r := by
    intro p hp
    obtain ⟨i,hi,he⟩ := d.hits hp ⟨x,hx⟩
    rw [hE,mem_singleton] at he
    rw [hA,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> tauto
  have h0 : d.ok (d.star x r) := d.star_ok hx (d.exit.mp hr)
  have h1 : d.ok (d.fill r) := d.fill_ok (d.exit.mp hr)
  have t0 : tag (d.star x r) = 0 := by simp [tag,star,hx,hy,hne.symm,d.different hx hr]
  have t1 : tag (d.fill r) = 1 := by simp [tag,fill,hx,hy]
  have t2 : tag b = 2 := by simp [tag,hb.2 _ hx,hne]
  obtain ⟨u,hu,tu,eu,p⟩ := tileRow hA h0 t0 (by
    intro z _ ht
    simp only [tag] at ht
    split at ht
    · simp [star,hx,‹z x = r›]
    · contradiction)
  obtain ⟨v,hv,tv,ev,q⟩ := tileRow (hA.trans (pair_comm _ _)) hb.1 t2 (by
    intro z hz ht
    rw [(hb.2 _ hy).mpr rfl]
    apply (covers _ hz).resolve_left
    intro h
    simp [tag,h] at ht
    split at ht <;> contradiction)
  have c := tile h1 t1 (by
    intro z hz ht
    simp only [tag] at ht
    split at ht
    · split at ht
      · apply d.active_eq hz h1 hA <;> simp [fill,hx,hy,‹z x = r›,‹z y = r›]
      · contradiction
    · contradiction)
  have l := tileStep hA hu h1 tu t1 (by decide)
    (Or.inl (by rw [eu];simp [star,fill,hx]))
  have m := tileStep hA h1 hv t1 tv (by decide)
    (Or.inr (by rw [ev,(hb.2 _ hy).mpr rfl];simp [fill,hy]))
  apply filled (tiling hA p (tiling hA c (q.reverse symmChange) m (by decide)) l (by decide))
  intro z _
  simp only [tag]
  split_ifs <;> decide
end RandomAccess.Node
end

/-! ### 9. Two roots, two free coordinates -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess.Node
variable {V : Type} [Fintype V] (g : Node V)

def gr (x y c d : V) (p : V → V) : ℕ :=
  if p x = c then if p y = c then 0 else if p y = d then 1 else 4
  else if p x = d then if p y = c then 2 else if p y = d then 3 else 5
  else if p y = c then 6 else 7

set_option maxHeartbeats 750000 in
lemma grid_order {x y c d : V} (hA : g.A = {x,y}) (hn : x ≠ y)
    (hE : g.exits = {c,d}) (hd : c ≠ d) {b : V → V} (hb : g.ok b)
    (bx : b x ∈ g.exits) (by' : b y ≠ c) :
    Path g.ok Change (g.fill c) b := by
  have hx : x ∈ g.A := by simp [hA]
  have hy : y ∈ g.A := by simp [hA]
  have hc : c ∈ g.exits := by simp [hE]
  have he : d ∈ g.exits := by simp [hE]
  let u := if b y = d then x else b y
  have hu : g.col u = x := by
    dsimp only [u]; split
    · exact g.fixed _ hx
    · have h : b y ∉ g.exits := by simp [hE,by',‹b y ≠ d›]
      rw [g.exit,not_not,hA,mem_insert,mem_singleton] at h
      exact h.resolve_right (g.valid_target hb hy)
  have hc' : u ≠ c := fun e => g.exit.mp hc (by rw [←e,hu];exact hx)
  have hd' : u ≠ d := fun e => g.exit.mp he (by rw [←e,hu];exact hx)
  have cy := g.different hy hc
  have dy := g.different hy he
  let t := gr x y c d
  let a0 := g.fill c
  let a1 := g.cell x c d
  let a2 := g.cell x d c
  let a3 := g.fill d
  let a4 := g.cell x c u
  let a5 := g.cell x d u
  let a6 := g.cell x y c
  let a7 := g.cell x y d
  have h0 : g.ok a0 := g.fill_ok (g.exit.mp hc)
  have h1 : g.ok a1 := g.cell_legal hA hn (g.contains hx hc |> g.allowed.mp)
    (g.contains hy he |> g.allowed.mp) (.inl (g.exit.mp hc))
  have h2 : g.ok a2 := g.cell_legal hA hn (g.contains hx he |> g.allowed.mp)
    (g.contains hy hc |> g.allowed.mp) (.inl (g.exit.mp he))
  have h3 : g.ok a3 := g.fill_ok (g.exit.mp he)
  have h4 : g.ok a4 := g.cell_legal hA hn (g.contains hx hc |> g.allowed.mp)
    (by rwa [hu]) (.inl (g.exit.mp hc))
  have h5 : g.ok a5 := g.cell_legal hA hn (g.contains hx he |> g.allowed.mp)
    (by rwa [hu]) (.inl (g.exit.mp he))
  have h6 : g.ok a6 := g.cell_legal hA hn (by rw [g.fixed _ hy]; exact hn.symm)
    (g.contains hy hc |> g.allowed.mp) (.inr (g.exit.mp hc))
  have h7 : g.ok a7 := g.cell_legal hA hn (by rw [g.fixed _ hy]; exact hn.symm)
    (g.contains hy he |> g.allowed.mp) (.inr (g.exit.mp he))
  have x0 : a0 x = c := by simp [a0,fill,hx]
  have y0 : a0 y = c := by simp [a0,fill,hy]
  have x1 : a1 x = c := by simp [a1,g.cell_x hx]
  have y1 : a1 y = d := by simp [a1,g.cell_y hy hn.symm]
  have x2 : a2 x = d := by simp [a2,g.cell_x hx]
  have y2 : a2 y = c := by simp [a2,g.cell_y hy hn.symm]
  have x3 : a3 x = d := by simp [a3,fill,hx]
  have y3 : a3 y = d := by simp [a3,fill,hy]
  have x4 : a4 x = c := by simp [a4,g.cell_x hx]
  have y4 : a4 y = u := by simp [a4,g.cell_y hy hn.symm]
  have x5 : a5 x = d := by simp [a5,g.cell_x hx]
  have y5 : a5 y = u := by simp [a5,g.cell_y hy hn.symm]
  have x6 : a6 x = y := by simp [a6,g.cell_x hx]
  have y6 : a6 y = c := by simp [a6,g.cell_y hy hn.symm]
  have x7 : a7 x = y := by simp [a7,g.cell_x hx]
  have y7 : a7 y = d := by simp [a7,g.cell_y hy hn.symm]
  have t0 : t a0 = 0 := by simp [t,gr,x0,y0]
  have t1 : t a1 = 1 := by simp [t,gr,x1,y1,hd.symm]
  have t2 : t a2 = 2 := by simp [t,gr,x2,y2,hd.symm]
  have t3 : t a3 = 3 := by simp [t,gr,x3,y3,hd.symm]
  have t4 : t a4 = 4 := by simp [t,gr,x4,y4,hc',hd']
  have t5 : t a5 = 5 := by simp [t,gr,x5,y5,hd.symm,hc',hd']
  have t6 : t a6 = 6 := by simp [t,gr,x6,y6,cy,dy]
  have t7 : t a7 = 7 := by simp [t,gr,x7,y7,hd.symm,cy,dy]
  have p0 := tile h0 t0 (by
    intro p hp ht
    apply g.active_eq hp h0 hA <;> simp only [x0,y0] <;>
      simp only [t,gr] at ht <;> split_ifs at ht <;> first | contradiction | assumption)
  have p1 := tile h1 t1 (by
    intro p hp ht
    apply g.active_eq hp h1 hA <;> simp only [x1,y1] <;>
      simp only [t,gr] at ht <;> split_ifs at ht <;> first | contradiction | assumption)
  have p2 := tile h2 t2 (by
    intro p hp ht
    apply g.active_eq hp h2 hA <;> simp only [x2,y2] <;>
      simp only [t,gr] at ht <;> split_ifs at ht <;> first | contradiction | assumption)
  have p3 := tile h3 t3 (by
    intro p hp ht
    apply g.active_eq hp h3 hA <;> simp only [x3,y3] <;>
      simp only [t,gr] at ht <;> split_ifs at ht <;> first | contradiction | assumption)
  obtain ⟨v4,hv4,tv4,xv4,p4⟩ := tileRow hA h4 t4 (by
    intro p hp ht
    rw [x4]
    simp only [t,gr] at ht
    split_ifs at ht <;> first | contradiction | assumption)
  rw [x4] at xv4
  obtain ⟨v5,hv5,tv5,xv5,p5⟩ := tileRow hA h5 t5 (by
    intro p hp ht
    rw [x5]
    simp only [t,gr] at ht
    split_ifs at ht <;> first | contradiction | assumption)
  rw [x5] at xv5
  obtain ⟨v6,hv6,tv6,yv6,p6⟩ := tileRow (hA.trans (pair_comm _ _)) h6 t6 (by
    intro p hp ht
    rw [y6]
    simp only [t,gr] at ht
    split_ifs at ht <;> first | contradiction | assumption)
  rw [y6] at yv6
  obtain ⟨v7,hv7,tv7,yv7,p7⟩ := tileRow (hA.trans (pair_comm _ _)) h7 t7 (by
    intro p hp ht
    rw [y7]
    simp only [t,gr] at ht
    have h : p x ∈ g.exits ∨ p y ∈ g.exits := by
      obtain ⟨z,hz,he'⟩ := g.hits hp ⟨x,hx⟩
      rw [hA,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> tauto
    simp only [hE,mem_insert,mem_singleton] at h
    split_ifs at ht <;> first | contradiction | tauto)
  rw [y7] at yv7
  have full : ∀ S : Finset ℕ, (∀ j : Fin 8, j.val ∈ S) → ∀ p, g.ok p → t p ∈ S := by
    intro S hs p _
    exact hs ⟨t p, by simp only [t,gr]; split_ifs <;> decide⟩
  rw [hE,mem_insert,mem_singleton] at bx
  rcases bx with h|h <;> by_cases e : b y = d
  · have endB : b = a1 := g.active_eq hb h1 hA (h.trans x1.symm)
      (e.trans y1.symm)
    rw [endB]
    have j0 := tileStep hA h0 hv4 t0 tv4 (by decide)
      (Or.inl (x0.trans xv4.symm))
    have j4 := tileStep hA h4 h5 t4 t5 (by decide)
      (Or.inr (y4.trans y5.symm))
    have j5 := tileStep hA hv5 h2 tv5 t2 (by decide)
      (Or.inl (xv5.trans x2.symm))
    have j2 := tileStep hA h2 hv6 t2 tv6 (by decide)
      (Or.inr (y2.trans yv6.symm))
    have j6 := tileStep hA h6 h7 t6 t7 (by decide)
      (Or.inl (x6.trans x7.symm))
    have j7 := tileStep hA hv7 h3 tv7 t3 (by decide)
      (Or.inr (yv7.trans y3.symm))
    have j3 := tileStep hA h3 h1 t3 t1 (by decide)
      (Or.inr (y3.trans y1.symm))
    apply filled (tiling hA p0 (tiling hA (p4.reverse symmChange) (tiling hA p5 (tiling hA p2 (tiling hA (p6.reverse symmChange) (tiling hA p7 (tiling hA p3 p1
      j3 (by decide))
      j7 (by decide))
      j6 (by decide))
      j2 (by decide))
      j5 (by decide))
      j4 (by decide))
      j0 (by decide))
    apply full; decide
  · have endB : b = a4 := g.active_eq hb h4 hA (h.trans x4.symm)
      (by rw [y4];simp [u,e])
    rw [endB]
    have j0 := tileStep hA h0 h6 t0 t6 (by decide)
      (Or.inr (y0.trans y6.symm))
    have j6 := tileStep hA hv6 h2 tv6 t2 (by decide)
      (Or.inr (yv6.trans y2.symm))
    have j2 := tileStep hA h2 h5 t2 t5 (by decide)
      (Or.inl (x2.trans x5.symm))
    have j5 := tileStep hA hv5 h3 tv5 t3 (by decide)
      (Or.inl (xv5.trans x3.symm))
    have j3 := tileStep hA h3 h7 t3 t7 (by decide)
      (Or.inr (y3.trans y7.symm))
    have j7 := tileStep hA hv7 h1 tv7 t1 (by decide)
      (Or.inr (yv7.trans y1.symm))
    have j1 := tileStep hA h1 hv4 t1 tv4 (by decide)
      (Or.inl (x1.trans xv4.symm))
    apply filled (tiling hA p0 (tiling hA p6 (tiling hA p2 (tiling hA p5 (tiling hA p3 (tiling hA p7 (tiling hA p1 (p4.reverse symmChange)
      j1 (by decide))
      j7 (by decide))
      j3 (by decide))
      j5 (by decide))
      j2 (by decide))
      j6 (by decide))
      j0 (by decide))
    apply full; decide
  · have endB : b = a3 := g.active_eq hb h3 hA (h.trans x3.symm)
      (e.trans y3.symm)
    rw [endB]
    have j0 := tileStep hA h0 hv6 t0 tv6 (by decide)
      (Or.inr (y0.trans yv6.symm))
    have j6 := tileStep hA h6 h7 t6 t7 (by decide)
      (Or.inl (x6.trans x7.symm))
    have j7 := tileStep hA hv7 h1 tv7 t1 (by decide)
      (Or.inr (yv7.trans y1.symm))
    have j1 := tileStep hA h1 hv4 t1 tv4 (by decide)
      (Or.inl (x1.trans xv4.symm))
    have j4 := tileStep hA h4 h5 t4 t5 (by decide)
      (Or.inr (y4.trans y5.symm))
    have j5 := tileStep hA hv5 h2 tv5 t2 (by decide)
      (Or.inl (xv5.trans x2.symm))
    have j2 := tileStep hA h2 h3 t2 t3 (by decide)
      (Or.inl (x2.trans x3.symm))
    apply filled (tiling hA p0 (tiling hA (p6.reverse symmChange) (tiling hA p7 (tiling hA p1 (tiling hA (p4.reverse symmChange) (tiling hA p5 (tiling hA p2 p3
      j2 (by decide))
      j5 (by decide))
      j4 (by decide))
      j1 (by decide))
      j7 (by decide))
      j6 (by decide))
      j0 (by decide))
    apply full; decide
  · have endB : b = a5 := g.active_eq hb h5 hA (h.trans x5.symm)
      (by rw [y5];simp [u,e])
    rw [endB]
    have j0 := tileStep hA h0 h4 t0 t4 (by decide)
      (Or.inl (x0.trans x4.symm))
    have j4 := tileStep hA hv4 h1 tv4 t1 (by decide)
      (Or.inl (xv4.trans x1.symm))
    have j1 := tileStep hA h1 hv7 t1 tv7 (by decide)
      (Or.inr (y1.trans yv7.symm))
    have j7 := tileStep hA h7 h6 t7 t6 (by decide)
      (Or.inl (x7.trans x6.symm))
    have j6 := tileStep hA hv6 h2 tv6 t2 (by decide)
      (Or.inr (yv6.trans y2.symm))
    have j2 := tileStep hA h2 h3 t2 t3 (by decide)
      (Or.inl (x2.trans x3.symm))
    have j3 := tileStep hA h3 hv5 t3 tv5 (by decide)
      (Or.inl (x3.trans xv5.symm))
    apply filled (tiling hA p0 (tiling hA p4 (tiling hA p1 (tiling hA (p7.reverse symmChange) (tiling hA p6 (tiling hA p2 (tiling hA p3 (p5.reverse symmChange)
      j3 (by decide))
      j2 (by decide))
      j6 (by decide))
      j7 (by decide))
      j1 (by decide))
      j4 (by decide))
      j0 (by decide))
    apply full; decide
end RandomAccess.Node
end

/-! ### 10. Boundary choices -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess.Node
variable {V : Type} [Fintype V] (d : Node V)

omit [Fintype V] in
lemma orderedPair {S : Finset V} (hs : S.card = 2) {x : V} (hx : x ∈ S) :
    ∃ y, x ≠ y ∧ S = {x,y} := by
  obtain ⟨u,v,huv,e⟩ := card_eq_two.mp hs
  rw [e,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨v,huv,e⟩
  exact ⟨u,huv.symm,e.trans (pair_comm _ _)⟩

lemma grid {c : V} {b : V → V} (hA : d.A.card = 2) (hE : d.exits.card = 2)
    (hc : c ∈ d.exits) (hb : d.ok b) (hne : b ≠ d.fill c) :
    Path d.ok Change (d.fill c) b := by
  obtain ⟨a,hac,he⟩ := orderedPair hE hc
  obtain ⟨x,hx,bx⟩ := d.hits hb (card_pos.mp (by omega))
  obtain ⟨y,hxy,ha⟩ := orderedPair hA hx
  by_cases hy : b y = c
  · apply d.grid_order (ha.trans (pair_comm _ _)) hxy.symm he hac hb (hy.symm ▸ hc)
    intro e
    have hym : y ∈ d.A := by simp [ha]
    apply hne
    apply d.active_eq hb (d.fill_ok (d.exit.mp hc)) ha
    · simp [fill,hx,e]
    · simp [fill,hym,hy]
  exact d.grid_order ha hxy he hac hb bx hy

lemma bridge {x a c : V} (hx : x ∈ d.A) (ha : a ∈ d.exits) (hc : c ∈ d.exits)
    (hne : c ≠ a) (hs : 1 < d.A.card) (h : 2 < d.A.card ∨ 2 < d.exits.card) :
    ∃ f : V → V, (∀ i, f i ∈ d.exits) ∧
      (∃ i ∈ d.A.erase x, f i ≠ a) ∧ (∃ i ∈ d.A.erase x, f i ≠ c) := by
  have he := card_erase_of_mem hx
  rcases h with h | h
  · obtain ⟨i,j,hi,hj,hn⟩ := one_lt_card_iff.mp
      (show 1 < (d.A.erase x).card by omega)
    exact ⟨fun u => if u=i then a else c,fun u => by dsimp; split <;> assumption,
      ⟨j,hj,by simp [hn.symm,hne]⟩,i,hi,by simp [hne.symm]⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (d.A.erase x).card by omega)
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({c,a} : Finset V).card < d.exits.card by simpa [hne] using h)
  simp only [mem_insert,mem_singleton,not_or] at hz'
  exact ⟨fun _ => z,fun _ => hz,⟨i,hi,hz'.2⟩,i,hi,hz'.1⟩

lemma bridge_ok {x t : V} (hx : x ∈ d.A) {f : V → V} (h : ∀ i, f i ∈ d.exits) :
    (d.down x t).ok ((d.down x t).make f) :=
  (d.down x t).make_ok (fun i _ => d.keeps hx (d.exit.mp (h i)))

omit [Fintype V] in
lemma bridge_ne {x t a : V} {f : V → V}
    (h : ∃ i ∈ d.A.erase x, f i ≠ a) :
    (d.down x t).make f ≠ (d.down x t).fill a := by
  obtain ⟨i,hi,hn⟩ := h
  intro e
  have hh := congrFun e i
  have hm : i ∈ (d.down x t).A := hi
  exact hn (by simpa only [fill,(d.down x t).make_in hm] using hh)

end RandomAccess.Node
end

/-! ### 11. Chaining in the many-root case -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess.Node
variable {V : Type} [Fintype V] (d : Node V)

def largeChildren (x : V) : Prop :=
  ∀ u a p, a ∈ d.exits → (d.down x u).ok p → p ≠ (d.down x u).fill a →
    Path (d.down x u).ok Change ((d.down x u).fill a) p

lemma fat_chain {x t : V} (hx : x ∈ d.A) (hs : 1 < d.A.card)
    (he : 1 < d.exits.card) (hl : 2 < d.A.card ∨ 2 < d.exits.card)
    (ih : d.largeChildren x) {b : V → V} (hb : (d.down x t).ok b)
    (U : Finset V) (hU : U ⊆ d.choices x) (ht : t ∈ U)
    {u : V} (hu : u ∈ U) (hn : u ≠ t)
    {a : V} (ha : a ∈ d.exits) :
    Path (d.group x U) Change ((d.down x u).fill a) b := by
  induction U using Finset.strongInductionOn generalizing u a with
  | _ U sub =>
    obtain ⟨c,hc,hca⟩ := exists_mem_ne he a
    have hu' := d.allowed.mp (hU hu)
    have ht' := d.allowed.mp (hU ht)
    have hm := mem_erase.mpr ⟨hn.symm,ht⟩
    have pc : Path (d.down x u).ok Change ((d.down x u).fill a) ((d.down x u).fill c) := by
      refine ih _ _ _ ha ((d.down x u).fill_ok (d.keeps hx (d.exit.mp hc))) ?_
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (d.A.erase x).card by
        rw [card_erase_of_mem hx]; omega)
      exact d.bridge_ne (f:=fun _ => c) ⟨i,hi,hca⟩
    by_cases hh : 1 < (U.erase u).card
    · obtain ⟨v,hv,hv'⟩ := exists_mem_ne hh t
      have q := sub _ (erase_ssubset hu) ((erase_subset _ _).trans hU) hm hv hv' hc
      have st := d.alter (x:=x) (mem_erase.mp hv).1.symm (fun _ => c)
      have p := d.paste hx hu' (notMem_erase _ _) pc q st
      rwa [insert_erase hu] at p
    have hu2 : U = insert u {t} := by
      have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hm)
        (show (U.erase u).card ≤ ({t} : Finset V).card by rw [card_singleton];omega)
      rw [eq,insert_erase hu]
    rw [hu2]
    have hn' : u ∉ ({t} : Finset V) := by simp [hn]
    by_cases e : b = (d.down x t).fill c
    · obtain ⟨f,hf,hfa,hfc⟩ := d.bridge hx ha hc hca hs hl
      have p := ih u a _ ha (d.bridge_ok hx hf) (d.bridge_ne hfa)
      have q := ih t c _ hc (d.bridge_ok hx hf) (d.bridge_ne hfc)
      rw [e]
      exact d.paste hx hu' hn' p (d.arm hx ht' (q.reverse symmChange)) (d.alter hn f)
    exact d.paste hx hu' hn' pc (d.arm hx ht' (ih t c b hc hb e)) (d.alter hn (fun _ => c))

end RandomAccess.Node
end

/-! ### 12. Many-root recursion -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess.Node
variable {V : Type} [Fintype V] (d : Node V)

lemma fat {c : V} (ha : 0 < d.A.card) (he : 1 < d.exits.card)
    (hc : c ∈ d.exits) {b : V → V} (hb : d.ok b) (hne : b ≠ d.fill c) :
    Path d.ok Change (d.fill c) b := by
  induction n : d.A.card using Nat.strong_induction_on generalizing d c b with
  | h n sub =>
    by_cases k : d.A.card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp k
      exact d.singleton_path hx (d.fill_ok (d.exit.mp hc)) hb hne.symm
    have hs : 1 < d.A.card := by omega
    by_cases h : 2 < d.A.card ∨ 2 < d.exits.card
    · have eh : ∃ x ∈ d.A, b x ≠ c := by
        by_contra! h'
        exact hne (d.same hb (d.fill_ok (d.exit.mp hc))
          (fun i hi => by simp [fill,hi,h' _ hi]))
      obtain ⟨x,hx,hb'⟩ := eh
      have ih : d.largeChildren x := by
        intro u a p hc' hp hne'
        have hx' : (d.down x u).A.card = d.A.card - 1 := card_erase_of_mem hx
        have hE : d.exits ⊆ (d.down x u).exits :=
          fun _ hm => (d.down x u).exit.mpr (d.keeps hx (d.exit.mp hm))
        exact sub (d.down x u).A.card (by omega) _ (by omega)
          (he.trans_le (card_le_card hE)) (hE hc') hp hne' rfl
      have p := d.finish (d.fat_chain hx hs he h ih (d.lower hb hx) _
        (Subset.refl _) (d.allowed.mpr (d.valid_target hb hx)) (d.contains hx hc) hb'.symm hc)
      have eq : (d.down x c).fill c = d.fill c := by
        unfold fill
        rw [d.coord hx]
        simp
      rwa [eq] at p
    exact d.grid (by omega) (by omega) hc hb hne

end RandomAccess.Node
end

/-! ### 13. Anchors in the single-root case -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess.Node
variable {V : Type} [Fintype V] (d : Node V)

lemma rootStar {r x : V} (hr : r ∈ d.exits) (hx : x ∈ d.A) :
    d.favours x r (d.star x r) := by
  refine ⟨d.star_ok hx (d.exit.mp hr),fun i hi => ?_⟩
  simp [star,hi,d.different hx hr]

lemma tail_exits {x r t : V} (hr : d.exits = {r}) (hx : x ∈ d.A)
    (ht : t ∈ (d.choices x).erase r) : (d.down x t).exits = {r} := by
  obtain ⟨ht',hc⟩ := mem_erase.mp ht
  have hs : d.col t ∈ d.A := by
    by_contra e
    exact ht' (mem_singleton.mp (hr ▸ d.exit.mpr e))
  have hs' := mem_erase.mpr ⟨d.allowed.mp hc,hs⟩
  ext i
  simp only [exit,mem_singleton]
  constructor
  · intro h
    have hm : d.col i ∉ d.A := by
      intro e
      by_cases g : d.col i = x
      · exact h (by simpa only [down,if_pos g] using hs')
      exact h (by simpa only [down,if_neg g] using mem_erase.mpr ⟨g,e⟩)
    exact mem_singleton.mp (hr ▸ d.exit.mpr hm)
  intro e
  exact d.keeps hx (d.exit.mp (by simp [hr,e]))

def smallChildren (x r : V) : Prop :=
  ∀ u ∈ (d.choices x).erase r, ∀ z ∈ d.A.erase x, ∀ y ∈ d.A.erase x, z ≠ y →
    ∀ p, (d.down x u).favours y r p →
      Path (d.down x u).ok Change ((d.down x u).star z r) p

lemma narrow_chain {x r y t : V} (hx : x ∈ d.A) (hr : r ∈ d.exits)
    (hs : 1 < (d.A.erase x).card) (hy : y ∈ d.A.erase x)
    (ih : d.smallChildren x r) {b : V → V} (hb : (d.down x t).favours y r b)
    (U : Finset V) (hU : U ⊆ (d.choices x).erase r) (ht : t ∈ U) :
    ∃ u ∈ U, ∃ z ∈ d.A.erase x, Path (d.group x U) Change ((d.down x u).star z r) b := by
  induction U using Finset.strongInductionOn with
  | _ U sub =>
    by_cases h : 1 < U.card
    · obtain ⟨u,hu,hu'⟩ := exists_mem_ne h t
      obtain ⟨v,hv,z,hz,q⟩ := sub _ (erase_ssubset hu)
        ((erase_subset _ _).trans hU) (mem_erase.mpr ⟨hu'.symm,ht⟩)
      obtain ⟨w,hw,hw'⟩ := exists_mem_ne hs z
      have hru := (d.down x u).exit.mpr (d.keeps hx (d.exit.mp hr))
      have p := ih u (hU hu) w hw z hz hw' _ ((d.down x u).rootStar hru hz)
      have st := d.alter (x:=x) (mem_erase.mp hv).1.symm (fun i => if i=z then r else z)
      have g := d.paste hx (d.allowed.mp (mem_erase.mp (hU hu)).2)
        (notMem_erase _ _) p q st
      rw [insert_erase hu] at g
      exact ⟨u,hu,w,hw,g⟩
    obtain ⟨z,hz,hz'⟩ := exists_mem_ne hs y
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr ht)
      (show U.card ≤ ({t} : Finset V).card by rw [card_singleton];omega)
    refine ⟨t,ht,z,hz,?_⟩
    rw [←eq]
    exact d.arm hx (d.allowed.mp (mem_erase.mp (hU ht)).2)
      (ih t (hU ht) z hz y hy hz' b hb)

end RandomAccess.Node
end

/-! ### 14. Single-root recursion -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess.Node
variable {V : Type} [Fintype V] (d : Node V)

lemma narrow {x y r : V} (hx : x ∈ d.A) (hy : y ∈ d.A) (hxy : x ≠ y)
    (he : d.exits = {r}) {b : V → V} (hb : d.favours y r b) :
    Path d.ok Change (d.star x r) b := by
  induction n : d.A.card using Nat.strong_induction_on generalizing d x y b with
  | h n sub =>
    have hs := one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
    by_cases hh : d.A.card = 2
    · have hxy' := eq_of_subset_of_card_le
        (show ({x,y} : Finset V) ⊆ d.A from insert_subset hx (singleton_subset_iff.mpr hy))
        (by simp [hh,hxy])
      exact d.narrow_two hxy'.symm hxy he hb
    have hr : r ∈ d.exits := by simp [he]
    have ht : b x ∈ (d.choices x).erase r := mem_erase.mpr
      ⟨fun e => hxy ((hb.2 _ hx).mp e),d.allowed.mpr (d.valid_target hb.1 hx)⟩
    have ha := card_erase_of_mem hx
    have hi : d.smallChildren x r := by
      intro u hu z hz w hw hw' p hp
      exact sub (d.A.erase x).card (by omega) (d.down x u) hz hw hw'
        (d.tail_exits he hx hu) hp rfl
    have hf : (d.down x (b x)).favours y r b :=
      ⟨d.lower hb.1 hx,fun i hm => hb.2 i (mem_erase.mp hm).2⟩
    obtain ⟨u,hu,z,hz,q⟩ := d.narrow_chain hx hr (by omega)
      (mem_erase.mpr ⟨hxy.symm,hy⟩) hi hf _ (Subset.refl _) ht
    have hrr := (d.down x r).exit.mpr (d.keeps hx (d.exit.mp hr))
    have hx' : x ∈ (d.down x r).exits := by
      rw [exit]
      simp only [down,d.fixed x hx,if_true]
      exact fun h => d.exit.mp hr (mem_erase.mp h).2
    have hxr := d.different hx hr
    have hk : 1 < (d.down x r).exits.card := one_lt_card.mpr ⟨x,hx',r,hrr,hxr⟩
    have hne : (d.down x r).star z r ≠ (d.down x r).fill x := by
      intro e
      have hz' : z ∈ (d.down x r).A := hz
      simpa [star,fill,hz',hxr.symm] using congrFun e z
    have p := (d.down x r).fat (by change 0 < (d.A.erase x).card;omega)
      hk hx' ((d.down x r).star_ok hz (d.keeps hx (d.exit.mp hr))) hne
    have st := d.alter (x:=x) (mem_erase.mp hu).1.symm (fun i => if i=z then r else z)
    have g := d.paste hx (d.valid_sub hx (d.exit.mp hr)) (notMem_erase _ _) p q st
    rw [insert_erase (d.contains hx hr)] at g
    have eq : (d.down x r).fill x = d.star x r := d.coord hx (fun _ => x)
    rw [eq] at g
    exact d.finish g

end RandomAccess.Node
end

/-! ### 15. Exact block widths -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess.Node
variable {V : Type} [Fintype V] (d : Node V)

def basin (x : V) := univ.filter (fun a => d.col a = x)

lemma mass {x : V} (hx : x ∈ d.A) {t : V} (ht : t ∈ d.choices x) :
    (d.down x t).exits.card = d.exits.card + if t ∈ d.exits then (d.basin x).card else 0 := by
  have ht' := d.allowed.mp ht
  by_cases h : t ∈ d.exits
  · rw [if_pos h, ←card_union_of_disjoint]
    · congr 1
      ext i
      rw [exit,mem_union,exit]
      simp only [down,basin,mem_filter,mem_univ,true_and]
      by_cases e : d.col i = x
      · simp [e,mem_erase,d.exit.mp h]
      simp [e,mem_erase]
    · rw [disjoint_left]
      intro i hi hm
      apply d.exit.mp hi
      rwa [(mem_filter.mp hm).2]
  rw [if_neg h,add_zero]
  have hm : d.col t ∈ d.A := by simpa only [exit,not_not] using h
  congr 1
  ext i
  rw [exit,exit]
  simp only [down]
  by_cases e : d.col i = x
  · simp [e,mem_erase,ht',hm,hx]
  simp [e,mem_erase]

lemma total_mass {x : V} (hx : x ∈ d.A) :
    ∑ t ∈ d.choices x, (d.down x t).exits.card = d.exits.card * Fintype.card V := by
  have h : (d.choices x).card + (d.basin x).card = Fintype.card V := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (s:=univ) (fun a => d.col a = x)
  have h' : (d.choices x).filter (fun t => t ∈ d.exits) = d.exits := by
    ext i
    exact mem_filter.trans ⟨fun e => e.2,fun e => ⟨d.contains hx e,e⟩⟩
  rw [←h]
  calc
    _ = ∑ t ∈ d.choices x, (d.exits.card + if t ∈ d.exits then (d.basin x).card else 0) :=
      sum_congr rfl fun _ ht => d.mass hx ht
    _ = _ := by
      rw [sum_add_distrib,←sum_filter,h',sum_const,sum_const]
      simp only [nsmul_eq_mul,Nat.cast_id]
      ring

def size := (univ.filter d.ok).card

lemma sum_size {x : V} (hx : x ∈ d.A) :
    d.size = ∑ t ∈ d.choices x, (d.down x t).size := by
  have h : Set.MapsTo (fun p : V → V => p x) ↑(univ.filter d.ok) ↑(d.choices x) :=
    fun _ hp => d.allowed.mpr (d.valid_target (mem_filter.mp hp).2 hx)
  unfold size
  rw [card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro t ht
  congr 1
  ext p
  simp only [mem_filter,mem_univ,true_and,d.down_iff p hx (d.allowed.mp ht)]

lemma one_size {x : V} (ha : d.A = {x}) : d.size = d.exits.card := by
  symm
  have hx : x ∈ d.A := by simp [ha]
  apply card_bij (fun u _ => d.fill u)
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,d.fill_ok (d.exit.mp hu)⟩
  · intro u _ v _ h
    simpa only [fill,d.make_in hx] using congrFun h x
  intro p hp
  have hg := (mem_filter.mp hp).2
  obtain ⟨i,hi,he⟩ := d.hits hg ⟨x,hx⟩
  refine ⟨p i,he,d.same (d.fill_ok (d.exit.mp he)) hg ?_⟩
  intro j hj
  have e : i = j := (mem_singleton.mp (ha ▸ hi)).trans (mem_singleton.mp (ha ▸ hj)).symm
  rw [fill,d.make_in hj,e]

lemma exact_size (ha : 0 < d.A.card) :
    d.size = d.exits.card * Fintype.card V ^ (d.A.card - 1) := by
  induction H : d.A.card using Nat.strong_induction_on generalizing d with
  | h n sub =>
    by_cases k : d.A.card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp k
      simp [d.one_size hx, ←H,k]
    obtain ⟨x,hx⟩ := card_pos.mp ha
    rw [d.sum_size hx]
    calc
      _ = ∑ t ∈ d.choices x, (d.down x t).exits.card * Fintype.card V ^ (n-2) := by
        apply sum_congr rfl
        intro t _
        have he : (d.down x t).A.card = n-1 := (card_erase_of_mem hx).trans (by rw [H])
        exact sub (n-1) (by omega) (d.down x t) (by omega) he
      _ = _ := by
        rw [← sum_mul,d.total_mass hx,show n-1=n-2+1 by omega,pow_succ]
        ring

end RandomAccess.Node
end

/-! ### 16. From parent arrays to simple undirected trees -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type} [Fintype V]

abbrev Graph (V : Type) := Finset (Finset V)

/-- The connected, n-1-edge definition of a spanning tree. -/
def Tree (G : Graph V) : Prop :=
  G.card = Fintype.card V - 1 ∧ (∀ e ∈ G, e.card = 2) ∧
    ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, ({i,j} : Finset V) ∈ G

def root (r : V) : Node V := ⟨univ.erase r,id,id,fun _ _ => rfl⟩

@[simp] lemma free {r i : V} : i ∈ (root r).A ↔ i ≠ r := by simp [root]

lemma free_count (r : V) : (root r).A.card = Fintype.card V - 1 :=
  card_erase_of_mem (mem_univ r)

lemma root_exits (r : V) : (root r).exits = {r} := by
  ext i
  simp [root]

def Edges (r : V) (p : V → V) : Graph V :=
  (root r).A.image (fun i => ({i,p i} : Finset V))

variable {r : V} {p q : V → V}

lemma no_loop (hp : (root r).ok p) {i : V} (hi : i ∈ (root r).A) :
    p i ≠ i := (root r).valid_target hp hi

lemma no_swap (hp : (root r).ok p) {i j : V}
    (hi : i ∈ (root r).A) (hj : j ∈ (root r).A) (e : p i = j) :
    p j ≠ i := by
  intro h
  obtain ⟨u,hu,ho⟩ := hp.2 {i,j}
    (insert_subset hi (singleton_subset_iff.mpr hj)) (insert_nonempty _ _)
  change p u ∉ ({i,j} : Finset V) at ho
  rw [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl <;> simp [e,h] at ho

omit [Fintype V] in
lemma same_edge {i j a b : V} (h : ({i,a} : Finset V) = {j,b}) (hi : i ≠ j) :
    i = b ∧ j = a := by
  constructor
  · exact (mem_insert.mp (h ▸ mem_insert_self i {a} : i ∈ ({j,b} : Finset V))).resolve_left hi
      |> mem_singleton.mp
  exact (mem_insert.mp (h.symm ▸ mem_insert_self j {b} : j ∈ ({i,a} : Finset V))).resolve_left hi.symm
    |> mem_singleton.mp

omit [Fintype V] in
lemma same_node {i j k : V} (h : ({i,j} : Finset V) = {i,k}) (hn : j ≠ i) :
    j = k := by
  have hm : j ∈ ({i,k} : Finset V) := by rw [←h];simp
  exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hn)

lemma arrow_inj (hp : (root r).ok p) :
    Set.InjOn (fun i => ({i,p i} : Finset V)) ↑(root r).A := by
  intro i hi j hj h
  by_contra hn
  obtain ⟨e,f⟩ := same_edge h hn
  exact no_swap hp hi hj f.symm e.symm

lemma arrow_count (hp : (root r).ok p) : (Edges r p).card = Fintype.card V - 1 := by
  rw [Edges,card_image_iff.mpr (arrow_inj hp),free_count]

lemma arrow_mem {i : V} (hi : i ∈ (root r).A) : ({i,p i} : Finset V) ∈ Edges r p :=
  mem_image.mpr ⟨i,hi,rfl⟩

lemma arrow_tree (hp : (root r).ok p) : Tree (Edges r p) := by
  refine ⟨arrow_count hp,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact card_eq_two.mpr ⟨i,p i,(no_loop hp hi).symm,rfl⟩
  intro S hn hne
  by_cases hr : r ∈ S
  · obtain ⟨i,hi,ho⟩ := hp.2 Sᶜ (fun j hj => free.mpr
      (by rintro rfl; exact mem_compl.mp hj hr)) (by
        by_contra h
        apply hne
        exact eq_univ_of_forall (fun i => by_contra (fun hi => h ⟨i,mem_compl.mpr hi⟩)))
    have h : p i ∈ S := by change p i ∉ Sᶜ at ho; simpa using ho
    have hm : i ∈ (root r).A := free.mpr (by rintro rfl;exact mem_compl.mp hi hr)
    exact ⟨p i,h,i,mem_compl.mp hi,by rw [pair_comm];exact arrow_mem hm⟩
  have hs : S ⊆ (root r).A := fun _ hi => free.mpr (by rintro rfl;contradiction)
  obtain ⟨i,hi,ho⟩ := hp.2 S hs hn
  exact ⟨i,hi,p i,ho,arrow_mem (hs hi)⟩

end RandomAccess
end

/-! ### 17. Orienting every tree exactly once -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type} [Fintype V]

variable {r : V} {p q : V → V} {G : Graph V}

lemma orient_subset (hg : Tree G) (S : Finset V) (hS : S ⊆ (root r).A) :
    ∃ f : V → V, (∀ i ∉ S, f i = i) ∧ (∀ i ∈ S, ({i,f i} : Finset V) ∈ G) ∧
      ∀ U ⊆ S, U.Nonempty → ∃ i ∈ U, f i ∉ U := by
  induction S using Finset.strongInductionOn with
  | _ S sub =>
    by_cases hs : S.Nonempty
    · have hn : S ≠ univ := fun h => free.mp (hS (h.symm ▸ mem_univ r)) rfl
      obtain ⟨x,hx,y,hy,he⟩ := hg.2.2 S hs hn
      obtain ⟨f,hf,hm,hg'⟩ := sub _ (erase_ssubset hx) ((erase_subset _ _).trans hS)
      refine ⟨fun i => if i=x then y else f i, ?_,?_,?_⟩
      · intro i hi
        have h : i ≠ x := by rintro rfl;contradiction
        dsimp only; rw [if_neg h,hf i (fun hv => hi (mem_erase.mp hv).2)]
      · intro i hi
        by_cases hh : i = x
        · simpa only [hh,if_true] using he
        dsimp only; rw [if_neg hh]
        exact hm i (mem_erase.mpr ⟨hh,hi⟩)
      intro U hu hU
      by_cases hu' : x ∈ U
      · exact ⟨x,hu',by dsimp only; rw [if_pos rfl];exact fun h => hy (hu h)⟩
      have h : U ⊆ S.erase x := fun i hi =>
        mem_erase.mpr ⟨by rintro rfl;contradiction,hu hi⟩
      obtain ⟨i,hi,ho⟩ := hg' U h hU
      exact ⟨i,hi,by dsimp only; rwa [if_neg (mem_erase.mp (h hi)).1]⟩
    rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨id,by simp⟩

lemma orient_surj (r : V) (hg : Tree G) : ∃ p, (root r).ok p ∧ Edges r p = G := by
  obtain ⟨p,hp,hm,h⟩ := orient_subset hg (root r).A (Subset.refl _)
  have ok : (root r).ok p := ⟨hp,h⟩
  refine ⟨p,ok,eq_of_subset_of_card_le ?_ (by rw [hg.1,arrow_count ok])⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact hm _ hi

lemma orient_inj (hp : (root r).ok p) (hq : (root r).ok q)
    (h : Edges r p = Edges r q) : p=q := by
  let S := (root r).A.filter (fun i => p i ≠ q i)
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi,ho⟩ := hp.2 S (filter_subset _ _) hs
    change p i ∉ S at ho
    obtain ⟨hm,hn⟩ := mem_filter.mp hi
    have he : ({i,p i} : Finset V) ∈ Edges r q := h ▸ arrow_mem hm
    obtain ⟨j,hj,e⟩ := mem_image.mp he
    by_cases eq : i = j
    · subst j
      exact (hn (same_node e.symm (no_loop hp hm))).elim
    obtain ⟨h1,h2⟩ := same_edge e.symm eq
    have h3 : p j = q j := by_contra fun hh => ho (h2 ▸ mem_filter.mpr ⟨hj,hh⟩)
    exact (no_swap hp hm hj h2.symm (h3.trans h1.symm)).elim
  exact (root r).same hp hq (fun i hi => by_contra fun h' => hs ⟨i,mem_filter.mpr ⟨hi,h'⟩⟩)

def orient (r : V) (G : Graph V) := if h : Tree G then (orient_surj r h).choose else id

lemma orient_spec (r : V) (hg : Tree G) :
    (root r).ok (orient r G) ∧ Edges r (orient r G) = G := by
  rw [orient,dif_pos hg]
  exact (orient_surj r hg).choose_spec

lemma orient_edges (hp : (root r).ok p) : orient r (Edges r p) = p :=
  orient_inj (orient_spec r (arrow_tree hp)).1 hp (orient_spec r (arrow_tree hp)).2

end RandomAccess
end

/-! ### 18. Single-edge pivots and the closing seam -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type} [Fintype V]

def Pivot (G H : Graph V) : Prop :=
  ∃ e ∈ G, ∃ f ∈ H, e ≠ f ∧ (e ∩ f).Nonempty ∧ G.erase e = H.erase f

variable {r : V} {p q : V → V}

lemma deleted (hp : (root r).ok p) {x : V} (hx : x ∈ (root r).A) :
    (Edges r p).erase {x,p x} = ((root r).A.erase x).image
      (fun i => ({i,p i} : Finset V)) := by
  ext e
  constructor
  · intro h
    obtain ⟨hn,hm⟩ := mem_erase.mp h
    obtain ⟨j,hj,he⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j,mem_erase.mpr ⟨by rintro rfl; exact hn he.symm,hj⟩,he⟩
  intro h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨hn,hm⟩ := mem_erase.mp hj
  exact mem_erase.mpr ⟨fun e => hn (arrow_inj hp hm hx e),arrow_mem hm⟩

lemma pivot_step (hp : (root r).ok p) (hq : (root r).ok q) (ch : Change p q) :
    Pivot (Edges r p) (Edges r q) := by
  obtain ⟨i,hn,hh⟩ := ch
  have hi : i ∈ (root r).A := by_contra fun he => hn ((hp.1 _ he).trans (hq.1 _ he).symm)
  refine ⟨{i,p i},arrow_mem hi,{i,q i},arrow_mem hi,
    fun h => hn (same_node h (no_loop hp hi)),⟨i,by simp⟩,?_⟩
  rw [deleted hp hi,deleted hq hi]
  apply image_congr
  intro j hj
  dsimp only; rw [hh _ (mem_erase.mp hj).1]

def cap (r x y : V) := (root r).make (fun i => if i=y then r else if i=x then y else x)

lemma cap_good {x y : V} (hx : x ∈ (root r).A) (hy : y ∈ (root r).A) (hn : x ≠ y) :
    (root r).favours y r (cap r x y) := by
  refine ⟨⟨fun i hi => (root r).make_out hi _,fun S hs hh => ?_⟩,?_⟩
  · have hr : r ∉ S := fun h => free.mp (hs h) rfl
    by_cases h : y ∈ S
    · refine ⟨y,h,?_⟩
      change cap r x y y ∉ S
      simpa only [cap,(root r).make_in hy,if_true] using hr
    by_cases h' : x ∈ S
    · refine ⟨x,h',?_⟩
      change cap r x y x ∉ S
      simpa only [cap,(root r).make_in hx,if_true,if_neg hn] using h
    obtain ⟨i,hi⟩ := hh
    have h1 : i ≠ y := by rintro rfl;contradiction
    have h2 : i ≠ x := by rintro rfl;contradiction
    refine ⟨i,hi,?_⟩
    change cap r x y i ∉ S
    simpa only [cap,(root r).make_in (hs hi),if_neg h1,if_neg h2] using h'
  intro i hi
  simp only [cap,(root r).make_in hi]
  split_ifs <;> simp_all only [free,not_false_eq_true]

lemma pivot_seam {x y : V} (hx : x ∈ (root r).A) (hy : y ∈ (root r).A) (hn : x ≠ y) :
    Pivot (Edges r (cap r x y)) (Edges r ((root r).star x r)) := by
  let p := cap r x y
  let q := (root r).star x r
  have h := cap_good hx hy hn
  have k := (root r).star_ok (r:=r) hx ((root r).exit.mp (by simp [root_exits]))
  have h1 : p y = r := by simp only [p,cap,(root r).make_in hy,if_true]
  have h2 : q x = r := by simp only [q,Node.star,(root r).make_in hx,if_true]
  refine ⟨{y,p y},arrow_mem hy,{x,q x},arrow_mem hx,?_,?_,?_⟩
  · rw [h1,h2,pair_comm y r,pair_comm x r]
    exact fun he => hn (same_node he.symm (free.mp hx))
  · exact ⟨r,by rw [h1,h2];simp⟩
  rw [deleted h.1 hy,deleted k hx]
  let A := (root r).A
  have h3 : A.erase y = insert x ((A.erase y).erase x) :=
    (insert_erase (mem_erase.mpr ⟨hn,hx⟩)).symm
  have h4 : A.erase x = insert y ((A.erase y).erase x) := by
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hn.symm,hy⟩)]
  rw [h3,h4,image_insert,image_insert]
  congr 1
  · simp only [cap,Node.star,(root r).make_in hx,(root r).make_in hy,
      if_neg hn,if_neg hn.symm,if_true,pair_comm y x]
  apply image_congr
  intro i hi
  obtain ⟨hix,hi'⟩ := mem_erase.mp hi
  obtain ⟨hiy,him⟩ := mem_erase.mp hi'
  simp only [cap,Node.star,(root r).make_in him,if_neg hix,if_neg hiy]

end RandomAccess
end

/-! ### 19. Lifting the two maps -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type} [Fintype V]

def lift {r : V} {a b : V → V} (I : Index (root r).ok Change a b) :
    Index Tree Pivot (Edges r a) (Edges r b) where
  count := I.count
  atRank := fun i => Edges r (I.atRank i)
  rank := fun G => I.rank (orient r G)
  pos := I.pos
  fits i hi := arrow_tree (I.fits _ hi)
  whereIs G hg := I.whereIs _ (orient_spec r hg).1
  read G hg := by
    rw [I.read _ (orient_spec r hg).1,(orient_spec r hg).2]
  write i hi := by
    rw [orient_edges (I.fits i hi),I.write i hi]
  first := congrArg (Edges r) I.first
  last := congrArg (Edges r) I.last
  jump i hi := pivot_step (I.fits i (by omega)) (I.fits _ hi) (I.jump i hi)

/-- The same indexing supports both directions of random access,
    including the last-to-first pivot after forgetting orientation. -/
theorem cayley (r : V) (h : 3 ≤ Fintype.card V) :
    ∃ a b : V → V, ∃ I : Index (root r).ok Change a b,
      I.count = Fintype.card V ^ (Fintype.card V - 2) ∧
      Pivot (Edges r b) (Edges r a) ∧ ∃ t, Fast I t := by
  have ha := free_count r
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp (show 1 < (root r).A.card by omega)
  obtain ⟨I,t,ht⟩ := (root r).narrow hx hy hn (root_exits r) (cap_good hx hy hn)
  refine ⟨_,_,I,?_,pivot_seam hx hy hn,t,ht⟩
  rw [I.card]
  change (root r).size = _
  rw [(root r).exact_size (by omega),root_exits,card_singleton,one_mul,ha]
  rfl

theorem cyclic_pivot (r : V) (h : 3 ≤ Fintype.card V) :
    ∃ A B : Graph V, ∃ I : Index Tree Pivot A B,
      I.count = Fintype.card V ^ (Fintype.card V - 2) ∧
      Pivot (I.atRank (I.count-1)) (I.atRank 0) ∧
      ∃ t : Plan V, t.count = I.count ∧ t.good ∧ t.depth ≤ Fintype.card V ^ 4 ∧
        (∀ i, i < I.count → Edges r (t.look i) = I.atRank i) ∧
        (∀ G, Tree G → t.find (orient r G) = I.rank G) := by
  obtain ⟨a,b,I,eq,last,t,ht⟩ := cayley r h
  refine ⟨_,_,lift I,eq,?_,t,ht.width,ht.correct,ht.routable.trans potential_le,?_,?_⟩
  · rw [(lift I).first,(lift I).last]
    exact last
  · exact fun i hi => congrArg (Edges r) (ht.reader i hi)
  exact fun _ hg => ht.writer _ (orient_spec r hg).1

end RandomAccess
end

/-! ### 20. Route strings have the interval property -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type}

namespace Plan

/-- Route bits are computed by tests on the input parent array. Reading
    bit zero at the right means route prefixes are codeword suffixes.
    Pad with zeros on reaching a leaf. -/
def digit : Plan V → ℕ → (V → V) → Bool
  | leaf _, _, _ => false
  | fork _ _ x y U _ _, 0, p => decide ((p x,p y) ∈ U)
  | fork _ _ x y U l r, k+1, p =>
    if (p x,p y) ∈ U then l.digit k p else r.digit k p

def shares (t : Plan V) (m : ℕ) (p q : V → V) : Prop :=
  ∀ k < m, t.digit k p = t.digit k q

def between (a b c : ℕ) := (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

variable {l r : Plan V} {n : ℕ} {b : Bool} {x y : V} {U : Finset (V × V)}
  {p q z : V → V} {m : ℕ}

lemma shares_fork :
    (fork n b x y U l r).shares (m+1) p q ↔
      ((p x,p y) ∈ U ∧ (q x,q y) ∈ U ∧ l.shares m p q) ∨
      ((p x,p y) ∉ U ∧ (q x,q y) ∉ U ∧ r.shares m p q) := by
  constructor
  · intro h
    have e : (p x,p y) ∈ U ↔ (q x,q y) ∈ U := by simpa [digit] using h 0 (by omega)
    by_cases hp : (p x,p y) ∈ U
    · exact Or.inl ⟨hp,e.mp hp,fun k hk => by
        simpa only [digit,if_pos hp,if_pos (e.mp hp)] using h (k+1) (by omega)⟩
    exact Or.inr ⟨hp,e.not.mp hp,fun k hk => by
      simpa only [digit,if_neg hp,if_neg (e.not.mp hp)] using h (k+1) (by omega)⟩
  intro h k hk
  rcases h with ⟨hp,hq,hs⟩ | ⟨hp,hq,hs⟩ <;> cases k with
  | zero => simp [digit,hp,hq]
  | succ k => simp [digit,hp,hq,hs k (by omega)]

lemma distinguishes (t : Plan V) (hm : t.depth ≤ m) (h : t.shares m p q) :
    t.find p = t.find q := by
  induction t generalizing m with
  | leaf => rfl
  | fork n b x y U l r left right =>
    rw [depth] at hm
    cases m with
    | zero => omega
    | succ m =>
      rcases shares_fork.mp h with ⟨hp,hq,hs⟩ | ⟨hp,hq,hs⟩
      · simp only [find, if_pos hp, if_pos hq, left (by omega) hs]
      simp only [find, if_neg hp, if_neg hq, right (by omega) hs]

lemma limited (t : Plan V) (p : V → V) (h : t.good) : t.find p < t.count := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | fork n b x y U l r left right =>
    obtain ⟨e,h₁,h₂⟩ := h
    have hl := left h₁
    have hr := right h₂
    rw [count]; simp only [find]
    split_ifs <;> omega

lemma interval (t : Plan V) (g : t.good)
    (h : between (t.find p) (t.find q) (t.find z))
    (a : t.shares m p z) : t.shares m p q := by
  induction t generalizing m with
  | leaf => exact fun _ _ => rfl
  | fork n b x y U l r left right =>
    cases m with
    | zero => exact fun k h => (Nat.not_lt_zero k h).elim
    | succ m =>
      obtain ⟨e,gl,gr⟩ := g
      have l1 := l.limited p gl
      have l2 := l.limited q gl
      have l3 := l.limited z gl
      have r1 := r.limited p gr
      have r2 := r.limited q gr
      have r3 := r.limited z gr
      rw [shares_fork]
      rcases shares_fork.mp a with ⟨hp,hz,hs⟩ | ⟨hp,hz,hs⟩
      · by_cases hq : (q x,q y) ∈ U
        · refine Or.inl ⟨hp,hq,left gl ?_ hs⟩
          simp only [find,if_pos hp,if_pos hq,if_pos hz,between] at h
          unfold between
          split_ifs at h <;> omega
        simp only [find,if_pos hp,if_neg hq,if_pos hz,between] at h
        split_ifs at h <;> omega
      by_cases hq : (q x,q y) ∈ U
      · simp only [find,if_neg hp,if_pos hq,if_neg hz,between] at h
        split_ifs at h <;> omega
      refine Or.inr ⟨hp,hq,right gr ?_ hs⟩
      simp only [find,if_neg hp,if_neg hq,if_neg hz,between] at h
      unfold between
      split_ifs at h <;> omega

end Plan

end RandomAccess
end

/-! ### 21. The joint statement -/

open Finset
open scoped Classical
noncomputable section
namespace RandomAccess
variable {V : Type} [Fintype V]

def code (r : V) (t : Plan V) (G : Graph V) (k : Fin (Fintype.card V ^ 4)) :=
  t.digit k.val (orient r G)

def suffix (r : V) (t : Plan V) (m : ℕ) (G H : Graph V) :=
  ∀ k : Fin (Fintype.card V ^ 4), k.val < m → code r t G k = code r t H k

/-- A single certificate for pivot cyclicity, inverse maps on all
    unrooted trees, routing complexity and the genlex property. -/
structure Access (r : V) {a b : Graph V} (I : Index Tree Pivot a b) (t : Plan V) : Prop where
  width : I.count = Fintype.card V ^ (Fintype.card V - 2)
  seam : Pivot (I.atRank (I.count-1)) (I.atRank 0)
  cached : t.count = I.count
  clean : t.good
  depth : t.depth ≤ Fintype.card V ^ 4
  unrank : ∀ i, i < I.count → Edges r (t.look i) = I.atRank i
  rank : ∀ G, Tree G → t.find (orient r G) = I.rank G
  unique : ∀ G H, Tree G → Tree H → code r t G = code r t H → G = H
  genlex : ∀ m ≤ Fintype.card V ^ 4, ∀ i j k, i ≤ j → j ≤ k → k < I.count →
    suffix r t m (I.atRank i) (I.atRank k) → suffix r t m (I.atRank i) (I.atRank j)

theorem indexed_pivot_code (r : V) (h : 3 ≤ Fintype.card V) :
    ∃ a b : Graph V, ∃ I : Index Tree Pivot a b, ∃ t : Plan V, Access r I t := by
  obtain ⟨a,b,I,e,w,t,g,hg,hd,uf,rf⟩ := cyclic_pivot r h
  refine ⟨a,b,I,t,e,w,g,hg,hd,uf,rf,?_,?_⟩
  · intro G H hG hH he
    have hs : t.shares (Fintype.card V ^ 4) (orient r G) (orient r H) :=
      fun i hi => congrFun he ⟨i,hi⟩
    have eq := t.distinguishes hd hs
    rw [rf G hG,rf H hH] at eq
    exact (I.read G hG).symm.trans ((congrArg I.atRank eq).trans (I.read H hH))
  intro m hm i j k ij jk kk a'
  have link : ∀ l, l < I.count → t.find (orient r (I.atRank l)) = l :=
    fun l hl => (rf _ (I.fits l hl)).trans (I.write l hl)
  have h0 : t.shares m (orient r (I.atRank i)) (orient r (I.atRank k)) :=
    fun u hu => a' ⟨u,hu.trans_le hm⟩ hu
  have h1 : Plan.between (t.find (orient r (I.atRank i)))
      (t.find (orient r (I.atRank j))) (t.find (orient r (I.atRank k))) := by
    rw [link i (by omega),link j (by omega),link k kk]
    exact Or.inl ⟨ij,jk⟩
  exact fun z hz => t.interval hg h1 h0 z.val hz

end RandomAccess
end
