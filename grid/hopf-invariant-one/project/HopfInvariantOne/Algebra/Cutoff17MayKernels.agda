{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17MayKernels where

-- For weight greater than three, the four private outgoing rows kill
-- their individual coordinates. The remaining middle-weight kernel is
-- determined by the two coordinates of the paths through vertex three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; zero-<suc)
open import Cubical.Data.Bool.Base using (Bool; true; false; _⊕_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinSet using (isFinSet; isFinSet→Discrete)
open import Cubical.Relation.Nullary using (Discrete)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.Cutoff17MayColumns as Col
import HopfInvariantOne.Algebra.Cutoff17MayRows as Table
import Cubical.Data.Empty as Empty
open import Cubical.Data.Bool.Properties using (false≢true)
import HopfInvariantOne.Algebra.ScalarCycleQuotientBound as Quot
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.MayBigradedSecondPage as Page
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ScalarBasisRead as Scalar
import HopfInvariantOne.Algebra.ScalarSingletonSupport as One

open Col.Label
private
  xor-zero : (a b : Bool) → a ⊕ b ≡ false → a ≡ b
  xor-zero false false h = refl
  xor-zero false true h = Empty.rec (false≢true (sym h))
  xor-zero true false h = Empty.rec (false≢true (sym h))
  xor-zero true true h = refl

module At (d p : ℕ) (degree : d ≡ Family.At.d 0) where
  private
    module T = Table.At d p degree
    module C = T.Col
    module M = Tri.Construction d (suc p) 2
    module Q = Page.InDegree.Page d (suc p) 1
    Id = M.Index
    module B = M.Basis
    module S (f : Id → Bool) = Scalar.Construction Id f
    get = λ (q : Col.Label) (i : Id) → Table.flag q (C.label i)
    joint : (Id → Bool) → (Id → Bool) → Id → Bool
    joint = λ (f g : Id → Bool) i → f i ⊕ g i
    decode = λ (z : Q.Cycles .fst) → invEq (M.equivalence .fst) (z .fst)
    add : (f g : Id → Bool) (x : B.Total .fst) → S.read (joint f g) .fst x ≡ S.read f .fst x ⊕ S.read g .fst x
    add f g = B.hom-agreement AC.Scalars (S.read (joint f g)) total basis
      where
      total = addGroupHom B.Total AC.Scalars (S.read f) (S.read g)
      basis : (i : Id) (u : Bool) → S.read (joint f g) .fst (B.basis i .fst u) ≡ total .fst (B.basis i .fst u)
      basis i true = S.on-basis (joint f g) i ∙ sym (cong₂ _⊕_ (S.on-basis f i) (S.on-basis g i))
      basis i false = cong (S.read (joint f g) .fst) (IsGroupHom.pres1 (B.basis i .snd))
        ∙ IsGroupHom.pres1 (S.read (joint f g) .snd) ∙ sym (IsGroupHom.pres1 (total .snd))
        ∙ cong (total .fst) (sym (IsGroupHom.pres1 (B.basis i .snd)))
    coordinate : Q.Cycles .fst → Col.Label → Bool
    coordinate = λ (z : Q.Cycles .fst) l → S.read (get l) .fst (decode z)

    module Row (r : Table.Row) = T.Actual.WithTable r (λ i → Table.bits r (C.label i)) (T.table r)
    law-pair : (z : Q.Cycles .fst) → coordinate z fork1 ≡ coordinate z pair
    law-pair z = xor-zero _ _ (sym (add (get fork1) (get pair) (decode z)) ∙ Row.on-cycle Table.paired (z .fst) (z .snd))
    law-triple : (z : Q.Cycles .fst) → coordinate z fork1 ≡ coordinate z left3 ⊕ coordinate z right3
    law-triple z = xor-zero _ _ (cong (coordinate z fork1 ⊕_) (sym (add (get left3) (get right3) (decode z)))
      ∙ sym (add (get fork1) (joint (get left3) (get right3)) (decode z)) ∙ Row.on-cycle Table.triple (z .fst) (z .snd))
    abstract
      finite : isFinSet Id
      finite = M.finite
      disc : Discrete Id
      disc = isFinSet→Discrete finite
    module V = One.Construction Id disc finite
    singleton : (l : Col.Label) (i j : Id) → get l i ≡ true → get l j ≡ true → i ≡ j
    singleton l i j x y = C.injective i j (Table.selected l (C.label i) x ∙ sym (Table.selected l (C.label j) y))
    module Test (l : Col.Label) = V.Selection (get l) (singleton l)
    same : (x y : Q.Cycles .fst) → ((l : Col.Label) → suc (suc p) ≡ Col.weight l → coordinate x l ≡ coordinate y l) → x ≡ y
    same x y agree = Q.cycle≡ (sym (secEq (M.equivalence .fst) (x .fst))
      ∙ cong (M.equivalence .fst .fst) (V.ext (decode x) (decode y) all)
      ∙ secEq (M.equivalence .fst) (y .fst))
      where
      all : (i : Id) → V.point i .fst (decode x) ≡ V.point i .fst (decode y)
      all i = Test.at-selected l i (Table.self l) (decode x) ∙ agree l (C.weighted i) ∙ sym (Test.at-selected l i (Table.self l) (decode y))
        where l = C.label i
    row-equal : (r : Table.Row) (x y : Q.Cycles .fst) →
      S.read (λ i → Table.bits r (C.label i)) .fst (decode x) ≡ S.read (λ i → Table.bits r (C.label i)) .fst (decode y)
    row-equal r x y = Row.on-cycle r (x .fst) (x .snd) ∙ sym (Row.on-cycle r (y .fst) (y .snd))

  coordinates : Q.Cycles .fst → Bool × Bool
  coordinates z = coordinate z left3 , coordinate z right3
  module Nonminimal (above : suc (suc p) ≡ 3 → Empty.⊥) where
    injective : (x y : Q.Cycles .fst) → coordinates x ≡ coordinates y → x ≡ y
    injective x y h = same x y compare
      where
      f = law-triple x ∙ cong₂ _⊕_ (cong fst h) (cong snd h) ∙ sym (law-triple y)
      compare : (l : Col.Label) → suc (suc p) ≡ Col.weight l → coordinate x l ≡ coordinate y l
      compare fork0 _ = row-equal Table.initial x y
      compare fork1 _ = f
      compare fork2 _ = row-equal Table.interior x y
      compare standard e = Empty.rec (above e)
      compare pair _ = sym (law-pair x) ∙ f ∙ law-pair y
      compare left3 _ = cong fst h
      compare right3 _ = cong snd h
      compare square _ = row-equal Table.odd x y
      compare mixed _ = row-equal Table.exceptional x y

    vanish : (ordinary : suc (suc p) ≡ 7 → Empty.⊥) → (z : Q.Homology .fst) → z ≡ Q.Hg.0g
    vanish ordinary = Quot.Construction.quotient-zero (Page.InDegree.complex d (suc p) 1) cycles-zero
      where
      cycles-zero : (z : Q.Cycles .fst) → z ≡ Q.Zg.0g
      cycles-zero z = same z Q.Zg.0g compare
        where
        compare : (l : Col.Label) → suc (suc p) ≡ Col.weight l → coordinate z l ≡ coordinate Q.Zg.0g l
        compare fork0 _ = row-equal Table.initial z Q.Zg.0g
        compare fork1 e = Empty.rec (ordinary e)
        compare fork2 _ = row-equal Table.interior z Q.Zg.0g
        compare standard e = Empty.rec (above e)
        compare pair e = Empty.rec (ordinary e)
        compare left3 e = Empty.rec (ordinary e)
        compare right3 e = Empty.rec (ordinary e)
        compare square _ = row-equal Table.odd z Q.Zg.0g
        compare mixed _ = row-equal Table.exceptional z Q.Zg.0g
