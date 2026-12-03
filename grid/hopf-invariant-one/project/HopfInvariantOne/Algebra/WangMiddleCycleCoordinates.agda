{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMiddleCycleCoordinates where

-- Every actual middle-weight cycle is determined by the two
-- coefficients at the left and right path through vertex three.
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
import HopfInvariantOne.Algebra.WangMiddleColumns as Col
import HopfInvariantOne.Algebra.WangMiddleBasisRows as Table
import HopfInvariantOne.Algebra.WangMiddleCoordinateLaws as Law
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.MayBigradedSecondPage as Page
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ScalarBasisRead as Scalar
import HopfInvariantOne.Algebra.ScalarSingletonSupport as One

module At (d r : ℕ) (degree : d ≡ Family.At.d (suc r)) where
  private
    k = 5 + r
    p = 8 + (r + r)
    module C = Col.At d r degree
    module T = Table.At d r degree
    module L = Law.At r
    module M = Tri.Construction d p 2
    module Q = Page.InDegree.Page d p 1
    Id = M.Index
    module B = M.Basis
    module S (f : Id → Bool) = Scalar.Construction Id f
    get = λ (q : Col.Label) (i : Id) → Law.flag q (C.label i)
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
    module Base = T.Base.Row.WithTable (joint (get Col.fork) (get Col.pair)) T.Base.table
    module Triple (a : ℕ) (h : 3 + a < k) = T.Triple.Row.WithTable a h
      (joint (get Col.fork) (joint (get (Col.left a)) (get (Col.right a)))) (T.Triple.table a h)
    module Adjacent (a : ℕ) (h : 4 + a < k) = T.Adjacent.Row.WithTable a h
      (joint (get (Col.left a)) (get (Col.left (suc a)))) (T.Adjacent.table a h)

    laws : (z : Q.Cycles .fst) → L.Rows (coordinate z)
    laws z .L.Rows.pair = sym (add (get Col.fork) (get Col.pair) (decode z)) ∙ Base.on-cycle (z .fst) (z .snd)
    laws z .L.Rows.triple a h = cong (coordinate z Col.fork ⊕_) (sym (add (get (Col.left a)) (get (Col.right a)) (decode z)))
      ∙ sym (add (get Col.fork) (joint (get (Col.left a)) (get (Col.right a))) (decode z))
      ∙ Triple.on-cycle a h (z .fst) (z .snd)
    laws z .L.Rows.adjacent a h = sym (add (get (Col.left a)) (get (Col.left (suc a))) (decode z))
      ∙ Adjacent.on-cycle a h (z .fst) (z .snd)

    abstract
      finite : isFinSet Id
      finite = M.finite
      disc : Discrete Id
      disc = isFinSet→Discrete finite
    module V = One.Construction Id disc finite
    singleton : (l : Col.Label) (i j : Id) → get l i ≡ true → get l j ≡ true → i ≡ j
    singleton l i j x y = C.injective i j (Law.selected l (C.label i) x ∙ sym (Law.selected l (C.label j) y))
    module Test (l : Col.Label) = V.Selection (get l) (singleton l)
    valid : (l : Col.Label) → C.Valid l → L.Valid l
    valid Col.fork h = zero-<suc
    valid Col.pair h = zero-<suc
    valid (Col.left _) h = h
    valid (Col.right _) h = h

  coordinates : Q.Cycles .fst → Bool × Bool
  coordinates z = coordinate z (Col.left 0) , coordinate z (Col.right 0)

  injective : (x y : Q.Cycles .fst) → coordinates x ≡ coordinates y → x ≡ y
  injective x y e = Q.cycle≡ (sym (secEq (M.equivalence .fst) (x .fst))
    ∙ cong (M.equivalence .fst .fst) (V.ext (decode x) (decode y) all)
    ∙ secEq (M.equivalence .fst) (y .fst))
    where
    module Compare = L.Compare (coordinate x) (coordinate y) (laws x) (laws y) (cong fst e) (cong snd e)
    all : (i : Id) → V.point i .fst (decode x) ≡ V.point i .fst (decode y)
    all i = Test.at-selected l i (Law.self l) (decode x)
      ∙ Compare.agree l (valid l (C.valid i)) ∙ sym (Test.at-selected l i (Law.self l) (decode y))
      where l = C.label i
