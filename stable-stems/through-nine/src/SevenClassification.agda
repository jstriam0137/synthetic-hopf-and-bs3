{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenClassification where

-- The first three axes come from suspension. The fourth maps to η³
-- under the James homomorphism, so it splits off a copy of C₂.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; isPropIsEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import StableStems.Third using (third-stem)
open import MuClassification using (C₂; Candidate; exists)
open import SixClassification using (A₆; P; at-six)
open import SevenComparison using (James; Agreement; extension)
open import SevenFibre using (E₆)
open import SevenLift using (a; two)
import SevenFibre
import SevenLift
import SevenSplit

A₇ = π'Gr 15 (S₊∙ 7)
Q = DirProd P C₂

private
  W = π'Gr 15 (S₊∙ 13)
  module Half = SevenSplit.Half 23 12 refl W (third-stem 8)
  module S = SevenSplit.Extend A₆ A₇ E₆ (π'-comm 14 {A = S₊∙ 7}) a two
  module With (h : James) (p : Agreement h) where
    module F = SevenFibre.On h (fst p) (snd p)
    module L = SevenLift.On h (fst p) (snd p)
    module D = S.Detect F.injective W F.read F.annihilate F.exact L.detect
      (λ x → Half.unique (fst F.read a) (F.two a) L.detect (fst F.read x) (F.two x))

  abstract
    complete : isEquiv (fst S.hom)
    complete = T.rec (isPropIsEquiv _) (λ { (h , p) → With.D.complete h p }) extension

splitting : GroupEquiv (DirProd A₆ C₂) A₇
splitting = (fst S.hom , complete) , snd S.hom

at-seven : Candidate → GroupEquiv Q A₇
at-seven c = compGroupEquiv (GroupEquivDirProd (at-six c) idGroupEquiv) splitting

abstract
  suspended : (c : Candidate) (x : fst P) →
    fst (fst (at-seven c)) (x , (0 , tt)) ≡ fst E₆ (fst (fst (at-six c)) x)
  suspended c x = S.first _

  extra : (c : Candidate) →
    fst (fst (at-seven c)) (GroupStr.1g (snd P) , (1 , tt)) ≡ a
  extra c = cong (λ z → fst S.hom (z , (1 , tt))) (IsGroupHom.pres1 (snd (at-six c))) ∙ S.last

  sixteen-seven : T.∥ GroupEquiv Q A₇ ∥₁
  sixteen-seven = T.map at-seven exists
