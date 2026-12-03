{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.EmptyPrefixProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; _and_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.List as L
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Rows
import HopfInvariantOne.Algebra.NativePolynomialRowInduction as Ind
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Word

module At (m : ℕ) (u : E.Tape 0) (t : E.Tape m) where
  private
    module A = CommRingStr (Full.C m .snd)
    module U = CommRingStr (Full.C 0 .snd)
    identity : ∀ y → Cat.rightHom 0 m .fst y ≡ y
    identity = Cat.hom-agreement (Cat.rightHom 0 m) (idCommRingHom (Full.C m))
      (λ i k → Cat.Renaming.ξ-image (Cat.right 0 m) i k)
    base : ∀ y → Cat.concatenate 0 m U.1r y ≡ y
    base y = cong₂ A._·_ (IsCommRingHom.pres1 (Cat.leftHom 0 m .snd)) (identity y) ∙ A.·IdL y
    one : E.read 0 u .fst U.1r ≡ true
    one = sym (Word.matching L.[] tt (λ ()))

  split : ∀ x y → E.read m t .fst (Cat.concatenate 0 m x y) ≡
    E.read 0 u .fst x and E.read m t .fst y
  split x y = Ind.At.on-rows 0 Scalars f g (λ _ → cong (E.read m t .fst) (base y)
    ∙ sym (cong (_and v) one)) x
    where
    v = E.read m t .fst y
    f = compGroupHom (Cat.leftLinear 0 m y) (E.read m t)
    multiply : AbGroupHom Scalars Scalars
    multiply = (_and v) , makeIsGroupHom (λ a b → CommRingStr.·DistL+ (BoolCR .snd) a b v)
    g = compGroupHom (E.read 0 u) multiply
