{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixToda where

-- The marked stable ησ² relation already holds on S⁹. Indeed the
-- product descends to S⁷ and the stable kernel there dies under E².
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Vanishing using (fourth-stem)
open import MarkedSeventh using (seventh-stem-at-one)
open import LowProducts using (ν; η)
open import SuspensionComposition using (module Post)
open import FourteenthOctonion using (post; mark; module C)
open import FourteenOctonionKernel using (σ²₉)
open import FourteenthDescent using (module Nine; E₈)
open import FourteenTwelfthSplit using (E₁₀)
open import TenBinaryChart using (σ²₁₀; σ²₁₁)
open import NineteenSquareLine using (first; identifies)
open import FifteenMiddleDifferential using (rise; module At)
open import FifteenThroughSeven using (injective)
open import NineSeparation using (live)
import BS3OctonionicProjection as Oct
import FifteenOctonionCoordinates as D
import FifteenEta
import FifteenEtaSquare
import HigherStems.Toda as Toda
open IsGroupHom
open S using (∣_∣₂)

v = σ 0 ∘∙ σ 7
h = suspMap 22 v
module Bracket = Toda.Bracket (ν 1) (η 6) h
private
  u = fst post C.generator
  x = fst (π'∘∙Hom 21 (η 4)) u
  module J = At live injective
  abstract
    stable : isInKer rise x
    stable = injective (fst rise x) (Post.natural 21 7 6 (η 4) 10 u
      ∙ cong (fst FifteenEta.product) mark ∙ FifteenEtaSquare.vanishes)

    lower : isInKer D.double x
    lower = T.rec (S.squash₂ _ _) (λ { (a , p) → cong (fst D.double) (sym p)
      ∙ D.killed a }) (J.low x stable)

abstract
  square : σ²₁₀ ≡ ∣ h ∣₂
  square = cong (fst Nine.E) (cong (fst E₈)
    (cong (fst post) (seventh-stem-at-one 6)) ∙ Post.natural 21 14 7 Oct.projection 1 ∣ σ 6 ∣₂)

  suspended : ∣ suspMap 23 h ∣₂ ≡ first
  suspended = cong (fst E₁₀) (sym square) ∙ identifies

  right : ∣ η 6 ∘∙ h ∣₂ ≡ 1π' 24
  right = cong (fst (π'∘∙Hom 23 (η 6))) (sym square)
    ∙ sym (Post.natural 21 7 6 (η 4) 2 u) ∙ lower

  exists : T.∥ Bracket.Candidate ∥₁
  exists = Bracket.from-null-classes (isContr→isProp (fourth-stem 0) _ _) right
