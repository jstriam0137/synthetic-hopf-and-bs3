{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFifthSquare where

-- The marked octonionic square desuspends to S⁸. After composing
-- it with η₇ the stable value vanishes, and ν₅ E kills the error.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import FifteenThroughSeven using (injective)

private module NuFifteenKernel where
  -- The kernel from the fifteenth stem on S⁷ is δ times the
  -- eighth stem. Its suspension is a Whitehead product.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import StableStems.Range using (module Stem)
  open import FifteenSevenLower using (B₇; two)
  open import FifteenOctonionCoordinates using (D; value)
  open import FifteenMiddleDifferential using (rise; module At)
  open import NineSeparation using (live)
  import NuOctonionicKernel

  private module K = NuOctonionicKernel.At 21
  open K public using (G) renaming (act to post)

  private
    e = fst (Stem.step 8 4)
    abstract
      off : (x : fst (Stem.G 8 5)) → isInKer post (fst D x)
      off x = cong (fst K.post) (value x) ∙ K.kills (λ y → T.∣ invEq e y , secEq e y ∣₁) x (two x)

  abstract
    kills : (x : fst B₇) → isInKer rise x → isInKer post x
    kills x q = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (fst post) (sym t) ∙ off v })
      (At.low live injective x q)

open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import LowProducts using (η; ν)
import FifthComposition
open import SuspensionComposition using (module Post)
open import FourteenthOctonion using (post; mark; module C)
open import FourteenOctonionKernel using (σ²₉)
open import FifteenMiddleDifferential using (rise)
import FifteenEta
import FifteenEtaSquare
module K = NuFifteenKernel

private
  u = fst post C.generator
  x = fst (π'∘∙Hom 21 (η 4)) u
  abstract
    stable : isInKer rise x
    stable = injective (fst rise x) (Post.natural 21 7 6 (η 4) 10 u
      ∙ cong (fst FifteenEta.product) mark ∙ FifteenEtaSquare.vanishes)

    zero : isInKer (π'∘∙Hom 22 (ν 0)) (fst (π'∘∙Hom 22 (η 5)) σ²₉)
    zero = cong (fst (π'∘∙Hom 22 (ν 0))) (sym (Post.natural 21 7 6 (η 4) 1 u))
      ∙ K.kills x stable

abstract
  kills : (v : S₊∙ 9 →∙ S₊∙ 5) → isInKer (π'∘∙Hom 22 v) σ²₉
  kills = FifthComposition.At.kills 22 σ²₉ zero
