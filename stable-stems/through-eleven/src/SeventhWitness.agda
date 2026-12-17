{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhWitness where

-- The projective obstruction inside the image of 2·34560 on π₁₄(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (snotz)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.CircleExponents using (Exponent; five)
open import UnstableClient using (seven-three)
open import SevenLowPeriods using (Period; eight; nine; ten; eleven; twelve)
open import SeventhProjective public using (G; Result)
open import SeventhProjective using (construct)
import SeventhMark

scale : GroupHom G G
scale = SeventhMark.scale 34560

abstract
  build : T.∥ Result ∥₁
  build = construct eight ten twelve

  seven : Exponent 2 (π'Gr 6 (S₊∙ 3))
  seven = Chart.period 1 _ seven-three

module At (thirteen : Period 12 34560) where
  open SeventhMark.For 34560 snotz five seven nine eleven thirteen build public
    using (element; nonzero; image; agrees)
