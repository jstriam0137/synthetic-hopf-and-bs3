{-# OPTIONS --safe --cubical --guardedness #-}
module BS3SuspensionKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π')
import HopfKernel.Brunerie as B
import SyntheticGeometry.BS3.Closed as Closed

module Quaternionic where
  open B.Quaternionic using (E; IsMultiple)
  class : π' 7 (S₊∙ 4)
  class = ∣ Closed.Quaternionic.hopf-pointed ∣₂
  kernel→multiple : isInKer E class → IsMultiple class
  kernel→multiple = B.Quaternionic.kernel→multiple class
  multiple→kernel : IsMultiple class → isInKer E class
  multiple→kernel = B.Quaternionic.multiple→kernel class

module Octonionic where
  open B.Octonionic using (E; IsMultiple)
  class : π' 15 (S₊∙ 8)
  class = ∣ Closed.Octonion.projection ∣₂
  kernel→multiple : isInKer E class → IsMultiple class
  kernel→multiple = B.Octonionic.kernel→multiple class
  multiple→kernel : IsMultiple class → isInKer E class
  multiple→kernel = B.Octonionic.multiple→kernel class
