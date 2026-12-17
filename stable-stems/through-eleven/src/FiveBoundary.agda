{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveBoundary where

-- A concrete bottom class in the five-fold loop space of the fibre.
-- If it kills g then the sixth suspension of g factors through 3ι₁₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed; suspFun; ΩSuspAdjointIso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import TripleSphereFibre using (three; Y; module F)
open import CellObstruction using (Null)
open import BoundaryTest using (module Adj; module Fibre)
open import SuspendedClasses using (up∙; normalize; pointed)

private
  module K = Fibre three (toSuspPointed (S₊∙ 10))
  module V₉ = Adj {S₊∙ 9} K.test
  module V₈ = Adj {S₊∙ 8} V₉.lower
  module V₇ = Adj {S₊∙ 7} V₈.lower
  module V₆ = Adj {S₊∙ 6} V₇.lower
  module V₅ = Adj {S₊∙ 5} V₆.lower

v : S₊∙ 5 →∙ Y
v = V₅.lower

abstract
  obstruction : (g : S₊∙ 12 →∙ S₊∙ 5) → Null (fst v ∘ fst g) →
    isInIm (F.A→B 17) ST.∣ up∙ 6 g ∣₂
  obstruction g z = T.map (λ { (u , e) → ST.∣ u ∣₂ ,
      pointed (isConnectedSubtr 3 9 (sphereConnected 11))
        (three ∘∙ u) (suspMap 16 (up∙ 5 g))
          (e ∙ funExt λ { north → refl ; south → refl ; (merid a i) → refl })
      ∙ cong ST.∣_∣₂ (sym (normalize 16 (up∙ 5 g))) })
    (K.At.factor (up∙ 5 g)
      (V₉.raise (fst (up∙ 4 g)) (V₈.raise (fst (up∙ 3 g))
        (V₇.raise (fst (up∙ 2 g)) (V₆.raise (suspFun (fst g)) (V₅.raise (fst g) z))))))
