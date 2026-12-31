{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenThirdInput where

-- Retain the two kernel markings of the previous chart, independently
-- of the choices of a Moore lift and of a bracket representative.
open import Cubical.Foundations.Prelude hiding (lower; lift)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import ChosenCharts using (C)
open import CyclicPlaneKernel using (line; plane; half)
open import KleinByKlein using (Model)
open import SplitKernel using (e₁; e₂)
open import SeventeenThirdIntegral using (P; module With)
open import SeventeenThirdBinary using (module On)
open import SeventeenJamesKernel using (axes)
open import SeventeenSuspension using (G)
open import FifteenFifthInclusion using (x)
import FifteenThirdBinary as Previous
import SeventeenSecondLift as Second
import JamesTest
import ReflectingJamesReadout as James

embed : GroupHom Model P
embed = (λ u → u , fzero) , makeIsGroupHom (λ _ _ → refl)

module At (a : GroupEquiv P G) where
  lower = compGroupHom embed (GroupEquiv→GroupHom a)
  Marked = (fst lower half ≡ fst axes e₁) × (fst lower (fst plane e₂) ≡ fst axes e₂)

private
  module Over (p : JamesTest.Agreement James.james) where
    module A = On James.james p using (module Basis; module M)

    abstract
      choose : T.∥ Σ[ a ∈ GroupEquiv P G ] At.Marked a ∥₁
      choose = T.map2 (λ { (v , t , r) (w , z , s , u) →
        let module L = A.Basis.Chart w v z t s r u
            module M = With L.chart
        in M.chart , M.first half ∙ L.half-axis , M.first (fst plane e₂) ∙ L.last-axis })
        (A.M.exists x (snd (fst (fst Previous.chart) fone))) (Second.At.hit James.james p)

abstract
  marked : T.∥ Σ[ a ∈ GroupEquiv P G ] At.Marked a ∥₁
  marked = T.rec T.squash₁ Over.choose James.comparison
