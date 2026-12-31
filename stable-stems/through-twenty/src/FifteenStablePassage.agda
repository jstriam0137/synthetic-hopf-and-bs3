{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenStablePassage where

-- Normalize the free coordinate on S¹⁶ by H/2. Restricting to H=0
-- gives exactly the image of S¹⁵, with a unique representative of
-- each stable class.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import SixteenCriticalHopf using
  (module W; A; H; first; absolute; cancel; first-invariant; Even)
import EvenHopfSplitting as Split
import FifteenEtaDeath as Eta

B₁₅ = π'Gr 29 (S₊∙ 15)
Stable = Stem.G 15 0
double = iterate 29 14 2

abstract
  injective : isInjective double
  injective x p = Eta.injective x (cancel x p)

module At (parity : Even) (onto : isSurjective double) where
  fifteen : GroupEquiv B₁₅ Stable
  fifteen = BijectionIsoToGroupEquiv (bijIso double injective onto)

  lift : GroupHom Stable A
  lift = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv fifteen)) first

  abstract
    section : (b : fst Stable) → fst W.E (fst lift b) ≡ b
    section = secEq (fst fifteen)

    lift-zero : (b : fst Stable) → isInKer H (fst lift b)
    lift-zero b = first-invariant (fst (fst (invGroupEquiv fifteen)) b)

  private
    module J = Split.Split H W.E W.square absolute parity
      W.square-suspends-to-zero W.kernel→multiple lift section lift-zero

  open J public using (half; twice-half; free; free-sign; free-H; free-E;
    unique; coordinates; free-point; section-point)
