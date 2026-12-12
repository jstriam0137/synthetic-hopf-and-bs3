{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.QuaternionicBoundaryCore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; isEquiv; idIsEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙; ptSn)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Iso)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import StableStems.HalfOrder as Half
open import StemSeven.CoprimeSplit using (product)
import StemThree.QuaternionicFiniteBound as Finite
import StableHopfMultiple as Multiples
import StableStems.IntegralCoordinates as Integral
import SyntheticGeometry.BS3.Selected.HopfStage as CD
import StemSeven.JamesFibre as James

private
  l : isEquiv (CD.sphere3-multiply (ptSn 3))
  l = subst isEquiv (sym (funExt CD.sphere3-unit-left)) (idIsEquiv _)
  r : isEquiv (λ a → CD.sphere3-multiply a (ptSn 3))
  r = subst isEquiv (sym (funExt CD.sphere3-unit-right)) (idIsEquiv _)
  module F = Finite.Construction (ptSn 3) CD.sphere3-multiply l r
  module Q = F.Q
  module W = F.W
  module Exact (n : ℕ) = Multiples.Multiple.ExactColumn n F.G Q.degree-to-hopf Q.connecting7
    Q.integer-exact-at-pi7S4 Q.hopf-class Q.degree-one-is-hopf
  module Coordinates = Integral.Split Q.degree-to-hopf Q.connecting7 F.H
    Q.integer-exact-at-pi7S4 Q.connecting7-surjective
    (subst (λ a → Multiples.Signed 1 (fst F.H a)) (sym Q.degree-one-is-hopf) F.Cal.projection-unit)

module FromGenerator (chart : GroupEquiv (ℤGroup/ 24) W.GΣ)
  (one : fst (fst chart) (1 , tt) ≡ Q.suspended-hopf-class) where
  private
    boundary = fst Q.connecting7 W.square
    module Twelve = Half.FromDoubles.Chart 10 Q.suspended-hopf-class boundary chart one
      (Exact.stable→boundary 12 F.Cal.projection-unit)
      (λ k → Exact.boundary→stable k F.Cal.projection-unit) F.fibre-bound
    finite = Twelve.equivalence

  module Spherical = James.On Q.projection-pointed Q.fibre-merely-pointed-sphere
  sphere = invGroupEquiv (π'Iso 5 Spherical.chart)
  normal : GroupEquiv (DirProd ℤGroup F.G) (DirProd ℤGroup (ℤGroup/ 12))
  normal = product idGroupEquiv (invGroupEquiv finite)

  -- This generator is the connecting image of the Whitehead square,
  -- read through the canonical pointed identification of the fibre.
  six-three : GroupEquiv (ℤGroup/ 12) (π'Gr 5 (S₊∙ 3))
  six-three = compGroupEquiv finite sphere

  six-three-one : fst (fst six-three) (1 , tt) ≡ fst (fst sphere) boundary
  six-three-one = cong (fst (fst sphere)) Twelve.marked

  seven-four : GroupEquiv (π'Gr 6 (S₊∙ 4)) (DirProd ℤGroup (ℤGroup/ 12))
  seven-four = compGroupEquiv Coordinates.coordinates normal

  seven-four-β : (a : fst W.G) → fst (fst seven-four) a ≡
    (fst F.H a , invEq (fst finite) (fst Q.connecting7 a))
  seven-four-β a = cong (fst (fst normal)) (Coordinates.coordinates-β a)
