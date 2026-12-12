{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TripledStem where

-- Bound the image of tripling on π₈(S⁵), using only the small
-- Cayley-Dickson projection and the James calculation on π₆(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (isEquiv; idIsEquiv; invEq; secEq)
open import Cubical.Data.Int.Base using (pos; -_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙; ptSn)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (kernel-read)
open import StemThree.CyclicCoordinateBound using (coordinate-bound)
import HopfKernel.WhiteheadSquare as Squares
open Squares.Four using (whitehead-invariant-signed)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.TripleSix using (three-bound)
import StemSeven.TripleImage as Scale
import SyntheticGeometry.BS3.Selected.HopfStage as CD
import CayleyDicksonPointedProjection as Hopf
import StemThree.QuaternionicFiniteBound as Finite

q : Map
q = Hopf.projection-pointed

chart : Chart q
chart = Hopf.Q.fibre-merely-pointed-sphere

private
  l : isEquiv (CD.sphere3-multiply (ptSn 3))
  l = subst isEquiv (sym (funExt CD.sphere3-unit-left)) (idIsEquiv _)
  r : isEquiv (λ a → CD.sphere3-multiply a (ptSn 3))
  r = subst isEquiv (sym (funExt CD.sphere3-unit-right)) (idIsEquiv _)
  module F = Finite.Construction (ptSn 3) CD.sphere3-multiply l r
    using (module W; G; H; into-stem; zero-lift)
  module W = F.W

abstract
  bound : ImageBound 8 (pos 3 ℤ[ π'Gr 7 (S₊∙ 5) ]·_)
  bound = Scale.At.bound W.G W.GΣ F.G (π'Gr 5 (S₊∙ 3))
    (π'-comm 6 {A = S₊∙ 5}) W.E W.suspension-onto F.H F.into-stem F.zero-lift
    W.square whitehead-invariant-signed W.square-suspends-to-zero
    (Hopf.Q.fibre-groups-merely-spherical 5) three-bound
