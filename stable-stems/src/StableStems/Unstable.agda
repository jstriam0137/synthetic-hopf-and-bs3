{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.Unstable where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Vanishing using (fifth-stem)
import StableStems.IntegralCoordinates as Integral
import StemSeven.SixSplit as Six
open import StemSeven.Projection using (Projection; SphereFibre; A)
open import StemSeven.CoprimeSplit using (product)
import StemSeven.Reduction as Reduction
import StemSeven.BoundarySuspension as Desuspension
open import StemSeven.PrimaryAssembly using (module FromProjection)

private
  lower-fifth : isContr (fst Six.B)
  lower-fifth = fifth-stem 0

  forget-zero : GroupEquiv Six.C ℤGroup
  fst forget-zero = fst , isoToIsEquiv (iso fst (λ z → z , fst lower-fifth)
    (λ _ → refl) (λ { (z , a) → ≡-× refl (snd lower-fifth a) }))
  snd forget-zero = makeIsGroupHom (λ _ _ → refl)

-- The half Hopf invariant is an integral coordinate on π₁₁(S⁶).
eleven-six : GroupEquiv (π'Gr 10 (S₊∙ 6)) ℤGroup
eleven-six = compGroupEquiv Six.chart forget-zero

eleven-six-β : (a : fst Six.A) → fst (fst eleven-six) a ≡ Six.half a
eleven-six-β a = cong fst (Six.formula a)

module Given (h : Projection) (s : SphereFibre h) where
  private
    module R = Reduction.On h s
    module Coordinates = Integral.Split R.col R.∂ Reduction.H R.exact R.onto
      (subst (λ a → Reduction.SZ.Signed (fst Reduction.H a) (pos 1)) (sym R.at-one) R.unit)
    module Boundary = Desuspension.On h s
    module Result = FromProjection h s
    torsion : GroupEquiv R.D (ℤGroup/ 120)
    torsion = compGroupEquiv (invGroupEquiv Boundary.equivalence) (invGroupEquiv Result.sphere-seven)
    orient-fibre : GroupEquiv (DirProd ℤGroup R.D) (DirProd ℤGroup (ℤGroup/ 120))
    orient-fibre = product idGroupEquiv torsion

  -- The Hopf invariant and the fibre boundary give independent coordinates.
  fifteen-eight : GroupEquiv (π'Gr 14 (S₊∙ 8)) (DirProd ℤGroup (ℤGroup/ 120))
  fifteen-eight = compGroupEquiv Coordinates.coordinates orient-fibre

  fifteen-eight-β : (a : fst A) → fst (fst fifteen-eight) a ≡
    (fst Reduction.H a , fst (fst torsion) (fst R.∂ a))
  fifteen-eight-β a = cong (fst (fst orient-fibre)) (Coordinates.coordinates-β a)
