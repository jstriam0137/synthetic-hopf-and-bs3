{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CompactSplit where

-- The eight-skeleton shortens the two-primary exponents to eight
-- downstairs and 128 in the stable group.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.CoprimeSplit using (product)
open import StemSeven.FromThree using (S)
open import StemSeven.Projection using (G)
open import StemSeven.Stable using (K; bridge)
open import StemSeven.SixOdd using (module Low)
open import StemSeven.StableTorsion using (module Stable; module At)
open import StemSeven.StableSplit using (Period; extension; along)
open import StemSeven.SixKernel using (E)
open import StemSeven.BinaryPeriod using (NineFive; bound)
import StemSeven.TorsionTransfer as TT
import StemSeven.CoprimeSplit as CRT

private
  module L = CRT.On S (π'-comm 8 {A = S₊∙ 3})
  module H = CRT.On G (π'-comm 14 {A = S₊∙ 9})
  module P = L.Split 15 8 (TT.inverse 15 8 2 1 refl)
  module Q = H.Split 5 1152 (TT.inverse 5 1152 3 691 refl)
  module R = H.Split 9 128 (TT.inverse 9 128 5 71 refl)

Source = GroupEquiv (DirProd (ℤGroup/ 15) (Low.group 8)) S
Target = GroupEquiv (DirProd (ℤGroup/ 5) (DirProd (Stable.group 9) (Stable.group 128))) K

abstract
  source : NineFive → GroupEquiv (ℤGroup/ 15) (Low.group 15) → Source
  source e a = compGroupEquiv (product a idGroupEquiv)
    (compGroupEquiv P.equivalence (L.full 120 (bound e)))

module On (e : NineFive) (down : (x : fst G) → isInIm E (pos 48 ℤ[ G ]· x)) where
  abstract
    high : Period G 5760
    high = extension E 120 48 (bound e) down
    stable : Period K 5760
    stable = along bridge 5760 high

    split : GroupEquiv (ℤGroup/ 5) (Stable.group 5) → Target
    split a = compGroupEquiv
      (product (compGroupEquiv a (invGroupEquiv (At.equivalence 5)))
        (product (invGroupEquiv (At.equivalence 9)) (invGroupEquiv (At.equivalence 128))))
      (compGroupEquiv (product idGroupEquiv R.equivalence)
        (compGroupEquiv Q.equivalence (compGroupEquiv (H.full 5760 high) bridge)))
