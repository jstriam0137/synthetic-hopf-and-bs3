{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddSpectrum where

-- The nonzero James boundary makes six suspensions an
-- isomorphism on every odd torsion subgroup. Only the two-primary
-- kernel is needed to complete the group computation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.CoprimeSplit using (product)
open import StemSeven.FromThree using (S)
open import StemSeven.Projection using (G; Projection; SphereFibre)
open import StemSeven.Stable using (K; bridge)
open import StemSeven.SixOdd using (module Low; module High)
open import StemSeven.StableTorsion using (module Stable; module At; to-spectrum)
open import StemSeven.StableSplit using (Period; extension; along)
open import StemSeven.SixKernel using (E)
open import StemSeven.JamesFibre using (Map; Chart)
open import Cubical.Homotopy.Group.Base using (π')
open import StemSeven.JamesResidual using (TwoCosets)
import StemSeven.TorsionTransfer as TT
import StemSeven.CoprimeSplit as CRT
import StemSeven.SixOdd as O

Target = GroupEquiv (DirProd (ℤGroup/ 15) (Stable.group 128)) K
private
  module H = CRT.On G (π'-comm 14 {A = S₊∙ 9})
  module Q = H.Split 15 128 (TT.inverse 15 128 2 17 refl)

module On (q : Map) (chart : Chart q) (h : Projection) (s : SphereFibre h)
  (e : isContr (π' 11 (S₊∙ 7))) (b : TwoCosets)
  (bound : Period S 120) (down : (x : fst G) → isInIm E (pos 16 ℤ[ G ]· x)) where
  private
    module U = O.On q chart e h s
  abstract
    high : Period G 1920
    high = extension E 120 16 bound down
    stable : Period K 1920
    stable = along bridge 1920 high

    odd : (r : ℕ) → GroupEquiv (Low.group (suc (2 · r))) (Stable.group (suc (2 · r)))
    odd r = to-spectrum (suc (2 · r)) (U.odd b r)
    read : (r : ℕ) (x : fst (Low.group (suc (2 · r)))) →
      fst (fst (fst (odd r)) x) ≡ fst (fst bridge) (fst E (fst x))
    read r x = At.computes (suc (2 · r)) (fst (fst (U.odd b r)) x)
      ∙ cong (fst (fst bridge)) (U.computes b r x)

  module With (a : GroupEquiv (ℤGroup/ 15) (Low.group 15)) where
    abstract
      fifteen : GroupEquiv (ℤGroup/ 15) (Stable.group 15)
      fifteen = compGroupEquiv a (odd 7)
      at-one : fst (fst (fst fifteen) (1 , tt)) ≡ fst (fst bridge) (fst E (fst (fst (fst a) (1 , tt))))
      at-one = read 7 (fst (fst a) (1 , tt))

      split : Target
      split = compGroupEquiv
        (product (compGroupEquiv fifteen (invGroupEquiv (At.equivalence 15)))
          (invGroupEquiv (At.equivalence 128)))
        (compGroupEquiv Q.equivalence (compGroupEquiv (H.full 1920 high) bridge))
