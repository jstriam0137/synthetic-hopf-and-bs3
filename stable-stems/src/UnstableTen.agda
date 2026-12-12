{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableTen where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.Projection using (G)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.StableBounds using (pair)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.PrimaryAssembly using
  (S; E; module Low; low-15; full-low; first-equivalence; vanishes; module FromProjection)
import StemSeven.CoprimeSplit as CRT
open import StemSeven.Projection using (Projection; SphereFibre)

-- This argument only requires one known spherical projection.  The
-- splitting is a statement about the source of the sixfold suspension.
module Given (h : Projection) (s : SphereFibre h) where
  private
    module C = FromProjection h s
    module Q = CRT.On S (π'-comm 8 {A = S₊∙ 3})
    module Split = Q.Split 15 2 (inverse 15 2 8 1 refl)
    module H = GroupStr (snd S)

  Binary = Low.group 2

  abstract
    -- E kills 15x, and every element in its kernel is killed by 2.
    period : (x : fst S) → pos 30 ℤ[ S ]· x ≡ 1π' 10
    period x = multiply S x 2 15 ∙ C.kernel _ (vanishes x)

    two-in-kernel : (x : fst S) → pos 2 ℤ[ S ]· x ≡ 1π' 10 → isInKer E x
    two-in-kernel x p = cong (fst E) (sym same) ∙ vanishes x
      where
      same : pos 15 ℤ[ S ]· x ≡ x
      same = cong (x H.·_) (multiply S x 7 2
        ∙ cong (pos 7 ℤ[ S ]·_) p ∙ rUnitℤ· S (pos 7)) ∙ H.·IdR _

    kernel : (x : fst S) → isInKer E x ≃ (pos 2 ℤ[ S ]· x ≡ 1π' 10)
    kernel x = propBiimpl→Equiv (GroupStr.is-set (snd G) _ _) (H.is-set _ _)
      (C.kernel x) (two-in-kernel x)

    small : Bound 2 (fst Binary)
    small n f = T.map (λ { (label , r) → label , λ i j p →
        kerGroup≡ (Low.scale 2) (cong fst (r i j p)) })
      (C.kernel-bound n (λ i → fst (f i) , two-in-kernel _ (snd (f i))))

    ten-three : GroupEquiv (DirProd (ℤGroup/ 15) Binary) (π'Gr 9 (S₊∙ 3))
    ten-three = compGroupEquiv (CRT.product low-15 idGroupEquiv)
      (compGroupEquiv Split.equivalence (Q.full 30 period))

    bound : Bound 30 (fst S)
    bound = group-equiv-bound ten-three (pair (fin-bound 15) small)

    eleven-four : GroupEquiv (DirProd (ℤGroup/ 15) Binary) (π'Gr 10 (S₊∙ 4))
    eleven-four = compGroupEquiv ten-three first-equivalence

    if-trivial : isContr (fst Binary) → GroupEquiv (ℤGroup/ 15) (π'Gr 9 (S₊∙ 3))
    if-trivial = full-low
