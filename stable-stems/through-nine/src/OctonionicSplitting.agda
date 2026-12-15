{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicSplitting where

-- The marked octonionic projection gives a splitting in every
-- dimension at least two by postcomposition and suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; ·π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import BS3OctonionicProjection using (projection; pointed-fibre)
import OctonionicBoundary as B

private module Split = B.Given projection T.∣ pointed-fibre ∣₁

splitting : (m : ℕ) →
  GroupEquiv (DirProd (π'Gr (suc m) (S₊∙ 15)) (π'Gr m (S₊∙ 7))) (π'Gr (suc m) (S₊∙ 8))
splitting = Split.In.splitting

formula : (m : ℕ) (b : fst (π'Gr (suc m) (S₊∙ 15))) (d : fst (π'Gr m (S₊∙ 7))) →
  fst (fst (splitting m)) (b , d) ≡ ·π' (suc m)
    (fst (π'∘∙Hom (suc m) projection) b) (fst (suspMapπ'Hom {A = S₊∙ 7} m) d)
formula = Split.In.formula
