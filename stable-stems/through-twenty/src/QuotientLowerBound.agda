{-# OPTIONS --safe --cubical --guardedness #-}
module QuotientLowerBound where

-- A finite family in G and a cover of the kernel already bound
-- the quotient from below. No chosen representatives are needed.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (pigeonhole)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import StemThree.FiniteFamilyBound using (Bound; source-bound)
open import StemThree.BoundTransfers using (image-precompose)
open import StemThree.GroupImageBound using (extension-from-lift)

module Along {K G X : Group₀} (i : GroupHom K G) (q : GroupHom G X)
  (exact : (x : fst G) → isInKer q x → isInIm i x) where
  abstract
    lower : (r m n : ℕ) → m · n < r → Bound n (fst K) →
      (f : Fin r → fst G) → ({a b : Fin r} → f a ≡ f b → a ≡ b) → ¬ Bound m (fst X)
    lower r m n more small f mono b = T.rec Empty.isProp⊥ (λ { (c , h) →
      let a , z , diff , t = pigeonhole {m = m · n} {n = r} more c
      in diff (mono {a} {z} (h a z t)) }) (short r f)
      where
      short : Bound (m · n) (fst G)
      short = extension-from-lift idGroupHom q {m = m} {n = n} (fst i)
        (image-precompose {m = m} (λ x → x) (fst q) b) exact (source-bound {m = n} (fst i) small)
