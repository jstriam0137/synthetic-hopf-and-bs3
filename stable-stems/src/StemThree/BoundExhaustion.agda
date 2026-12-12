{-# OPTIONS --safe --cubical --guardedness #-}
module StemThree.BoundExhaustion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; isEquiv)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isSurjection; isEmbedding×isSurjection→isEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin; fsuc; toℕ-injective)
open import Cubical.Data.Fin.Properties using (pigeonhole-special)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import StemThree.FiniteFamilyBound using (Bound)

-- Apply the finite-family bound to the proposed enumeration and one
-- additional point. An equal-label pair must involve that additional point.
exhausts : {m : ℕ} {X : Type₀} → Bound m X → (f : Fin m → X)
  → ({i j : Fin m} → f i ≡ f j → i ≡ j) → isSurjection f
exhausts {m} {X} bound f inject y = PT.map choose (bound (suc m) family)
  where
  family : Fin (suc m) → X
  family (zero , _) = y
  family (suc i , p) = f (i , p)

  collision : (i j : Fin (suc m)) → (i ≡ j → Empty.⊥)
    → family i ≡ family j → fiber f y
  collision (zero , _) (zero , _) different same =
    Empty.rec (different (toℕ-injective {k = suc m} refl))
  collision (zero , _) (suc j , q) different same = (j , q) , sym same
  collision (suc i , p) (zero , _) different same = (i , p) , same
  collision (suc i , p) (suc j , q) different same =
    Empty.rec (different (cong fsuc (inject same)))

  choose : (Σ[ label ∈ (Fin (suc m) → Fin m) ]
    ((i j : Fin (suc m)) → label i ≡ label j → family i ≡ family j))
    → fiber f y
  choose (label , controls) =
    collision (fst witness) (fst (snd witness)) (fst (snd (snd witness)))
      (controls (fst witness) (fst (snd witness)) (snd (snd (snd witness))))
    where witness = pigeonhole-special label

finite-equivalence : {m : ℕ} {X : Type₀} → isSet X → Bound m X
  → (f : Fin m → X) → ({i j : Fin m} → f i ≡ f j → i ≡ j) → isEquiv f
finite-equivalence {m} {X} set bound f inject = isEmbedding×isSurjection→isEquiv
  (injEmbedding set inject , exhausts {m = m} {X = X} bound f inject)
