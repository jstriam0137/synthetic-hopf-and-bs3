{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CobarCountTotalDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec.Base as V
open import HopfInvariantOne.Algebra.MayTensorWeight using (sumFin)
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorWordCounts as C
open import HopfInvariantOne.Algebra.PrimitiveBinaryCountWeights using (dot)

read : (n : ℕ) → E.Index n → F.Fin n → ℕ
read (suc n) (a , as) F.zero = a
read (suc n) (a , as) (F.suc i) = read n as i
write : (n : ℕ) → (F.Fin n → ℕ) → E.Index n
write zero f = tt
write (suc n) f = f F.zero , write n (λ i → f (F.suc i))
private
  read-write : ∀ n f i → read n (write n f) i ≡ f i
  read-write (suc n) f F.zero = refl
  read-write (suc n) f (F.suc i) = read-write n (λ j → f (F.suc j)) i
  write-read : ∀ n a → write n (read n a) ≡ a
  write-read zero tt = refl
  write-read (suc n) (a , as) = cong (a ,_) (write-read n as)
counts : (n : ℕ) → Iso (E.Index n) (F.Fin n → ℕ)
counts n = iso (read n) (write n) (λ f → funExt (read-write n f)) (write-read n)

private
  gather : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  gather a b c d = sym (+-assoc a b (c + d)) ∙ cong (a +_) (+-assoc b c d
    ∙ cong (_+ d) (+-comm b c) ∙ sym (+-assoc c b d)) ∙ +-assoc a c (b + d)

weighted : ∀ {n} (ks : V.Vec ℕ n) (a : E.Index n) → E.degree n a + dot ks a ≡
  sumFin n (λ i → read n a i · suc (V.lookup i ks))
weighted V.[] tt = refl
weighted (k V.∷ ks) (a , as) = gather a (E.degree _ as) (a · k) (dot ks as)
  ∙ cong₂ _+_ (sym (·-suc a k)) (weighted ks as)

module At (n : ℕ) (ks : V.Vec ℕ n) (d : ℕ) where
  Bidegrees = Σ[ r ∈ ℕ ] Σ[ t ∈ ℕ ] (r + t ≡ d) ×
    (Σ[ a ∈ C.Construction.Index n r ] dot ks (a .fst) ≡ t)
  Counts = Σ[ a ∈ E.Index n ] E.degree n a + dot ks a ≡ d
  total : Iso Bidegrees Counts
  Iso.fun total (r , t , p , (a , length) , weight) = a , cong₂ _+_ length weight ∙ p
  Iso.inv total (a , p) = E.degree n a , dot ks a , p , (a , refl) , refl
  Iso.ret total (r , t , p , (a , length) , weight) i = length i , weight i ,
    isProp→PathP (λ i → isSetℕ (length i + weight i) d) (cong₂ _+_ length weight ∙ p) p i ,
    (a , (λ j → length (i ∧ j))) , (λ j → weight (i ∧ j))
  Iso.sec total (a , p) = Σ≡Prop (λ _ → isSetℕ _ _) refl
