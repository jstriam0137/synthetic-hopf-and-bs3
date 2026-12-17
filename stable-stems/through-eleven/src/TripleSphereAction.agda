{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleSphereAction where

-- Pinching the identity three times acts on every stable class
-- as multiplication by three, including stem zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (id∙; _→∙_; _∘∙_; ∘∙-idʳ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; ∙Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import LowProducts using (module StableRight)

triple : (n : ℕ) → S₊∙ (suc n) →∙ S₊∙ (suc n)
triple n = ∙Π u (∙Π u u)
  where u = id∙ (S₊∙ (suc n))

abstract
  degree : (n : ℕ) → T.∣ triple n ∣₂ ≡
    pos 3 ℤ[ π'Gr n (S₊∙ (suc n)) ]· T.∣ id∙ (S₊∙ (suc n)) ∣₂
  degree n = cong (a G.·_) (cong (a G.·_) (sym (G.·IdR a)))
    where
    module G = GroupStr (snd (π'Gr n (S₊∙ (suc n))))
    a : fst (π'Gr n (S₊∙ (suc n)))
    a = T.∣ id∙ (S₊∙ (suc n)) ∣₂

  post : (s k : ℕ) (u : fst (Stem.G s k)) →
    fst (π'∘∙Hom (Stem.index s k) (triple (suc (k + s)))) u ≡ pos 3 ℤ[ Stem.G s k ]· u
  post s k = T.elim (λ _ → T.isSetPathImplicit) λ u →
    cong (fst (StableRight.precompose s k u (S₊∙ (Stem.dimension s k)))) (degree (suc (k + s)))
    ∙ homPresℤ· (StableRight.precompose s k u (S₊∙ (Stem.dimension s k)))
        T.∣ id∙ (S₊∙ (Stem.dimension s k)) ∣₂ (pos 3)
    ∙ cong (pos 3 ℤ[ Stem.G s k ]·_) (cong T.∣_∣₂ (∘∙-idʳ u))
