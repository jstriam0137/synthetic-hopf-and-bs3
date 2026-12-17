{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaFromCone where

-- Any pointed map defined on a cofiber supplies the left-hand
-- nullhomotopy of a Toda bracket, including its point coherence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (assoc; rCancel; lUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.CofiberCounit using (map-to-cone; cofiber-mapping-sec)
import TodaIndeterminacy

module Over {n : ℕ} {B D : Pointed₀} (d : S₊∙ (suc n) →∙ B)
  (r : P.cofib∙ (fst d) →∙ D) where
  private
    h = fst r ∘ P.inr
    c = snd (map-to-cone (fst d) D r)
    t = cong h (snd d)
    s = sym (c (pt (S₊∙ (suc n))))

  f : B →∙ D
  f = h , sym t ∙ s

  left : f ∘∙ d ≡ const∙ _ _
  left = ΣPathP (funExt (λ a → sym (c a)) , path)
    where
    path : PathP (λ i → s i ≡ pt D) (t ∙ sym t ∙ s) refl
    path = subst (λ q → PathP (λ i → s i ≡ pt D) q refl)
      (sym (assoc t (sym t) s ∙ cong (_∙ s) (rCancel t) ∙ sym (lUnit s)))
      (λ i j → s (i ∨ j))

  module With {m : ℕ} (g : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    module I = TodaIndeterminacy.Spheres f d g
    module J = I.Triple

    abstract
      recover : J.extension left ≡ r
      recover = cofiber-mapping-sec (fst d) D r

      member : (q : J.Right) → I.K.Member ST.∣ r ∘∙ J.coextension q ∣₂
      member q = transport (I.agree _) T.∣ left , q , cong ST.∣_∣₂
        (cong (_∘∙ J.coextension q) recover) ∣₁
