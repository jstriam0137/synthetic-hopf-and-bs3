{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianLoopIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid; suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Continuation.CartesianCofiberFields as Box

module At {ℓ : Level} {Z W : Pointed ℓ} (E : typ Z → pt W ≡ pt W) (zero : E (pt Z) ≡ refl) where
  module Raise {S : Pointed ℓ} (x : S →∙ Z) where
    up : Susp∙ (typ S) →∙ W
    up .fst north = pt W
    up .fst south = pt W
    up .fst (merid s i) = E (x .fst s) i
    up .snd = refl

  module AtCell {A B C D : Type ℓ} (f : A → B) (g : C → D) where
    module X = Box.At f g
    private module Q = X.Into W
    raw = Q.Flat.Unrotated
    direct : raw → X.total →∙ W
    direct u = Cof.cone-to-map X.attach W (Iso.fun Q.Flat.flatten u)
    fields : raw → Q.Fields
    fields = Iso.fun Q.Flat.rotate
    represents : (u : raw) → Iso.fun Q.total-mapping (fields u) ≡ direct u
    represents u = cong direct (Iso.ret Q.Flat.rotate u)

    module Right {C′ : Type ℓ} (h : C′ → C) where
      module Y = Box.At f h
      private module P = Y.Into Z
      into : X.Latch → typ Y.total
      into (inl _) = inl tt
      into (inr bc) = inr bc
      into (push ac i) = push (inl ac) i
      boundary = suspFun∙ into ∘∙ Cof.connecting∙ X.attach
      module On (x : P.Fields) where
        open P.Fields x
        initial : raw
        initial = (λ _ _ → pt W) , (λ _ _ → E (pt Z)) , (λ b c → E (ambient b c))
          , λ a c → cong E (left a c)
        normal : raw
        normal = (λ _ _ → pt W) , (λ _ _ → refl) , (λ b c → E (ambient b c))
          , λ a c → sym zero ∙ cong E (left a c)
        adjust : initial ≡ normal
        adjust i = (λ _ _ → pt W) , (λ _ _ → zero i) , (λ b c → E (ambient b c))
          , λ a c → compPath-filler' (sym zero) (cong E (left a c)) i
        private
          u = Iso.fun P.total-mapping x
          composed = Raise.up u ∘∙ boundary
          at : (z : typ X.total) → composed .fst z ≡ direct initial .fst z
          at (inl tt) = refl
          at (inr _) = refl
          at (push (inl _) _) = refl
          at (push (inr _) _) = refl
          at (push (push (_ , _) _) _) = refl
        computed : Raise.up u ∘∙ boundary ≡ Iso.fun Q.total-mapping (fields normal)
        computed = ΣPathP (funExt at , (sym (rUnit (cong (Raise.up u .fst) (boundary .snd))) ∙ cong (cong (Raise.up u .fst)) (sym (rUnit (refl {x = north}))))) ∙ cong direct adjust ∙ sym (represents normal)

    module Left {A′ : Type ℓ} (h : A′ → A) where
      module Y = Box.At h g
      private module P = Y.Into Z
      into : X.Latch → typ Y.total
      into (inl ad) = inr ad
      into (inr _) = inl tt
      into (push ac i) = push (inr ac) (~ i)
      boundary = suspFun∙ into ∘∙ Cof.connecting∙ X.attach
      module On (x : P.Fields) where
        open P.Fields x
        initial : raw
        initial = (λ _ _ → pt W) , (λ a d → E (ambient a d)) , (λ _ _ → E (pt Z))
          , λ a c → sym (cong E (right a c))
        normal : raw
        normal = (λ _ _ → pt W) , (λ a d → E (ambient a d)) , (λ _ _ → refl)
          , λ a c → sym (cong E (right a c)) ∙ zero
        adjust : initial ≡ normal
        adjust i = (λ _ _ → pt W) , (λ a d → E (ambient a d)) , (λ _ _ → zero i)
          , λ a c → compPath-filler (sym (cong E (right a c))) zero i
        private
          u = Iso.fun P.total-mapping x
          composed = Raise.up u ∘∙ boundary
          at : (z : typ X.total) → composed .fst z ≡ direct initial .fst z
          at (inl tt) = refl
          at (inr _) = refl
          at (push (inl _) _) = refl
          at (push (inr _) _) = refl
          at (push (push (_ , _) _) _) = refl
        computed : Raise.up u ∘∙ boundary ≡ Iso.fun Q.total-mapping (fields normal)
        computed = ΣPathP (funExt at , (sym (rUnit (cong (Raise.up u .fst) (boundary .snd))) ∙ cong (cong (Raise.up u .fst)) (sym (rUnit (refl {x = north}))))) ∙ cong direct adjust ∙ sym (represents normal)
