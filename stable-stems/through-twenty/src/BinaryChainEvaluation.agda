{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryChainEvaluation where

-- Reading sparse binary chains in any group of exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; Bool→Type×; if_then_else_)
open import Cubical.Data.Nat using (_≡ᵇ_; ≡ᵇ→≡)
open import Cubical.Data.List using ([]; _∷_; _++_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import BinaryFrames using (Two)
open import SteenrodChains
open import SteenrodBasisCoverage using (True)
open IsGroupHom

private
  agree : (w t : Word) → True (sameWord w t) → w ≡ t
  agree [] [] p = refl
  agree (a ∷ w) (b ∷ v) p = cong₂ _∷_ (≡ᵇ→≡ (fst h)) (agree w v (snd h))
    where h = Bool→Type× (a ≡ᵇ b) (sameWord w v) p

  equal : (k l : Key) → True (same k l) → k ≡ l
  equal (a # w) (b # t) p = cong₂ _#_ (≡ᵇ→≡ (fst h)) (agree w t (snd h))
    where h = Bool→Type× (a ≡ᵇ b) (sameWord w t) p

module Sum (V : AbGroup ℓ-zero) where
  private module G = AbGroupStr (snd V)

  read : (Key → fst V) → Chain → fst V
  read f [] = G.0g
  read f (k ∷ ks) = f k G.+ read f ks

  append : (f : Key → fst V) (x y : Chain) → read f (x ++ y) ≡ read f x G.+ read f y
  append f [] y = sym (G.+IdL _)
  append f (k ∷ ks) y = cong (f k G.+_) (append f ks y) ∙ G.+Assoc _ _ _

  entry : (f : Key → fst V) (k : Key) → read f (k ∷ []) ≡ f k
  entry f k = G.+IdR _

  on-all : (f g : Key → fst V) → ((t : Key) → f t ≡ g t) →
    (x : Chain) → read f x ≡ read g x
  on-all f g p [] = refl
  on-all f g p (k ∷ ks) = cong₂ G._+_ (p k) (on-all f g p ks)

  on : (f g : Key → fst V) (test : Key → Bool) → ((t : Key) → True (test t) → f t ≡ g t) →
    (x : Chain) → True (all test x) → read f x ≡ read g x
  on f g test p [] h = refl
  on f g test p (k ∷ ks) h = cong₂ G._+_ (p k (fst q)) (on f g test p ks (snd q))
    where q = Bool→Type× (test k) (all test ks) h

  substitute : (f : Key → fst V) (M : Matrix) (x : Chain) →
    read (λ k → read f (M k)) x ≡ read f (apply M x)
  substitute f M [] = refl
  substitute f M (k ∷ ks) = cong (read f (M k) G.+_) (substitute f M ks)
    ∙ sym (append f (M k) (apply M ks))

  zero : (f : Key → fst V) (x : Chain) → True (isEmpty x) → read f x ≡ G.0g
  zero f [] _ = refl

  module Parity (two : Two V) (f : Key → fst V) where
    toggled : (k : Key) (x : Chain) → read f (toggle k x) ≡ f k G.+ read f x
    toggled k [] = refl
    toggled k (t ∷ ts) = step (same k t) (equal k t)
      where
      step : (a : Bool) → (True a → k ≡ t) →
        read f (if a then ts else t ∷ toggle k ts) ≡ f k G.+ (f t G.+ read f ts)
      step true p = sym (cong (λ u → f u G.+ (f t G.+ read f ts)) (p tt)
        ∙ G.+Assoc _ _ _ ∙ cong (G._+ read f ts) (two _) ∙ G.+IdL _)
      step false p = cong (f t G.+_) (toggled k ts) ∙ G.+Assoc _ _ _
        ∙ cong (G._+ read f ts) (G.+Comm (f t) (f k)) ∙ sym (G.+Assoc _ _ _)

    sound : (x : Chain) → read f (parity x) ≡ read f x
    sound [] = refl
    sound (t ∷ ts) = toggled t (parity ts) ∙ cong (f t G.+_) (sound ts)

    cancel : (x : Chain) → True (isEmpty (parity x)) → read f x ≡ G.0g
    cancel x p = sym (sound x) ∙ zero f (parity x) p

hom : {V W : AbGroup ℓ-zero} (g : AbGroupHom V W) (f : Key → fst V) (x : Chain) →
  fst g (Sum.read V f x) ≡ Sum.read W (λ k → fst g (f k)) x
hom g f [] = pres1 (snd g)
hom {W = W} g f (k ∷ ks) = pres· (snd g) _ _
  ∙ cong (AbGroupStr._+_ (snd W) _) (hom g f ks)

columns : {V W : AbGroup ℓ-zero} (g : AbGroupHom V W)
  (f : Key → fst V) (r : Key → fst W) (M : Matrix) (test : Key → Bool) →
  ((k : Key) → True (test k) → fst g (f k) ≡ Sum.read W r (M k)) →
  (x : Chain) → True (all test x) → fst g (Sum.read V f x) ≡ Sum.read W r (apply M x)
columns {W = W} g f r M test p x t = hom g f x
  ∙ Sum.on W _ _ test p x t ∙ Sum.substitute W r M x
