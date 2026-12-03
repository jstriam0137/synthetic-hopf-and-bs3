{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SmashSeamMapping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma using (Σ-cong-iso-snd)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.PointedPushoutNull as Null
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Post
import HopfInvariantOne.Geometry.SmashTotalConeData as Total
import HopfInvariantOne.Geometry.SmashTotalConeSquareDetection as Detect

-- The two interchange paths need only agree on product points. When
-- mapping out of the total cofiber the right cone already contracts
-- their common endpoint, which makes these points detect the full seam.
module At {ℓ : Level} {A C U V W : Pointed ℓ}
  (f : A ⋀∙ C →∙ U) (g : A ⋀∙ C →∙ V) (u : U →∙ W) (v : V →∙ W)
  (s t : u ∘∙ f ≡ v ∘∙ g)
  (on-pairs : (a : typ A) (c : typ C) →
    cong (λ h → h .fst (inr (a , c))) s ≡ cong (λ h → h .fst (inr (a , c))) t) where
  module S = Total.SquareData f g u v s
  module T = Total.SquareData f g u v t
  module Into (Z : Pointed ℓ) where
    module X = S.At Z
    module Y = T.At Z
    private module P = Post.Construction f g
    private module D = Detect.At A C Z
    sealed : (m : W →∙ Z) (r : X.Right m) → X.seam m ≡ Y.seam m
    sealed m r = D.paths (cong (_∘∙ g) r ∙ Null.constant-compose g) (X.seam m) (Y.seam m)
      (λ a c → P.post-glue-point m S.arms (inr (a , c)) ∙ cong (cong (m .fst)) (on-pairs a c)
        ∙ sym (P.post-glue-point m T.arms (inr (a , c))))
    fields : Iso X.Data Y.Data
    fields = Σ-cong-iso-snd λ m → Σ-cong-iso-snd λ l → Σ-cong-iso-snd λ r →
      equivToIso (compPathlEquiv (sym (sealed m r)))
    mapping : Iso (S.Q →∙ Z) (T.Q →∙ Z)
    mapping = compIso (invIso X.mapping) (compIso fields Y.mapping)
