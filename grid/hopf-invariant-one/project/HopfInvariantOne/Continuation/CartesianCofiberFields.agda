{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianCofiberFields where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Pointed.Properties using (pre∘∙equiv)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push; cofib∙)
open import Cubical.HITs.Pushout.PushoutProduct using (PushProd; _×̂_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashMapping as Smash

-- A square with two constant sides can instead be given as a homotopy
-- between the other two paths. Induction retains the full space of fillers.
corner : ∀ {ℓ} {X : Type ℓ} {x y : X} (l r : x ≡ y) →
  Iso (l ≡ r) (PathP (λ i → x ≡ l i) refl r)
corner {x = x} l = J (λ y l → (r : x ≡ y) →
  Iso (l ≡ r) (PathP (λ i → x ≡ l i) refl r)) (λ _ → idIso) l

module At {ℓ : Level} {A B C D : Type ℓ} (f : A → B) (g : C → D) where
  Latch = PushProd f g

  attach : Latch → B × D
  attach = f ×̂ g

  tensor = cofib∙ f ⋀∙ cofib∙ g
  total = cofib∙ attach

  module Into (Z : Pointed ℓ) where
    private z = pt Z

    record Fields : Type ℓ where
      constructor faces
      field
        ambient : B → D → typ Z
        left : (a : A) (d : D) → z ≡ ambient (f a) d
        right : (b : B) (c : C) → z ≡ ambient b (g c)
        mixed : (a : A) (c : C) → PathP (λ i → z ≡ left a (g c) i) refl (right (f a) c)
    open Fields

    module Nested where
      cone-point : Cof.ConeData g Z
      cone-point = (λ _ → z) , (λ _ → refl)

      inner : Pointed ℓ
      inner = Cof.ConeData g Z , cone-point

      nest : Iso Fields (Cof.ConeData f inner)
      Iso.fun nest h = (λ b → ambient h b , right h b) ,
                       (λ a i → (λ d → left h a d i) , λ c → mixed h a c i)
      Iso.inv nest (m , p) = faces (λ b → m b .fst) (λ a d i → p a i .fst d)
        (λ b → m b .snd) (λ a c i → p a i .snd c)
      Iso.ret nest _ = refl
      Iso.sec nest _ = refl

      inner-map : inner ≃∙ (cofib∙ g →∙ Z ∙)
      inner-map .fst = isoToEquiv (Cof.cofiberMappingIso g Z)
      inner-map .snd = ΣPathP ((funExt λ
        { (inl tt) → refl ; (inr d) → refl ; (push c i) → refl }) , refl)

    open Nested

    tensor-mapping : Iso Fields (tensor →∙ Z)
    tensor-mapping = compIso nest (compIso (Cof.cofiberMappingIso f inner)
      (compIso (pre∘∙equiv inner-map) (Smash.adjunctionIso (cofib∙ f) (cofib∙ g) Z)))

    -- Choose the direct apex path. This makes its evaluation on the
    -- second cofiber available by its three defining clauses.
    curry-fields : Fields → cofib∙ f →∙ (cofib∙ g →∙ Z ∙)
    curry-fields h .fst x = Cof.cone-to-map g Z
      (Cof.cone-to-map f inner (Iso.fun nest h) .fst x)
    curry-fields h .snd = inner-map .snd

    tensor-computes : (h : Fields) →
      Iso.fun tensor-mapping h ≡ Smash.uncurry (curry-fields h)
    tensor-computes h = cong (Smash.uncurry {A = cofib∙ f} {B = cofib∙ g} {C = Z})
      (ΣPathP (refl , sym (lUnit (inner-map .snd))))

    module Flat where
      -- Along the push of the cartesian latching object the attaching
      -- point is constant, so its cone stores a path between the two caps.
      Unrotated = Σ[ m ∈ (B → D → typ Z) ]
        Σ[ l ∈ ((a : A) (d : D) → z ≡ m (f a) d) ]
        Σ[ r ∈ ((b : B) (c : C) → z ≡ m b (g c)) ]
        ((a : A) (c : C) → l a (g c) ≡ r (f a) c)

      rotate : Iso Unrotated Fields
      Iso.fun rotate (m , l , r , k) = faces m l r
        (λ a c → Iso.fun (corner (l a (g c)) (r (f a) c)) (k a c))
      Iso.inv rotate (faces m l r k) = m , l , r ,
        λ a c → Iso.inv (corner (l a (g c)) (r (f a) c)) (k a c)
      Iso.sec rotate (faces m l r k) i = faces m l r
        (λ a c → Iso.sec (corner (l a (g c)) (r (f a) c)) (k a c) i)
      Iso.ret rotate (m , l , r , k) i = m , l , r ,
        λ a c → Iso.ret (corner (l a (g c)) (r (f a) c)) (k a c) i

      cap : (h : Unrotated) (v : Latch) → z ≡ h .fst (attach v .fst) (attach v .snd)
      cap h (inl (a , d)) = h .snd .fst a d
      cap h (inr (b , c)) = h .snd .snd .fst b c
      cap h (push (a , c) i) = h .snd .snd .snd a c i

      flatten : Iso Unrotated (Cof.ConeData attach Z)
      Iso.fun flatten h = (λ bd → h .fst (bd .fst) (bd .snd)) , cap h
      Iso.inv flatten (m , p) = (λ b d → m (b , d)) , (λ a d → p (inl (a , d))) ,
        (λ b c → p (inr (b , c))) , λ a c i → p (push (a , c) i)
      Iso.ret flatten _ = refl
      Iso.sec flatten (m , p) = ΣPathP (refl , funExt λ
        { (inl (a , d)) → refl ; (inr (b , c)) → refl ; (push (a , c) i) → refl })

    open Flat

    total-mapping : Iso Fields (total →∙ Z)
    total-mapping = compIso (invIso rotate) (compIso flatten (Cof.cofiberMappingIso attach Z))
