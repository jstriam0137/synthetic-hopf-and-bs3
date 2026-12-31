{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SmallKernel where

-- An Adams projection with one possible coordinate in the next
-- degree has a kernel of size at most two, without deciding whether
-- the connecting homomorphism vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; IsGroupHom; isInIm; isInKer; isInjective)
open import AdamsStage using (Spots)
open import SteenrodChains using (Profile)
open import BinaryTowerLES using (V; module Observation; module Op)
open import ObservationExact using (module At)
open IsGroupHom

module Pair (G : Group₀) where
  open GroupStr (snd G) using (1g)
  Few : (x y : fst G) → Type
  Few x y = (x ≡ 1g) ⊎ ((y ≡ 1g) ⊎ (x ≡ y))

module For {A B : Group₀} (p : GroupHom A B) where
  open Pair A using (Few)
  Small : Type
  Small = (x y : fst A) → isInKer p x → isInKer p y → T.∥ Few x y ∥₁

  abstract
    connected : {C : Group₀} (δ : GroupHom C A) →
      ((x : fst A) → isInKer p x → isInIm δ x) →
      ((x y : fst C) → Pair.Few C x y) → Small
    connected {C} δ exact few x y px py = T.rec T.squash₁ (λ u →
      T.map (λ v → compare u v (few (fst u) (fst v))) (exact y py)) (exact x px)
      where
      compare : (u : Σ[ z ∈ fst C ] fst δ z ≡ x) (v : Σ[ z ∈ fst C ] fst δ z ≡ y) →
        Pair.Few C (fst u) (fst v) → Few x y
      compare (u , e) _ (inl a) = inl (sym e ∙ cong (fst δ) a ∙ pres1 (snd δ))
      compare _ (v , e) (inr (inl a)) = inr (inl (sym e ∙ cong (fst δ) a ∙ pres1 (snd δ)))
      compare (u , e) (v , f) (inr (inr a)) = inr (inr (sym e ∙ cong (fst δ) a ∙ f))

    cover : {C : Group₀} (f : GroupHom C A) → Small → (y : fst A) → isInKer p y →
      isInIm f y → (y ≡ Op.1g A → isInjective p) → (x : fst A) → isInKer p x → isInIm f x
    cover {C} f small y h im inj x px = T.rec T.squash₁ split (small x y px h)
      where
      trivial : x ≡ Op.1g A → isInIm f x
      trivial e = T.∣ Op.1g C , pres1 (snd f) ∙ sym e ∣₁
      split : Few x y → isInIm f x
      split (inl e) = trivial e
      split (inr (inl e)) = trivial (inj e x px)
      split (inr (inr e)) = subst (isInIm f) (sym e) im

module AtLayer (k : ℕ) (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
  module A = At P b X o
  module B = Observation P b X o
  open B using (module F; module E; proj; Y)
  private module U = For (proj k)

  abstract
    small : ((x y : π' (suc (suc k)) E.L) → Pair.Few (V (suc k) E.L) x y) → U.Small
    small = U.connected (F.B→fib k) (F.Ker-fib→A⊂Im-B→fib k)
