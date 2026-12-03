{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ConnectedCoverMapping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; UnitToType≃)
open import Cubical.Data.Sigma using (Σ-syntax; Σ-contractSnd)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPoint; module elim)
import Cubical.HITs.Truncation as T

-- Evaluation of a dependent section at the basepoint is an equivalence
-- when the basepoint inclusion is connected to the fibers' truncation level.
module Sections (n : ℕ) (A : Pointed₀) (connected : isConnected (suc n) (typ A)) where
  at-point : (P : typ A → Type₀) → ((a : typ A) → isOfHLevel n (P a))
    → ((a : typ A) → P a) ≃ P (pt A)
  at-point P h = compEquiv (isoToEquiv (elim.isIsoPrecompose (λ (_ : Unit) → pt A) n
    (λ a → P a , h a) (isConnectedPoint n connected (pt A)))) (UnitToType≃ (P (pt A)))

module Mapping (A W : Pointed₀) (U : typ W → Type₀) (u₀ : U (pt W)) where
  Total = Σ∙ W U u₀
  project : Total →∙ W
  project = fst , refl
  Section : (f : A →∙ W) → Type₀
  Section f = Σ[ g ∈ ((a : typ A) → U (f .fst a)) ]
    PathP (λ i → U (f .snd i)) (g (pt A)) u₀

  split : Iso (A →∙ Total) (Σ (A →∙ W) Section)
  Iso.fun split h = ((λ a → h .fst a .fst) , (λ i → h .snd i .fst)) ,
    ((λ a → h .fst a .snd) , (λ i → h .snd i .snd))
  Iso.inv split ((f , b) , (g , c)) = (λ a → f a , g a) , (λ i → b i , c i)
  Iso.sec split _ = refl
  Iso.ret split _ = refl


module Projection (n : ℕ) (A W : Pointed₀) (connected : isConnected (suc n) (typ A))
  (U : typ W → Type₀) (u₀ : U (pt W)) (level : (w : typ W) → isOfHLevel n (U w)) where
  open Mapping A W U u₀ public
  private
    section-contr : (f : typ A → typ W) (w : typ W) (b : f (pt A) ≡ w) (u : U w)
      → isContr (Σ[ g ∈ ((a : typ A) → U (f a)) ] PathP (λ i → U (b i)) (g (pt A)) u)
    section-contr f w b = J (λ w b → (u : U w) →
      isContr (Σ[ g ∈ ((a : typ A) → U (f a)) ] PathP (λ i → U (b i)) (g (pt A)) u))
      (equiv-proof (Sections.at-point n A connected (λ a → U (f a)) (λ a → level (f a)) .snd)) b

  equivalence : (A →∙ Total) ≃ (A →∙ W)
  equivalence = compEquiv (isoToEquiv split)
    (Σ-contractSnd (λ f → section-contr (f .fst) (pt W) (f .snd) u₀))

  on-map : (h : A →∙ Total) → equivalence .fst h ≡ project ∘∙ h
  on-map h i = (λ a → h .fst a .fst) , rUnit (cong fst (h .snd)) i

module Cover (n : ℕ) (W : Pointed₀) where
  trunc : typ W → T.∥ typ W ∥ (suc n)
  trunc = T.∣_∣ₕ
  U : typ W → Type₀
  U w = trunc w ≡ trunc (pt W)
  carrier : Pointed₀
  carrier = Σ∙ W U refl
  module From (A : Pointed₀) (connected : isConnected (suc n) (typ A)) =
    Projection n A W connected U refl (λ w → isOfHLevelPath' n (T.isOfHLevelTrunc (suc n)) (trunc w) (trunc (pt W)))
