{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.ConnectedLifting where

-- A pointed map from a sufficiently connected type lifts uniquely
-- through a pointed family of truncated types.  This is the actual
-- connected-elimination universal property, including basepoint data.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Connected

module Sections {ℓ ℓ' : Level} (X : Pointed ℓ) (n : ℕ)
  (connected : isConnected (suc n) (typ X))
  (P : typ X → Type ℓ') (truncated : (x : typ X) → isOfHLevel n (P x)) where

  private
    unit-evaluation : Iso (Unit → P (pt X)) (P (pt X))
    unit-evaluation .Iso.fun f = f tt
    unit-evaluation .Iso.inv p _ = p
    unit-evaluation .Iso.sec p = refl
    unit-evaluation .Iso.ret f = refl

  evaluation-iso : Iso ((x : typ X) → P x) (P (pt X))
  evaluation-iso = compIso
    (elim.isIsoPrecompose (λ (_ : Unit) → pt X) n
      (λ x → P x , truncated x) (isConnectedPoint n connected (pt X)))
    unit-evaluation

  pointed-sections-contractible : (p₀ : P (pt X)) → isContr (Π∙ X P p₀)
  pointed-sections-contractible p₀ = isoToIsEquiv evaluation-iso .equiv-proof p₀

module Lifts {ℓX ℓA ℓP : Level} (X : Pointed ℓX) (n : ℕ)
  (connected : isConnected (suc n) (typ X))
  (A : Pointed ℓA) (P : typ A → Type ℓP) (p₀ : P (pt A))
  (truncated : (a : typ A) → isOfHLevel n (P a)) where

  Total : Pointed (ℓ-max ℓA ℓP)
  Total = Σ∙ A P p₀

  projection : Total →∙ A
  projection = fst , refl

  LiftData : (X →∙ A) → Type (ℓ-max ℓX ℓP)
  LiftData f = Σ[ s ∈ ((x : typ X) → P (f .fst x)) ]
    PathP (λ i → P (f .snd i)) (s (pt X)) p₀

  private
    section-over-path : (f : typ X → typ A) (a : typ A)
      (p : f (pt X) ≡ a) (b : P a)
      → isContr (Σ[ s ∈ ((x : typ X) → P (f x)) ]
          PathP (λ i → P (p i)) (s (pt X)) b)
    section-over-path f a p = J
      (λ a p → (b : P a) → isContr
        (Σ[ s ∈ ((x : typ X) → P (f x)) ]
          PathP (λ i → P (p i)) (s (pt X)) b))
      (Sections.pointed-sections-contractible X n connected
        (λ x → P (f x)) (λ x → truncated (f x))) p

  lifts-contractible : (f : X →∙ A) → isContr (LiftData f)
  lifts-contractible f = section-over-path (f .fst) (pt A) (f .snd) p₀

  maps-total-iso : Iso (X →∙ Total) (Σ (X →∙ A) LiftData)
  maps-total-iso .Iso.fun h =
    ((λ x → h .fst x .fst) , cong fst (h .snd)) ,
    (λ x → h .fst x .snd) , (λ i → h .snd i .snd)
  maps-total-iso .Iso.inv (f , s , coherent) .fst x = f .fst x , s x
  maps-total-iso .Iso.inv (f , s , coherent) .snd i = f .snd i , coherent i
  maps-total-iso .Iso.sec (f , s , coherent) = refl
  maps-total-iso .Iso.ret h = refl

  normalized-equivalence : (X →∙ Total) ≃ (X →∙ A)
  normalized-equivalence = compEquiv (isoToEquiv maps-total-iso)
    (Σ-contractSnd lifts-contractible)

  projection-normalization : (h : X →∙ Total)
    → projection ∘∙ h ≡ normalized-equivalence .fst h
  projection-normalization h = ΣPathP (refl , sym (rUnit (cong fst (h .snd))))

  projection-equivalence : (X →∙ Total) ≃ (X →∙ A)
  projection-equivalence .fst h = projection ∘∙ h
  projection-equivalence .snd = subst isEquiv
    (sym (funExt projection-normalization)) (normalized-equivalence .snd)

  projection-detects : (f g : X →∙ Total)
    → projection ∘∙ f ≡ projection ∘∙ g → f ≡ g
  projection-detects f g = isoFunInjective
    (equivToIso projection-equivalence) f g
