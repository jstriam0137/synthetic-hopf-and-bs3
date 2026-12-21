{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthChoice where

-- The old construction of the half of [ι₆,ι₆]ν₁₁² used a merely
-- specified lift of ησ. The eighth-stem charts enumerate its domain
-- and decide the equality in its codomain, so we can actually choose it.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq; invEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·; discreteFin)
open import Cubical.Data.Sigma using (discreteΣ)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete; EquivPresDiscrete)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import SixDescent using (A₆)
open import SevenDescent using () renaming (lower to suspend)
open import NineWhitehead using (ησ)
open import LowClassification using (fourteen-six)
open import EighthClassification using (A₉; seventeen-nine)
import EtaSigmaLift as Lift₈
import SixNuLift as Lift₁₁
import SixthSplitting

private
  search : (n : ℕ) (P : Fin n → Type₀) → ((i : Fin n) → Dec (P i)) →
    Dec (Σ[ i ∈ Fin n ] P i)
  search zero P test = no λ { ((i , ()) , t) }
  search (suc n) P test with test fzero
  ... | yes p = yes (fzero , p)
  ... | no q with search n (λ i → P (fsuc i)) (λ i → test (fsuc i))
  ... | yes (i , t) = yes (fsuc i , t)
  ... | no r = no λ { ((zero , k) , t) → q (subst P (toℕ-injective refl) t)
                    ; ((suc i , k) , t) → r ((i , k) , t) }

  extract : {X : Type₀} → Dec X → T.∥ X ∥₁ → X
  extract (yes p) _ = p
  extract (no q) t = Empty.rec (T.rec Empty.isProp⊥ q t)

abstract
  select : {X Y : Type₀} {n : ℕ} (e : Fin n ≃ X) (d : Discrete Y) (f : X → Y) (y : Y) →
    T.∥ Σ[ x ∈ X ] f x ≡ y ∥₁ → Σ[ x ∈ X ] f x ≡ y
  select {n = n} e d f y w = let z = extract (search n (λ i → f (fst e i) ≡ y)
                                            (λ i → d (f (fst e i)) y))
                                    (T.map (λ { (x , q) → invEq e x , cong f (secEq e x) ∙ q }) w)
                              in fst e (fst z) , snd z

  lift : Σ[ v ∈ fst A₆ ] fst suspend v ≡ ησ
  lift = select {n = 48} (compEquiv (invEquiv (isoToEquiv (Iso-Fin×Fin-Fin· {24} {2}))) (fst fourteen-six))
    (EquivPresDiscrete (fst seventeen-nine)
      (discreteΣ discreteFin (λ _ → discreteΣ discreteFin (λ _ → discreteFin))))
    (fst suspend) ησ Lift₈.lift

module L = Lift₁₁.Along (fst lift) (snd lift)

choice : Lift₁₁.Choice
choice = L.b , L.image , L.double

module Split = SixthSplitting.With choice
