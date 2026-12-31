{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SelectedFinite where

-- A proposition on a finite type with specified coordinates
-- admits a canonical witness as soon as it is merely inhabited.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Fin using (Fin; fsuc; fzero)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T

module At {X : Type₀} (P : X → Type₀) (test : (x : X) → Dec (P x)) where
  private
    search : (m : ℕ) (f : Fin m → X) → Dec (Σ[ i ∈ Fin m ] P (f i))
    search zero f = no λ { ((i , ()) , p) }
    search (suc m) f with test (f fzero)
    ... | yes p = yes (fzero , p)
    ... | no q with search m (λ i → f (fsuc i))
    ... | yes (j , p) = yes (fsuc j , p)
    ... | no t = no λ { ((zero , _) , p) → q p ; ((suc i , v) , p) → t ((i , v) , p) }

  abstract
    choose : {m : ℕ} (e : Fin m ≃ X) → T.∥ Σ X P ∥₁ → Σ X P
    choose {m} e exists with search m (fst e)
    ... | yes (i , t) = fst e i , t
    ... | no t = Empty.rec (T.rec Empty.isProp⊥ (λ { (v , p) →
      t (invEq e v , subst P (sym (Cubical.Foundations.Equiv.secEq e v)) p) }) exists)
