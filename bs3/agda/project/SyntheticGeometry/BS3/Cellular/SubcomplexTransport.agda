{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Cellular.SubcomplexTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
import SyntheticGeometry.Cellular.FlagPresentation as P
open import SyntheticGeometry.Cellular.FlagSubcomplex

module _ {ℓ : Level} {A B : P.Presentation ℓ}
  (r : P.Relabelling A B) (set-vertices : isSet (P.Presentation.Vertex A))
  (keepA : P.Presentation.Vertex A → Bool) (keepB : P.Presentation.Vertex B → Bool)
  (keep-natural : (v : P.Presentation.Vertex A)
    → keepA v ≡ keepB (P.Relabelling.vertices r .fst v)) where

  private
    p = P.presentation-path r set-vertices
    k : PathP (λ i → P.Presentation.Vertex (p i) → Bool) keepA keepB
    k = ua→ keep-natural

  subcomplex-path : Subcomplex.presentation A keepA ≡ Subcomplex.presentation B keepB
  subcomplex-path i = Subcomplex.presentation (p i) (k i)

  subcomplex-equiv : Subcomplex.Realization A keepA ≃ Subcomplex.Realization B keepB
  subcomplex-equiv = pathToEquiv (cong P.Realization subcomplex-path)
