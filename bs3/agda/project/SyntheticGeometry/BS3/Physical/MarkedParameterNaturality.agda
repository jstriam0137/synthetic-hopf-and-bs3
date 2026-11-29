{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.MarkedParameterNaturality where

-- Ordinary path induction transports a whole family of marked maps.
-- The mark beta is the exact dependent-path-to-transport conversion;
-- it is not inferred from an unmarked function homotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.MarkedMaps as M

module Family {ℓK ℓX ℓI ℓY : Level} (K : Type ℓK) (X : K → Type ℓX)
  (I : Type ℓI) (Y : Type ℓY) (start : (k : K) → I → X k) (target : I → Y)
  (map : (k : K) → X k → Y)
  (mark : (k : K) (v : I) → map k (start k v) ≡ target v) where
  module Along {a b : K} (p : a ≡ b) where
    beta : (v : I) → transport (cong X p) (start a v) ≡ start b v
    beta v = fromPathP λ i → start (p i) v
    homotopy : (x : X a) → map b (transport (cong X p) x) ≡ map a x
    homotopy x i = map (p (~ i)) (transport-filler (cong X p) x (~ i))
    coherence : (v : I)
      → homotopy (start a v) ∙ mark a v
        ≡ cong (map b) (beta v) ∙ mark b v
    coherence v = J (λ b p →
      (λ i → map (p (~ i)) (transport-filler (cong X p) (start a v) (~ i))) ∙ mark a v
        ≡ cong (map b) (fromPathP (λ i → start (p i) v)) ∙ mark b v) refl p
    marked : M.Compare
      (M.pre (transport (cong X p)) beta (map b , mark b)) (map a , mark a)
    marked = homotopy , coherence
