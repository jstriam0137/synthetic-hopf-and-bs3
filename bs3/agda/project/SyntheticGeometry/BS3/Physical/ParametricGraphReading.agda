{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.ParametricGraphReading where

-- A dependent vertex reading retains the full naturality square of
-- the subdivision and its actual transport comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path using (Square→compPath)
import SyntheticGeometry.BS3.Cellular.ParametricEquatorialMark as P

reading : ∀ {ℓP ℓV ℓW} {Params : Type ℓP}
  (V : Params → Type ℓV) (W : Params → Type ℓW)
  (f : (p : Params) → V p → W p)
  {p q : Params} (r : p ≡ q) {x : V p} {x′ : V q}
  {y : W p} {y′ : W q}
  (px : PathP (λ i → V (r i)) x x′)
  (py : PathP (λ i → W (r i)) y y′)
  (alpha : f p x ≡ y) (beta : f q x′ ≡ y′)
  (read : PathP (λ i → f (r i) (px i) ≡ py i) alpha beta)
  → (substCommSlice V W f r x ∙ cong (f q) (fromPathP px)) ∙ beta
    ≡ cong (subst W r) alpha ∙ fromPathP py
reading V W f r px py alpha beta read =
  cong (_∙ beta) (P.mapped-path V W f r px)
  ∙ Square→compPath (λ i j → transport-fillerExt⁻ (cong W r) i (read i j))
