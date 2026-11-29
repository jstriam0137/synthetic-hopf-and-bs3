{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.RawDrawingReindex where

-- The exact native sorted-presentation equivalence carries a raw cap
-- filling to its whole attaching-circle presentation, with graph beta.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.S1 as Circle
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.GluedDrawings as Draw

module Flags {ℓ ℓY : Level} {S V E : Type ℓ} {Y : Type ℓY}
  (l r : E → V) (X D : S → Type ℓ) (a b : (s : S) → D s → V ⊎ X s)
  (T : S → Type ℓ)
  (e₀ e₁ e₂ : (s : S) → T s → E ⊎ D s)
  (p₀₁ : (s : S) (t : T s) → G.FilterGraph.start l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₂ s t))
  (p₁₂ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₁ s t))
  (p₂₃ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₁ s t) ≡ G.FilterGraph.finish l r (a s) (b s) (e₂ s t)) where
  module Caps = G.FilteredCaps l r X D a b using (include-cap-graph; module Whole; module Cap)
  module Split = G.FilteredCaps.SplitFlags l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
    using (total-presentation; whole-to-raw; boundary-image; module CapFlag; module WholeFlag; module Raw)

  module Filling (f : Caps.Whole.Union → Y) (center : S → Y)
    (radial : (s : S) (z : Caps.Cap.Union s) → f (Caps.include-cap-graph s z) ≡ center s) where
    raw : Split.Raw.RawTotal → Y
    raw (P.inl x) = f x
    raw (P.inr (s , t)) = center s
    raw (P.push (s , t , z) i) = radial s (Split.CapFlag.boundary s (t , z)) i

    boundary-path : (s : S) (t : T s) (z : Circle.S¹)
      → Split.WholeFlag.forget (F.boundary-map Split.total-presentation ((s , t) , z))
        ≡ Caps.include-cap-graph s (Split.CapFlag.boundary s (t , z))
    boundary-path s t z = Split.WholeFlag.forget-boundary ((s , t) , z) ∙ Split.boundary-image s t z
    radius : (t : Σ S T) (z : Circle.S¹)
      → f (Split.WholeFlag.forget (F.boundary-map Split.total-presentation (t , z))) ≡ center (fst t)
    radius (s , t) z = cong f (boundary-path s t z) ∙ radial s (Split.CapFlag.boundary s (t , z))
    sorted : F.Realization Split.total-presentation → Y
    sorted = Draw.Faces.filling (F.boundary-map Split.total-presentation)
      (f ∘ Split.WholeFlag.forget) (center ∘ fst) radius
    private
      inject : Caps.Whole.Union → Split.Raw.RawTotal
      inject = P.inl
      glue : (s : S) (t : T s) (z : Circle.S¹)
        → cong (raw ∘ Split.whole-to-raw .fst) (P.push ((s , t) , z)) ≡ radius (s , t) z
      glue s t z = cong-∙∙ raw (cong inject (boundary-path s t z)) (P.push (s , t , z)) refl
        ∙ doubleCompPath-elim (cong f (boundary-path s t z)) (radial s (Split.CapFlag.boundary s (t , z))) refl
        ∙ sym (rUnit (radius (s , t) z))
    comparison : (x : F.Realization Split.total-presentation) → raw (Split.whole-to-raw .fst x) ≡ sorted x
    comparison (P.inl x) = refl
    comparison (P.inr t) = refl
    comparison (P.push ((s , t) , z) i) j = glue s t z j i
    graph-beta : (x : F.Graph Split.total-presentation) → comparison (P.inl x) ≡ refl
    graph-beta x = refl
