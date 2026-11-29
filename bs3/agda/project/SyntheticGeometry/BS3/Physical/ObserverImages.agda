{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ObserverImages where

-- Postcomposition of the complete graph-observation data.  The original
-- edge square is included in the image, so its radial consequences vary
-- functorially along paths of observations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Physical.GraphObservers as O

module Image {ℓ ℓX ℓY : Level} {V E : Type ℓ} {X : Type ℓX} {Y : Type ℓY}
  (l r : E → V) (points : V → X)
  (paths : (e : E) → points (l e) ≡ points (r e))
  (f : X → Y) (dest : V → Y)
  (wires : (e : E) → dest (l e) ≡ dest (r e))
  (node : (v : V) → f (points v) ≡ dest v)
  (edge : (e : E) → cong f (paths e) ∙ node (r e) ≡ node (l e) ∙ wires e) where
  module Source = O.Maps l r points paths using (Observer; map; node; edge)
  module Target = O.Maps l r dest wires using (Observer; map; node; edge)

  image : Source.Observer → Target.Observer
  Target.map (image a) = f ∘ Source.map a
  Target.node (image a) v = cong f (Source.node a v) ∙ node v
  Target.edge (image a) e =
    assoc (cong f (cong (Source.map a) _)) (cong f (Source.node a (r e))) (node (r e))
    ∙ cong (_∙ node (r e))
      (sym (cong-∙ f (cong (Source.map a) _) (Source.node a (r e)))
        ∙ cong (cong f) (Source.edge a e)
        ∙ cong-∙ f (Source.node a (l e)) (paths e))
    ∙ sym (assoc (cong f (Source.node a (l e))) (cong f (paths e)) (node (r e)))
    ∙ cong (cong f (Source.node a (l e)) ∙_) (edge e)
    ∙ assoc (cong f (Source.node a (l e))) (node (l e)) (wires e)
