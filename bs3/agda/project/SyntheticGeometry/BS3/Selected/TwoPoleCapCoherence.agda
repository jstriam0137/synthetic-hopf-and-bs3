{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TwoPoleCapCoherence where

-- Whole endpoint data form two based square path spaces: the square
-- components may move along with their caps.  This supplies coherence
-- between complete action proofs without truncating a fixed square fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T

private variable ℓX ℓY ℓZ : Level

contractible : {Y : Type ℓY} (z : T.Boundary Y) → isContr (T.Caps z)
contractible (n , s , p , q) .fst = (R.vertical p q , refl) , (R.horizontal p q , refl)
contractible z .snd c t .fst .fst = c .fst .snd (~ t)
contractible z .snd c t .fst .snd j = c .fst .snd (~ t ∨ j)
contractible z .snd c t .snd .fst = c .snd .snd (~ t)
contractible z .snd c t .snd .snd j = c .snd .snd (~ t ∨ j)

paths : {Y : Type ℓY} {z : T.Boundary Y} {c d : T.Caps z}
  (p q : c ≡ d) → p ≡ q
paths {z = z} {c} {d} = isContr→isProp (isContr→isContrPath (contractible z) c d)

map-subst-slice : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {z z′ : T.Boundary X} (p : z ≡ z′) (c : T.Caps z)
  → T.map-caps f (subst T.Caps p c)
    ≡ subst T.Caps (cong (T.post f) p) (T.map-caps f c)
map-subst-slice f p c = sym (substCommSlice T.Caps (T.Caps ∘ T.post f)
  (λ z → T.map-caps f {z = z}) p c)

map-subst-coherence : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {z z′ : T.Boundary X} (p : z ≡ z′) (c : T.Caps z)
  → map-subst-slice f p c ≡ T.map-subst f p c
map-subst-coherence f p c = paths (map-subst-slice f p c) (T.map-subst f p c)

action-compose-slice : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {z : T.Boundary X} {w : T.Boundary Y} {v : T.Boundary Z}
  (p : T.post f z ≡ w) (q : T.post g w ≡ v) (c : T.Caps z)
  → T.action g q (T.action f p c)
    ≡ T.action (g ∘ f) (cong (T.post g) p ∙ q) c
action-compose-slice f g p q c = cong (subst T.Caps q) (map-subst-slice g p (T.map-caps f c))
  ∙ sym (substComposite T.Caps (cong (T.post g) p) q (T.map-caps g (T.map-caps f c)))
  ∙ cong (subst T.Caps (cong (T.post g) p ∙ q)) (T.map-compose f g c)

action-compose-coherence : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {z : T.Boundary X} {w : T.Boundary Y} {v : T.Boundary Z}
  (p : T.post f z ≡ w) (q : T.post g w ≡ v) (c : T.Caps z)
  → action-compose-slice f g p q c ≡ T.action-compose f g p q c
action-compose-coherence f g p q c = paths
  (action-compose-slice f g p q c) (T.action-compose f g p q c)
