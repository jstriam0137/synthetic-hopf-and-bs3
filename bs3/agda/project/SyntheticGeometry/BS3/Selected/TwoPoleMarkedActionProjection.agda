{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TwoPoleMarkedActionProjection where

-- Exact square projection of the complete two-map cap action followed by
-- a prescribed boundary-marking correction.  The correction remains a
-- path of the whole boundary, including its vertices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapActionProjection as Projection

private variable ℓX ℓY ℓZ : Level

module North where
  module N = Projection.North

  module Composition {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
    (f : X → Y) (g : Y → Z)
    {z : T.Boundary X} {w : T.Boundary Y} {v : T.Boundary Z}
    (p : T.post f z ≡ w) (q : T.post g w ≡ v) (c : T.Caps z)
    {m : T.post (g ∘ f) z ≡ v}
    (r : cong (T.post g) p ∙ q ≡ m) where

    module Unmarked = N.Composition f g p q c
    module Step = Unmarked.Step

    composed : T.action g q (T.action f p c) ≡ T.action (g ∘ f) m c
    composed = T.action-compose f g p q c
      ∙ cong (λ s → T.action (g ∘ f) s c) r

    marking-square :
      N.change (cong (T.post g) p ∙ q) (N.map (g ∘ f) (N.project c))
        ≡ N.change m (N.map (g ∘ f) (N.project c))
    marking-square = cong
      (λ s → N.change s (N.map (g ∘ f) (N.project c))) r

    private
      action-path = T.action-compose f g p q c
      correction = cong (λ s → T.action (g ∘ f) s c) r
      a = cong N.project action-path
      b = cong N.project correction
      begin = N.alpha (cong (T.post g) p ∙ q) (T.map-caps (g ∘ f) c)
      end = N.alpha m (T.map-caps (g ∘ f) c)
      first = N.alpha q (T.map-caps g (T.action f p c))
      second = cong (N.read g q) (N.alpha p (T.map-caps f c))

      correction-natural : b ∙ end ≡ begin ∙ marking-square
      correction-natural = Square→compPath
        (λ t u → N.alpha (r t) (T.map-caps (g ∘ f) c) u)

    original : cong N.project composed ∙ N.alpha m (T.map-caps (g ∘ f) c)
      ≡ N.alpha q (T.map-caps g (T.action f p c))
        ∙ cong (N.read g q) (N.alpha p (T.map-caps f c))
        ∙ Step.square ∙ marking-square
    original = cong (_∙ end) (congFunct N.project action-path correction)
      ∙ sym (assoc a b end)
      ∙ cong (a ∙_) correction-natural
      ∙ assoc a begin marking-square
      ∙ cong (_∙ marking-square) Unmarked.original
      ∙ sym (assoc first (second ∙ Step.square) marking-square)
      ∙ cong (first ∙_) (sym (assoc second Step.square marking-square))

module South where
  module N = Projection.South

  module Composition {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
    (f : X → Y) (g : Y → Z)
    {z : T.Boundary X} {w : T.Boundary Y} {v : T.Boundary Z}
    (p : T.post f z ≡ w) (q : T.post g w ≡ v) (c : T.Caps z)
    {m : T.post (g ∘ f) z ≡ v}
    (r : cong (T.post g) p ∙ q ≡ m) where

    module Unmarked = N.Composition f g p q c
    module Step = Unmarked.Step

    composed : T.action g q (T.action f p c) ≡ T.action (g ∘ f) m c
    composed = T.action-compose f g p q c
      ∙ cong (λ s → T.action (g ∘ f) s c) r

    marking-square :
      N.change (cong (T.post g) p ∙ q) (N.map (g ∘ f) (N.project c))
        ≡ N.change m (N.map (g ∘ f) (N.project c))
    marking-square = cong
      (λ s → N.change s (N.map (g ∘ f) (N.project c))) r

    private
      action-path = T.action-compose f g p q c
      correction = cong (λ s → T.action (g ∘ f) s c) r
      a = cong N.project action-path
      b = cong N.project correction
      begin = N.alpha (cong (T.post g) p ∙ q) (T.map-caps (g ∘ f) c)
      end = N.alpha m (T.map-caps (g ∘ f) c)
      first = N.alpha q (T.map-caps g (T.action f p c))
      second = cong (N.read g q) (N.alpha p (T.map-caps f c))

      correction-natural : b ∙ end ≡ begin ∙ marking-square
      correction-natural = Square→compPath
        (λ t u → N.alpha (r t) (T.map-caps (g ∘ f) c) u)

    original : cong N.project composed ∙ N.alpha m (T.map-caps (g ∘ f) c)
      ≡ N.alpha q (T.map-caps g (T.action f p c))
        ∙ cong (N.read g q) (N.alpha p (T.map-caps f c))
        ∙ Step.square ∙ marking-square
    original = cong (_∙ end) (congFunct N.project action-path correction)
      ∙ sym (assoc a b end)
      ∙ cong (a ∙_) correction-natural
      ∙ assoc a begin marking-square
      ∙ cong (_∙ marking-square) Unmarked.original
      ∙ sym (assoc first (second ∙ Step.square) marking-square)
      ∙ cong (first ∙_) (sym (assoc second Step.square marking-square))
