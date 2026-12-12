{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedBindingTailCanonical where

-- Retain the entire source-reading prefix and actual Pair face, while
-- replacing the chosen native suffix only by its exact checked unit
-- normal form. The fixed native endpoint path is unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ReflectedPoleBindingCalculation as Binding
import SyntheticGeometry.BS3.Selected.ReflectedGeometryCanonical as Geometry
import SyntheticGeometry.BS3.Selected.ReflectedNativeTailWord as Tail

module Construction {ℓX ℓY ℓQ ℓZ ℓT}
  {X : Type ℓX} {Y : Type ℓY} {Q : Type ℓQ} {Z : Type ℓZ} {T : Type ℓT}
  (f : X → Y) (arc : Q → Y) (g : Y → Z)
  (read : Q → T) (merid : T → Z)
  (edge : (q : Q) → g (arc q) ≡ merid (read q))
  {a b : X} {d : Y} (v : Q) (c s : a ≡ b) (source : s ≡ c ∙ refl)
  (outgoing : f b ≡ arc v) (incoming : f a ≡ d) (turn : d ≡ arc v)
  (face : cong f c ∙ outgoing ≡ incoming ∙ turn) where

  module G = Geometry.Construction f arc v c s source outgoing incoming turn face
  module C = Binding.Construction f arc g read merid edge v c turn
  module A = C.At s source G.data′ C.canonical
  module N = Tail.Reading arc g read merid edge v (incoming ∙ turn)
  K : f a ≡ arc v → g (f a) ≡ merid (read v)
  K q = cong g q ∙ edge v ∙ C.tail
  frame = G.P.prefix ∙ face
  simple : C.input s G.data′ ≡ C.output G.data′
  simple = A.source-reading ∙ cong K frame ∙ N.simple

  opaque
    unfolding Binding.Reading.image-with
    literal : A.image-with G.simple
      ≡ A.source-reading ∙ cong K G.simple ∙ N.native
    literal = refl
  normalize : A.image-with G.simple ≡ simple
  normalize = literal
    ∙ cong (λ p → A.source-reading ∙ cong K p ∙ N.native)
        (assoc G.P.prefix face N.unit)
    ∙ cong (A.source-reading ∙_)
      (cong (_∙ N.native) (congFunct K frame N.unit)
      ∙ sym (assoc (cong K frame) (cong K N.unit) N.native))
    ∙ cong (λ p → A.source-reading ∙ cong K frame ∙ p) N.normalize
