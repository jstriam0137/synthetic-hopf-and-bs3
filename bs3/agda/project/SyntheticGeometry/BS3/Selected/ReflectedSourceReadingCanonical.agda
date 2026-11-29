{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedSourceReadingCanonical where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.ScalarSourceUnitWord as Scalar
import SyntheticGeometry.BS3.Selected.MapUnitCoherence as Unit

module Reading {ℓY ℓT ℓZ} {Y : Type ℓY} {T : Type ℓT} {Z : Type ℓZ}
  (g : Y → Z) (merid : T → Z) (v : T)
  {x y z : Y} (a : x ≡ y) (b : y ≡ z) (edge : g z ≡ merid v) where
  p = cong g a
  q = cong g b
  h = cong g (a ∙ b)
  face = sym (congFunct g a b)
  tail = cong merid (refl {x = v} ∙ refl)
  k = congFunct merid (refl {x = v}) refl
  delta = cong (cong merid) (rUnit (refl {x = v}))
  module W = Scalar.Diagram p q edge h face tail (sym k)
  word = W.word
  prefix = W.front ∙ assoc p q edge ∙ cong (_∙ edge) face
  append = cong (h ∙_) (rUnit edge ∙ cong (edge ∙_) delta)
  simple = prefix ∙ append

  unit : rUnit refl ∙ sym k ≡ delta
  unit = cong (_∙ sym k) (sym (Unit.right-unit merid (refl {x = v})))
    ∙ compPathr-cancel (sym k) delta
  normalize : word ≡ simple
  normalize = Scalar.normalize p q edge h face tail (sym k)
    ∙ cong (λ t → W.front ∙ assoc p q edge ∙ cong (_∙ edge) face
        ∙ cong (h ∙_) (rUnit edge ∙ cong (edge ∙_) t)) unit
    ∙ cong (W.front ∙_) (assoc (assoc p q edge) (cong (_∙ edge) face) append)
    ∙ assoc W.front (assoc p q edge ∙ cong (_∙ edge) face) append
