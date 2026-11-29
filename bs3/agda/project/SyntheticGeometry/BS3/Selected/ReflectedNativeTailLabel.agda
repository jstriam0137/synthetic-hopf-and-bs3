{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedNativeTailLabel where

-- Map the exact canonical label cube through merid while retaining
-- its original concatenation witness. This is the prescribed native
-- tail, rather than a newly chosen proof of reflexivity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.ReflectedNativeLabelUnit as Label
import SyntheticGeometry.BS3.Selected.MapAppendUnitCoherence as Append

module Reading {ℓQ ℓT ℓZ} {Q : Type ℓQ} {T : Type ℓT} {Z : Type ℓZ}
  (read : Q → T) (merid : T → Z) (v : Q) where
  module L = Label.Unit read v
  m : read v ≡ read v → merid (read v) ≡ merid (read v)
  m = cong merid
  a : read v ≡ read v
  a = cong read (refl {x = v} ∙ refl)
  k = congFunct merid a L.eta
  first = lUnit L.eta
  second = cong (_∙ L.eta) L.mapped
  mapped = cong m (first ∙ second)
  last = cong m L.label
  prefix = lUnit (m L.eta) ∙ cong (_∙ m L.eta) (cong m L.mapped)
  word : m L.eta ≡ m (L.eta ∙ refl)
  word = prefix ∙ sym k ∙ last

  comparison : word ≡ cong m (rUnit L.eta)
  comparison = cong (_∙ sym k ∙ last) (sym (Append.left merid L.eta L.mapped))
    ∙ sym (assoc mapped k (sym k ∙ last))
    ∙ cong (mapped ∙_) (compPathl-cancel k last)
    ∙ sym (congFunct m (first ∙ second) L.label)
    ∙ cong (cong m) (sym (assoc first second L.label))
    ∙ cong (cong m) L.comparison
