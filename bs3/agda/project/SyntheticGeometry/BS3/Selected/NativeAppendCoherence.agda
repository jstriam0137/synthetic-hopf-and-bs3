{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.NativeAppendCoherence where

-- Two successive retained tail units agree with the literal inverse
-- composite used by CarrierNativeCaps, including symDistr/congFunct.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

module Reading {ℓT ℓZ} {T : Type ℓT} {Z : Type ℓZ}
  (merid : T → Z) (v : T) {x : Z} (edge : x ≡ merid v)
  (s : v ≡ v) (a : refl ≡ s) (t : v ≡ v) (b : s ≡ t) where
  first = cong (cong merid) a
  second = cong (cong merid) b
  append = rUnit edge ∙ cong (edge ∙_) first
  next = cong (edge ∙_) second
  prescribed = rUnit edge
    ∙ cong (edge ∙_) (sym (cong (cong merid) (sym b ∙ sym a)))

  comparison : append ∙ next ≡ prescribed
  comparison = sym (assoc (rUnit edge) (cong (edge ∙_) first) next)
    ∙ cong (rUnit edge ∙_) (sym (congFunct (edge ∙_) first second))
    ∙ cong (λ q → rUnit edge ∙ cong (edge ∙_) q)
      (sym (congFunct (cong merid) a b)
      ∙ cong (cong (cong merid)) (cong sym (symDistr a b)))
