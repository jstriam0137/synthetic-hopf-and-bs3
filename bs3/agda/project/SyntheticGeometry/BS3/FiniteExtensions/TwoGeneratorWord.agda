{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord where

-- The literal two-generator word language used by the original central
-- extension witnesses.  Naturality is a full equality in the target group.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

data Word : Type₀ where
  first second one : Word
  product : Word → Word → Word
  inverse : Word → Word

value : {ℓ : Level} (G : Group ℓ) → G .fst → G .fst → Word → G .fst
value G a c first = a
value G a c second = c
value G a c one = GroupStr.1g (G .snd)
value G a c (product l r) = GroupStr._·_ (G .snd) (value G a c l) (value G a c r)
value G a c (inverse w) = GroupStr.inv (G .snd) (value G a c w)

natural : {ℓ ℓ' : Level} {G : Group ℓ} {H : Group ℓ'}
  (s : GroupHom G H) (a c : G .fst) (w : Word)
  → s .fst (value G a c w) ≡ value H (s .fst a) (s .fst c) w
natural s a c first = refl
natural s a c second = refl
natural s a c one = IsGroupHom.pres1 (s .snd)
natural {H = H} s a c (product l r) = IsGroupHom.pres· (s .snd) _ _
  ∙ cong₂ (GroupStr._·_ (H .snd)) (natural s a c l) (natural s a c r)
natural {H = H} s a c (inverse w) = IsGroupHom.presinv (s .snd) _
  ∙ cong (GroupStr.inv (H .snd)) (natural s a c w)

square fourth : Word → Word
square w = product w w
fourth w = square (square w)

binary axial-conjugate axial-fourth : Word
binary = product (square (product first second)) (inverse (fourth first))
axial-conjugate = product (product (product second first) (inverse second)) first
axial-fourth = product (square second) (inverse (fourth first))

unit-value : {ℓ : Level} (G : Group ℓ) (w : Word)
  → value G (GroupStr.1g (G .snd)) (GroupStr.1g (G .snd)) w ≡ GroupStr.1g (G .snd)
unit-value G first = refl
unit-value G second = refl
unit-value G one = refl
unit-value G (product l r) = cong₂ (GroupStr._·_ (G .snd)) (unit-value G l) (unit-value G r)
  ∙ GroupStr.·IdL (G .snd) (GroupStr.1g (G .snd))
unit-value G (inverse w) = cong (GroupStr.inv (G .snd)) (unit-value G w) ∙ GroupTheory.inv1g G
