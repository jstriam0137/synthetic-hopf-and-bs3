{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedNativeTailWord where

-- The complete geometry-unit/read2/edge/label suffix reduces to the
-- exact retained native right-unit tail. No endpoint proof is replaced
-- by a different witness merely because it has the same endpoints.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.MapAppendUnitCoherence as Append
import SyntheticGeometry.BS3.Selected.HomotopyUnitSquare as Homotopy
import SyntheticGeometry.BS3.Selected.ScalarNativeUnitWord as Scalar
import SyntheticGeometry.BS3.Selected.ReflectedNativeTailLabel as Label

private
  split-five : ∀ {ℓ} {X : Type ℓ} {a b c d e f z : X}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ f) (u : f ≡ z)
    → p ∙ q ∙ r ∙ s ∙ t ∙ u ≡ (p ∙ q ∙ r ∙ s ∙ t) ∙ u
  split-five p q r s t u =
    cong (λ v → p ∙ q ∙ r ∙ v) (assoc s t u)
    ∙ cong (λ v → p ∙ q ∙ v) (assoc r (s ∙ t) u)
    ∙ cong (p ∙_) (assoc q (r ∙ s ∙ t) u)
    ∙ assoc p (q ∙ r ∙ s ∙ t) u

module Reading {ℓY ℓQ ℓT ℓZ}
  {Y : Type ℓY} {Q : Type ℓQ} {T : Type ℓT} {Z : Type ℓZ}
  (arc : Q → Y) (g : Y → Z) (read : Q → T) (merid : T → Z)
  (edge : (q : Q) → g (arc q) ≡ merid (read q))
  (v : Q) {x : Y} (h : x ≡ arc v) where
  eta : v ≡ v
  eta = refl ∙ refl
  move = cong arc eta
  u = cong (cong arc) (rUnit (refl {x = v}))
  unit = rUnit h ∙ cong (h ∙_) u
  p = cong g h
  m = cong g move
  tail : merid (read v) ≡ merid (read v)
  tail = cong merid (refl ∙ refl)
  end-tail : merid (read v) ≡ merid (read v)
  end-tail = cong merid ((refl ∙ refl) ∙ refl)
  n = cong merid (cong read eta)
  module E = Homotopy.Reading (g ∘ arc) (merid ∘ read) edge v eta (rUnit refl)
  module W = Scalar.Diagram p (edge v) tail m E.a n E.b
  module L = Label.Reading read merid v

  A : g x ≡ g (arc v) → g x ≡ merid (read v)
  A q = q ∙ edge v ∙ tail
  K : merid (read v) ≡ merid (read v) → g x ≡ merid (read v)
  K q = p ∙ edge v ∙ q
  k = congFunct g h move
  first = cong A (cong (cong g) unit)
  second = cong A k
  third = sym (assoc p m (edge v ∙ tail))
  fourth = cong (p ∙_) (assoc m (edge v) tail)
  fifth = cong (λ q → p ∙ q ∙ tail) E.natural
  sixth = cong (p ∙_) (sym (assoc (edge v) n tail))
  seventh = cong K (sym L.k)
  eighth = cong K L.last
  rest = third ∙ fourth ∙ fifth ∙ sixth ∙ seventh ∙ eighth

  native : cong g (h ∙ move) ∙ edge v ∙ tail ≡ p ∙ edge v ∙ end-tail
  native = second ∙ rest
  word : p ∙ edge v ∙ tail ≡ p ∙ edge v ∙ end-tail
  word = first ∙ native
  simple : p ∙ edge v ∙ tail ≡ p ∙ edge v ∙ end-tail
  simple = cong K (cong (cong merid) (rUnit (refl ∙ refl)))

  prefix = cong A (rUnit p ∙ cong (p ∙_) E.a)
  staged : m ∙ edge v ≡ edge v ∙ n
    → p ∙ edge v ∙ tail ≡ p ∙ edge v ∙ n ∙ tail
  staged face = prefix ∙ third ∙ fourth ∙ cong (λ q → p ∙ q ∙ tail) face ∙ sixth

  normalize : word ≡ simple
  normalize = assoc first second rest
    ∙ cong (_∙ rest) (sym (congFunct A (cong (cong g) unit) k))
    ∙ cong (λ q → cong A q ∙ rest) (Append.right g h u)
    ∙ split-five prefix third fourth fifth sixth (seventh ∙ eighth)
    ∙ cong (λ face → staged face ∙ seventh ∙ eighth) E.comparison
    ∙ cong (_∙ seventh ∙ eighth) (Scalar.normalize p (edge v) tail m E.a n E.b)
    ∙ cong (cong K L.prefix ∙_) (sym (congFunct K (sym L.k) L.last))
    ∙ sym (congFunct K L.prefix (sym L.k ∙ L.last))
    ∙ cong (cong K) L.comparison
