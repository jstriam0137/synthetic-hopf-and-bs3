{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesCupFormula where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Wedge.Base using (⋁↪; fold⋁)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.James.Inductive.Base as J
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₕ_; _+ₖ_)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.JamesDimension
import StemSeven.JamesProduct as T

private
  V = P.Pushout (⋁↪ {A = X} {B = X}) fold⋁
  two : typ X → typ X → Stage.𝕁 2
  two b c = b J.∷ (c J.∷ J.[])
  chart₂ = Stage.𝕁₂≃P[X×X←X⋁X→X]
  chart₃ = Stage.𝕁ₙ₊₂≃Pushout 1

-- All other faces in the two pushouts defining J₃ have dimension at most
-- eight. A homotopy on triples therefore extends for a 9-connected target.
module Detect {Z : Type₀} (conn : isConnected 11 Z) (f g : Stage.𝕁 3 → Z)
  (wordwise : (a b c : typ X) →
    f (a J.∷ two b c) ≡ g (a J.∷ two b c)) where
  private
    fibre : Stage.𝕁 3 → Type₀
    fibre w = f w ≡ g w
    low : (w : Stage.𝕁 3) → isConnected 9 (fibre w)
    low w = isConnectedSubtr' 1 9 (isConnectedPath 10 conn _ _)

    on-left : PT.∥ ((x : typ X) (w : Stage.𝕁 2) → fibre (x J.∷ w)) ∥₁
    on-left = PT.rec PT.squash₁ with-right (dim-pair (λ p → H (fst p) (P.inr (snd p)))
      (λ p → low (fst p J.∷ invEq chart₂ (P.inr (snd p)))))
      where
      H : typ X → V → Type₀
      H x t = fibre (x J.∷ invEq chart₂ t)
      left : (x : typ X) (p : typ X × typ X) → H x (P.inl p)
      left x (b , c) = subst (λ w → fibre (x J.∷ w)) (sym (retEq chart₂ (two b c))) (wordwise x b c)
      with-right : ((p : typ X × typ X) → H (fst p) (P.inr (snd p))) →
        PT.∥ ((x : typ X) (w : Stage.𝕁 2) → fibre (x J.∷ w)) ∥₁
      with-right right = PT.map (λ h x w → subst (λ t → fibre (x J.∷ t))
        (retEq chart₂ w) (assemble h x (fst chart₂ w)))
        (dim-sphere-wedge squares (λ p → isConnectedPathP 9
          (isConnectedPath 10 conn _ _) _ _))
        where
        squares : typ X × W → Type₀
        squares (x , w) = PathP (λ i → H x (P.push w i)) (left x (⋁↪ w)) (right (x , fold⋁ w))
        assemble : ((p : _) → squares p) → (x : typ X) (t : V) → H x t
        assemble h x (P.inl p) = left x p
        assemble h x (P.inr s) = right (x , s)
        assemble h x (P.push w i) = h (x , w) i

    Outer = P.Pushout (Stage.f {n = 1}) (Stage.g {n = 1})
    G : Outer → Type₀
    G t = fibre (invEq chart₃ t)

    pieces : ((x : typ X) (w : Stage.𝕁 2) → fibre (x J.∷ w)) →
      ((w : Stage.𝕁 2) → G (P.inr w)) → PT.∥ f ≡ g ∥₁
    pieces h right = PT.map (λ fill → funExt λ w → subst fibre (retEq chart₃ w)
      (assemble fill (fst chart₃ w)))
      (dim-seam₃ squares (λ t → isConnectedPathP 9 (isConnectedPath 10 conn _ _) _ _))
      where
      left : (a : typ X × Stage.𝕁 2) → G (P.inl a)
      left (x , w) = subst fibre (sym (retEq chart₃ (x J.∷ w))) (h x w)
      squares : Stage.𝕁Push 1 → Type₀
      squares t = PathP (λ i → G (P.push t i)) (left (Stage.f t)) (right (Stage.g t))
      assemble : ((t : _) → squares t) → (v : Outer) → G v
      assemble h (P.inl x) = left x
      assemble h (P.inr w) = right w
      assemble h (P.push t i) = h t i

  homotopy : PT.∥ f ≡ g ∥₁
  homotopy = PT.rec2 PT.squash₁ pieces on-left
    (dim-stage₂ (λ w → G (P.inr w)) (λ w → low (invEq chart₃ (P.inr w))))

-- Integral cohomology of the actual finite stage, before any pullback.
stage-cup : ST.∣ (λ w → T.linear (T.as-words w) ⌣ₖ T.quadratic (T.as-words w)) ∣₂ ≡
  (ST.∣ (λ w → T.cubic (T.as-words w)) ∣₂ +ₕ
    (ST.∣ (λ w → T.cubic (T.as-words w)) ∣₂ +ₕ ST.∣ (λ w → T.cubic (T.as-words w)) ∣₂))
stage-cup = Iso.inv ST.PathIdTrunc₀Iso
  (PT.rec PT.squash₁ (λ hom → Detect.homotopy (isConnectedSubtr 11 2 (isConnectedKn 11)) left right
    (λ a b c → cong (λ h → h (a , b , c)) hom)) (Iso.fun ST.PathIdTrunc₀Iso T.finite-three-letter-product))
  where
  left = λ w → T.linear (T.as-words w) ⌣ₖ T.quadratic (T.as-words w)
  right = λ w → T.cubic (T.as-words w) +ₖ (T.cubic (T.as-words w) +ₖ T.cubic (T.as-words w))
