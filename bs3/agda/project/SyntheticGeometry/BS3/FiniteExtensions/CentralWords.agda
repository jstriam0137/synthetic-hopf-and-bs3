{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.CentralWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W

module Weights {ℓV ℓG : Level} {V : Group ℓV} {G : Group ℓG}
  (k : GroupHom V G) where
  private
    module V = C.Operations V
    module G = C.Operations G
  Weighted : V .fst → G .fst → G .fst → Type ℓG
  Weighted v x y = x ≡ G._·_ (k .fst v) y

  identity : {x y : G .fst} → x ≡ y → Weighted V.1g x y
  identity {y = y} p = p ∙ sym (cong (λ g → G._·_ g y) (IsGroupHom.pres1 (k .snd)) ∙ G.·IdL y)

  concatenate : {u v : V .fst} {x y z : G .fst}
    → Weighted u x y → Weighted v y z → Weighted (V._·_ u v) x z
  concatenate {u} {v} {x} {y} {z} p q = p
    ∙ cong (G._·_ (k .fst u)) q ∙ G.·Assoc (k .fst u) (k .fst v) z
    ∙ cong (λ g → G._·_ g z) (sym (IsGroupHom.pres· (k .snd) u v))

  symmetry : {v : V .fst} {x y : G .fst}
    → Weighted v x y → Weighted (V.inv v) y x
  symmetry {v} {x} {y} p = sym (G.cancel-head (k .fst v) y)
    ∙ cong (G._·_ (G.inv (k .fst v))) (sym p)
    ∙ cong (λ g → G._·_ g x) (sym (IsGroupHom.presinv (k .snd) v))

  loop-weight : {v : V .fst} {x : G .fst} → Weighted v x x → k .fst v ≡ G.1g
  loop-weight p = G.1gUniqueL _ (sym p)

  module Central (central : (v : V .fst) (g : G .fst)
    → G._·_ (k .fst v) g ≡ G._·_ g (k .fst v)) where
    product : {u v : V .fst} {x a y b : G .fst}
      → Weighted u x a → Weighted v y b
      → Weighted (V._·_ u v) (G._·_ x y) (G._·_ a b)
    product {u} {v} {x} {a} {y} {b} p q = cong₂ G._·_ p q
      ∙ sym (G.·Assoc (k .fst u) a (G._·_ (k .fst v) b))
      ∙ cong (G._·_ (k .fst u)) (G.·Assoc a (k .fst v) b)
      ∙ cong (λ z → G._·_ (k .fst u) (G._·_ z b)) (sym (central v a))
      ∙ cong (G._·_ (k .fst u)) (sym (G.·Assoc (k .fst v) a b))
      ∙ G.·Assoc (k .fst u) (k .fst v) (G._·_ a b)
      ∙ cong (λ z → G._·_ z (G._·_ a b)) (sym (IsGroupHom.pres· (k .snd) u v))

    inverse : {v : V .fst} {x y : G .fst}
      → Weighted v x y → Weighted (V.inv v) (G.inv x) (G.inv y)
    inverse {v} {x} {y} p = cong G.inv p ∙ G.invDistr (k .fst v) y
      ∙ cong (G._·_ (G.inv y)) (sym (IsGroupHom.presinv (k .snd) v))
      ∙ sym (central (V.inv v) (G.inv y))

    power : {v : V .fst} {x y : G .fst}
      → Weighted v x y → (n : ℕ)
      → Weighted (V.power v n) (G.power x n) (G.power y n)
    power p zero = identity refl
    power p (suc n) = product p (power p n)

    word : {u v : V .fst} {x a y b : G .fst}
      → Weighted u x a → Weighted v y b → (w : W.Word)
      → Weighted (W.value V u v w) (W.value G x y w) (W.value G a b w)
    word p q W.first = p
    word p q W.second = q
    word p q W.one = identity refl
    word p q (W.product l r) = product (word p q l) (word p q r)
    word p q (W.inverse w) = inverse (word p q w)

    commute-shifts : (u v : V .fst) (a b : G .fst)
      → G._·_ a b ≡ G._·_ b a → V._·_ u v ≡ V._·_ v u
      → G._·_ (G._·_ (k .fst u) a) (G._·_ (k .fst v) b)
        ≡ G._·_ (G._·_ (k .fst v) b) (G._·_ (k .fst u) a)
    commute-shifts u v a b ab uv = product refl refl
      ∙ cong₂ G._·_ (cong (k .fst) uv) ab ∙ sym (product refl refl)
