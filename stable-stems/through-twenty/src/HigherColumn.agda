{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module HigherColumn where

-- One degree beyond the first residual column. Double loops
-- of the strict pullback one degree lower already suffice.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma using (ΣPathP; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import RelativePaths using (module Twice)
open import ColumnShift using (Connected; move; all-two)
import ResidualColumn
open import GraphEdge using (along)

abstract
  connected : {A B : Type} (f : A → B) (x : A) (b : B) → f x ≡ b
    → Connected A → Connected (b ≡ b) → Connected (fiber f b)
  connected {A} {B} f x b p a v = ST.∣ x , p ∣₂ , ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ { (y , q) → step y q })
    where
    paths : Connected (f x ≡ b)
    paths = along (compPathlEquiv p) v
    step : (y : A) (q : f y ≡ b) → ST.∣ x , p ∣₂ ≡ ST.∣ y , q ∣₂
    step = move a x (λ y → (q : f y ≡ b) → ST.∣ x , p ∣₂ ≡ ST.∣ y , q ∣₂)
      (λ _ → isPropΠ λ _ → ST.squash₂ _ _) (λ q → T.rec (ST.squash₂ _ _)
        (λ r → cong ST.∣_∣₂ (ΣPathP (refl , r)))
        (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp paths ST.∣ p ∣₂ ST.∣ q ∣₂)))

  shift : {A B C D : Type} (f : A → B) (g : C → D) (e : A ≃ C) (h : B ≃ D)
    → ((x : A) → g (fst e x) ≡ fst h (f x)) → (b : B)
    → fiber f b ≃ fiber g (fst h b)
  shift f g e h p b = compEquiv
    (Σ-cong-equiv-snd (λ x → compEquiv (congEquiv h) (compPathlEquiv (p x))))
    (Σ-cong-equiv-fst {B = λ x → g x ≡ fst h b} e)

module OneMore {A B : Type} (f : A → B) (x : A) where
  private
    module At (y : A) where
      E = (cong {x = y} {y = y} f)
      z : fiber f (f y)
      z = y , refl
      take : z ≡ z → fiber E refl
      take p = cong fst p , λ i j → snd (p j) i
      put : fiber E refl → z ≡ z
      put t i = fst t i , λ j → snd t j i
      loop : isGroupoid (fiber E refl) → isGroupoid (z ≡ z)
      loop = isOfHLevelRetract 3 take put (λ _ → refl)

  abstract
    small : Connected A → isGroupoid (fiber (At.E x) refl) → (b : B) → isOfHLevel 4 (fiber f b)
    small c u b = isOfHLevelΩ→isOfHLevel 2 λ { (y , p) →
      J (λ v r → isGroupoid (Path (fiber f v) (y , r) (y , r))) (At.loop y
        (move c x (λ t → isGroupoid (fiber (At.E t) refl)) (λ _ → isPropIsOfHLevel 3) u y)) p }

module At (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X))))))) (Z : Pointed₀) where
  module D = ResidualColumn.For X c
  module P = D.PullGraph
  module Q = D.At Z
  module L = D.At (Ω Z)
  open D.A using (B; R)
  F = P.F
  M = P.M
  N = P.N
  t = const∙ M Z
  C = fiber Q.W.compare (const∙ _ _)
  E = cong {x = t} {y = t} (F Z)
  abstract
    size : Connected (typ B → R →∙ Z) → Connected (typ B → R →∙ Ω Z)
      → isEquiv (D.At.W.compare (Ω (Ω (Ω Z)))) → isOfHLevel 4 C
    size a b e = isOfHLevelRespectEquiv 4
      (invEquiv (shift Q.W.compare (F Z) (_ , Q.P.packing) Q.G.out Q.G.square _))
      (OneMore.small (F Z) t (along (_ , Q.P.packing) a) loop _)
      where
      h : (z : N →∙ Ω Z) → isGroupoid (fiber (F (Ω Z)) z)
      h = Twice.small (F (Ω Z)) (all-two (F (Ω Z)) (const∙ _ _)
        (along (_ , L.P.packing) b) (P.two (Ω Z) (D.At.detect _ e)))
      loop : isGroupoid (fiber E refl)
      loop = isOfHLevelRespectEquiv 3
        (invEquiv (shift E (F (Ω Z)) (P.L M Z) (P.L N Z) (λ _ → refl) refl)) (h _)
