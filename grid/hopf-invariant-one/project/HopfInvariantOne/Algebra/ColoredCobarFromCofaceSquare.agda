{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarFromCofaceSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.ColoredCobarFiniteComparison as Comp
import HopfInvariantOne.Algebra.ColoredCobarNamedSubcomplex as Named
import HopfInvariantOne.Algebra.ColoredCobarFiniteCone as Cone
import HopfInvariantOne.Algebra.ColoredCobarDegreewiseComparison as Degreewise

-- Only the actual square-zero law on the retained finite colored
-- cochains is required here. The normalized square follows from its
-- split inclusion, including when the last column is truncated.
module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  open AbGroupStr (V .snd) using (0g; _+_; +Comm; +Assoc; +IdL; +IdR)
  open Comp.At A combine V twice m hiding (module FromSquare)
  module N = Named.At A combine V twice m
  module Graded = Degreewise.At A combine V twice m
  δ = dC zero m (λ _ _ → 0g)
  ∂ = dN zero m (λ _ → 0g)
  i = include zero m
  private
    shuffle : ∀ w x y z → (w + x) + (y + z) ≡ (w + y) + (x + z)
    shuffle w x y z = sym (+Assoc _ _ _) ∙ cong (w +_) (+Assoc _ _ _ ∙ cong (_+ z) (+Comm x y) ∙ sym (+Assoc _ _ _)) ∙ +Assoc _ _ _
    c-coupling-add : ∀ {r} (f g : Q.W m r) ts x → Q.c-step (λ as t → f as t + g as t) ts x ≡ Q.c-step f ts x + Q.c-step g ts x
    c-coupling-add {r} f g ts x = cong (λ u → u ts .fst x) (IsGroupHom.pres· (Q.coupling m r .snd) (λ a → f a , 0g) (λ a → g a , 0g))
    d-add : ∀ j n u v f g → dC j n (λ t x → u t x + v t x) (addC j n f g)
      ≡ addC j n (dC j n u f) (dC j n v g)
    d-add j zero u v tt tt = refl
    d-add j (suc n) u v (f , fs) (g , gs) = ΣPathP (funExt (λ t → funExt (λ x →
        cong ((u t x + v t x) +_) (B.δ-add (f t) (g t) x) ∙ shuffle _ _ _ _))
      , cong (λ a → dC (suc j) n a (addC (suc j) n fs gs)) (funExt (λ ts → funExt (c-coupling-add f g ts)))
        ∙ d-add (suc j) n (Q.c-step f) (Q.c-step g) fs gs)
    δ-add : ∀ f g → δ (addC zero m f g) ≡ addC zero m (δ f) (δ g)
    δ-add f g = cong (λ u → dC zero m u (addC zero m f g)) (funExt (λ t → funExt (λ x → sym (+IdL 0g))))
      ∙ d-add zero m (λ _ _ → 0g) (λ _ _ → 0g) f g
    left-zero : ∀ j n c → addC j n (cz j n) c ≡ c
    left-zero j zero tt = refl
    left-zero j (suc n) (f , fs) = ΣPathP (funExt (λ t → funExt (λ x → +IdL (f t x))) , left-zero (suc j) n fs)
  ColoredSquare = ∀ c → δ (δ c) ≡ cz zero m

  module FromSquare (square : ColoredSquare) where
    normalized-square : ∀ a → ∂ (∂ a) ≡ nz zero m
    normalized-square a = N.reflect zero m (Cone.full-window m) (∂ (∂ a)) (nz zero m)
      (sym (N.chain-map (∂ a)) ∙ cong δ (sym (N.chain-map a)) ∙ square (i a) ∙ sym (include-zero zero m))

    cone-square : Finite.FiniteSquare
    cone-square z = sym (cong (λ u → Finite.E.T zero m (Finite.E.T zero m u)) (pair-components zero m z))
      ∙ cong (Finite.E.T zero m) (compute zero m (λ _ _ → 0g) (λ _ → 0g) c a)
      ∙ compute zero m (λ _ _ → 0g) (λ _ → 0g) (addC zero m (δ c) (i a)) (∂ a)
      ∙ cong₂ (pair zero m) colored (normalized-square a) ∙ zeros-pair zero m
      where
      c = col zero m z
      a = norm zero m z
      colored : addC zero m (δ (addC zero m (δ c) (i a))) (i (∂ a)) ≡ cz zero m
      colored = cong (λ u → addC zero m u (i (∂ a)))
        (δ-add (δ c) (i a) ∙ cong₂ (addC zero m) (square c) (N.chain-map a) ∙ left-zero zero m (i (∂ a)))
        ∙ twice-C zero m (i (∂ a))

    module All = FromFiniteSquare cone-square
    open All public using (surjective-cycle; reflects-boundary)
    module ByDegree = Graded.FromFiniteSquare cone-square
    open ByDegree public using (surjective; reflects)
