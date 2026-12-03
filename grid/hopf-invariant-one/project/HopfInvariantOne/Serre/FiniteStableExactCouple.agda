{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.FiniteStableExactCouple where

-- Constructive finite convergence for the actually iterated stable
-- couple. A derived absolute group embeds into the initial absolute
-- group with precisely the image of the iterated tower map. Vanishing
-- of either its source or its target therefore proves actual vanishing.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
import HopfInvariantOne.Serre.DerivedStableExactCouple as Derived
import HopfInvariantOne.Serre.IteratedStableExactCouple as Iterated

shift-index : ℕ → ℕ → ℕ
shift-index zero n = n
shift-index (suc r) n = shift-index r (suc n)

module Construction {ℓ : Level} (C : Couple 0 ℓ) where
  module I = Iterated.Construction C
  open I using (page)
  module P (r : ℕ) = Couple (page r)
  module D (r : ℕ) = Derived.Construction (page r)
  module Ag (r N q t : ℕ) = AbGroupStr (P.Absolute r N q t .snd)
  module Eg (r N q t : ℕ) = AbGroupStr (P.Layer r N q t .snd)

  one-step-inclusion : (r N q t : ℕ)
    → P.Absolute (suc r) N q t .fst → P.Absolute r (suc N) q (suc t) .fst
  one-step-inclusion r N q t x = invEq (D.actual-image r N q t .fst) x .fst

  one-step-hom : (r N q t : ℕ)
    → AbGroupHom (P.Absolute (suc r) N q t) (P.Absolute r (suc N) q (suc t))
  one-step-hom r N q t = compGroupHom
    (GroupEquiv→GroupHom (invGroupEquiv (D.actual-image r N q t)))
    (fst , makeIsGroupHom (λ _ _ → refl))

  one-step-injective : (r N q t : ℕ) {x y : P.Absolute (suc r) N q t .fst}
    → one-step-inclusion r N q t x ≡ one-step-inclusion r N q t y → x ≡ y
  one-step-injective r N q t {x} {y} p =
    sym (secEq e x) ∙ cong (e .fst) (Σ≡Prop (λ _ → PT.squash₁) p) ∙ secEq e y
    where e = D.actual-image r N q t .fst

  one-step-square : (r N q t : ℕ) (x : P.Absolute (suc r) N (suc q) t .fst)
    → one-step-inclusion r N q t (P.step (suc r) N q t .fst x)
      ≡ P.step r (suc N) q (suc t) .fst (one-step-inclusion r N (suc q) t x)
  one-step-square r N q t x = cong fst
    (cong (invEq e₀)
      (sym (cong (P.step (suc r) N q t .fst) (secEq e₁ x))
        ∙ D.step-compute r N q t (invEq e₁ x))
      ∙ retEq e₀ _)
    where
    e₀ = D.actual-image r N q t .fst
    e₁ = D.actual-image r N (suc q) t .fst

  one-step-image : (r N q t : ℕ) (x : P.Absolute (suc r) N q t .fst)
    → isInIm (P.step r (suc N) q (suc t)) (one-step-inclusion r N q t x)
  one-step-image r N q t x = invEq (D.actual-image r N q t .fst) x .snd

  inclusion-hom : (r N q t : ℕ)
    → AbGroupHom (P.Absolute r N q t) (P.Absolute 0 (shift-index r N) q (shift-index r t))
  inclusion-hom zero N q t = idGroupHom
  inclusion-hom (suc r) N q t = compGroupHom (one-step-hom r N q t)
    (inclusion-hom r (suc N) q (suc t))

  inclusion : (r N q t : ℕ)
    → P.Absolute r N q t .fst → P.Absolute 0 (shift-index r N) q (shift-index r t) .fst
  inclusion r N q t = inclusion-hom r N q t .fst

  inclusion-injective : (r N q t : ℕ) {x y : P.Absolute r N q t .fst}
    → inclusion r N q t x ≡ inclusion r N q t y → x ≡ y
  inclusion-injective zero N q t p = p
  inclusion-injective (suc r) N q t p = one-step-injective r N q t
    (inclusion-injective r (suc N) q (suc t) p)

  inclusion-step : (r N q t : ℕ) (x : P.Absolute r N (suc q) t .fst)
    → inclusion r N q t (P.step r N q t .fst x)
      ≡ P.step 0 (shift-index r N) q (shift-index r t) .fst (inclusion r N (suc q) t x)
  inclusion-step zero N q t x = refl
  inclusion-step (suc r) N q t x =
    cong (inclusion r (suc N) q (suc t)) (one-step-square r N q t x)
    ∙ inclusion-step r (suc N) q (suc t) (one-step-inclusion r N (suc q) t x)

  tower-power : (r N q t : ℕ)
    → AbGroupHom (P.Absolute 0 N (shift-index r q) t) (P.Absolute 0 N q t)
  tower-power zero N q t = idGroupHom
  tower-power (suc r) N q t = compGroupHom (tower-power r N (suc q) t) (P.step 0 N q t)

  inclusion-image : (r N q t : ℕ) (x : P.Absolute r N q t .fst)
    → isInIm (tower-power r (shift-index r N) q (shift-index r t)) (inclusion r N q t x)
  inclusion-image zero N q t x = PT.∣ x , refl ∣₁
  inclusion-image (suc r) N q t x = PT.rec PT.squash₁
    (λ { (y , iy=x) → PT.map
      (λ { (z , powerz=inclY) → z ,
        cong (P.step 0 (shift-index r (suc N)) q (shift-index r (suc t)) .fst) powerz=inclY
          ∙ sym (inclusion-step r (suc N) q (suc t) y)
          ∙ cong (inclusion r (suc N) q (suc t)) iy=x })
      (inclusion-image r (suc N) (suc q) (suc t) y) })
    (one-step-image r N q t x)

  absolute-from-target-contractible : (r N q t : ℕ)
    → isContr (P.Absolute 0 (shift-index r N) q (shift-index r t) .fst)
    → isContr (P.Absolute r N q t .fst)
  absolute-from-target-contractible r N q t contr = Ag.0g r N q t , λ x → sym
    (inclusion-injective r N q t
      (sym (contr .snd (inclusion r N q t x))
        ∙ contr .snd (Ag.0g 0 (shift-index r N) q (shift-index r t))
        ∙ sym (IsGroupHom.pres1 (inclusion-hom r N q t .snd))))

  absolute-from-source-contractible : (r N q t : ℕ)
    → isContr (P.Absolute 0 (shift-index r N) (shift-index r q) (shift-index r t) .fst)
    → isContr (P.Absolute r N q t .fst)
  absolute-from-source-contractible r N q t contr = Ag.0g r N q t , λ x → sym
    (inclusion-injective r N q t (PT.rec (Ag.is-set 0 (shift-index r N) q (shift-index r t) _ _)
      (λ { (z , powerz=inclX) → sym powerz=inclX
        ∙ cong (tower-power r (shift-index r N) q (shift-index r t) .fst)
          (sym (contr .snd z) ∙ contr .snd _)
        ∙ IsGroupHom.pres1 (tower-power r (shift-index r N) q (shift-index r t) .snd)
        ∙ sym (IsGroupHom.pres1 (inclusion-hom r N q t .snd)) })
      (inclusion-image r N q t x)))

  layer-from-absolutes-contractible : (r N q t : ℕ)
    → isContr (P.Absolute r N q t .fst)
    → isContr (P.Absolute r (suc N) (advance r q) t .fst)
    → isContr (P.Layer r N q t .fst)
  layer-from-absolutes-contractible r N q t left-zero right-zero =
    Eg.0g r N q t , λ x → sym (PT.rec (Eg.is-set r N q t _ _)
      (λ { (a , ja=x) → sym ja=x
        ∙ cong (P.connecting r N q t .fst)
          (sym (left-zero .snd a) ∙ left-zero .snd (Ag.0g r N q t))
        ∙ IsGroupHom.pres1 (P.connecting r N q t .snd) })
      (P.exact-inclusion r N q t x
        (sym (right-zero .snd (P.inclusion r N q t .fst x))
          ∙ right-zero .snd (Ag.0g r (suc N) (advance r q) t))))
