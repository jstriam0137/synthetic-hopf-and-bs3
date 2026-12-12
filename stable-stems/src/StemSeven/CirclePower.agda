{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CirclePower where

-- Doubling on the circle agrees with loop squaring after any based
-- map into a loop space. No H-map hypothesis is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (circle)
open import StemSeven.ProjectiveDouble using (α; doubled)

dbl : {X : Type₀} {e : X} → (e ≡ e) → (e ≡ e)
dbl p = p ∙ p

diag : {X : Type₀} {e : X} (q : Path (e ≡ e) refl refl) →
  PathP (λ i → rUnit (refl {x = e}) i ≡ rUnit refl i) (q ∙ q) (cong dbl q)
diag {e = e} q = _▷_ {A = λ i → rUnit (refl {x = e}) i ≡ rUnit refl i}
  (λ i → (λ j → rUnit (q j) i) ∙ (λ j → lUnit (q j) i))
  (sym (cong₂Funct _∙_ q q))

private
  twice : S¹ → S¹
  twice base = base
  twice (loop i) = (loop ∙ loop) i

  unit : {X : Type₀} {e : X} (v : e ≡ e) → refl ≡ v →
    Σ[ u ∈ (v ≡ dbl v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (q ∙ q) (cong dbl q))
  unit {e = e} v = J {x = refl {x = e}} (λ v _ →
    Σ[ u ∈ (v ≡ dbl v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (q ∙ q) (cong dbl q)))
    (rUnit refl , diag)

  natural : {X : Type₀} {e : X} (f : S¹ → e ≡ e) → f base ≡ refl →
    (a : S¹) → f (twice a) ≡ dbl (f a)
  natural f u base = fst (unit _ (sym u))
  natural f u (loop j) i =
    (_◁_ {A = λ k → fst (unit _ (sym u)) k ≡ fst (unit _ (sym u)) k}
      (cong-∙ f loop loop) (snd (unit _ (sym u)) (cong f loop))) i j

  chart : S¹ ≃ typ (Ω BT)
  chart = compEquiv (invEquiv circle) (compPathrEquiv (sym (invEq circle base)))

  at-base : fst chart base ≡ refl
  at-base = rCancel _

abstract
  scale : {X : Type₀} {e : X} (f : typ (Ω BT) → e ≡ e) → f refl ≡ refl →
    (ω : typ (Ω BT)) → f (α ω) ≡ f ω ∙ f ω
  scale f p ω = cong f (doubled ω ∙ cong dbl (sym path) ∙ sym (natural (fst chart) at-base a))
    ∙ natural (λ x → f (fst chart x)) (cong f at-base ∙ p) a ∙ cong (λ x → dbl (f x)) path
    where
    a : S¹
    a = invEq chart ω
    path : fst chart a ≡ ω
    path = secEq chart ω
