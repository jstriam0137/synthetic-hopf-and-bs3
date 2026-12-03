{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianSmashLatching where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (idEquiv; isEquiv; compEquiv; invEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push; cofib; cofib∙)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀→refl_)
import HopfInvariantOne.Continuation.CartesianWedgeLatching as Wedge
import HopfInvariantOne.Continuation.CartesianCofiberEquivalence as Cart

module At {ℓ : Level} {A C : Pointed ℓ} {B D : Type ℓ} (f : typ A → B) (g : typ C → D) where
  module W = Wedge.At {A = A} {C = C} f g
  private
    U = Pushout (idfun Unit) (idfun Unit)
    B∙ : Pointed ℓ
    B∙ = B , f (pt A)
    D∙ : Pointed ℓ
    D∙ = D , g (pt C)
    apex : W.Latch → U
    apex (inl _) = inl tt
    apex (inr _) = inr tt
    apex (push _ i) = push tt i
    joined = Pushout apex W.axes

  along-g = _⋀→refl_ {A = A} {B = C} (idfun (typ A)) g
  along-f = _⋀→refl_ {A = A} {B = C} f (idfun (typ C))
  Latch = Pushout along-g along-f

  attach : Latch → B∙ ⋀ D∙
  attach (inl x) = _⋀→refl_ {A = A} {B = D∙} f (idfun D) x
  attach (inr x) = _⋀→refl_ {A = B∙} {B = C} (idfun B) g x
  attach (push (inl tt) i) = inl tt
  attach (push (inr (a , c)) i) = inr (f a , g c)
  attach (push (push (inl a) j) i) = push (inl (f a)) j
  attach (push (push (inr c) j) i) = push (inr (g c)) j
  attach (push (push (push tt k) j) i) = push (push tt k) j

  private
    switch : Iso joined Latch
    Iso.fun switch (inl (inl tt)) = inl (inl tt)
    Iso.fun switch (inl (inr tt)) = inr (inl tt)
    Iso.fun switch (inl (push tt i)) = push (inl tt) i
    Iso.fun switch (inr (inl z)) = inl (inr z)
    Iso.fun switch (inr (inr z)) = inr (inr z)
    Iso.fun switch (inr (push z i)) = push (inr z) i
    Iso.fun switch (push (inl z) j) = inl (push z j)
    Iso.fun switch (push (inr z) j) = inr (push z j)
    Iso.fun switch (push (push (inl a) i) j) = push (push (inl a) j) i
    Iso.fun switch (push (push (inr c) i) j) = push (push (inr c) j) i
    Iso.fun switch (push (push (push tt k) i) j) = push (push (push tt k) j) i
    Iso.inv switch (inl (inl tt)) = inl (inl tt)
    Iso.inv switch (inr (inl tt)) = inl (inr tt)
    Iso.inv switch (push (inl tt) i) = inl (push tt i)
    Iso.inv switch (inl (inr z)) = inr (inl z)
    Iso.inv switch (inr (inr z)) = inr (inr z)
    Iso.inv switch (push (inr z) i) = inr (push z i)
    Iso.inv switch (inl (push z j)) = push (inl z) j
    Iso.inv switch (inr (push z j)) = push (inr z) j
    Iso.inv switch (push (push (inl a) j) i) = push (push (inl a) i) j
    Iso.inv switch (push (push (inr c) j) i) = push (push (inr c) i) j
    Iso.inv switch (push (push (push tt k) j) i) = push (push (push tt k) i) j
    Iso.ret switch (inl (inl tt)) = refl
    Iso.ret switch (inl (inr tt)) = refl
    Iso.ret switch (inl (push tt _)) = refl
    Iso.ret switch (inr (inl _)) = refl
    Iso.ret switch (inr (inr _)) = refl
    Iso.ret switch (inr (push _ _)) = refl
    Iso.ret switch (push (inl _) _) = refl
    Iso.ret switch (push (inr _) _) = refl
    Iso.ret switch (push (push (inl _) _) _) = refl
    Iso.ret switch (push (push (inr _) _) _) = refl
    Iso.ret switch (push (push (push tt _) _) _) = refl
    Iso.sec switch (inl (inl tt)) = refl
    Iso.sec switch (inr (inl tt)) = refl
    Iso.sec switch (push (inl tt) _) = refl
    Iso.sec switch (inl (inr _)) = refl
    Iso.sec switch (inr (inr _)) = refl
    Iso.sec switch (push (inr _) _) = refl
    Iso.sec switch (inl (push _ _)) = refl
    Iso.sec switch (inr (push _ _)) = refl
    Iso.sec switch (push (push (inl _) _) _) = refl
    Iso.sec switch (push (push (inr _) _) _) = refl
    Iso.sec switch (push (push (push tt _) _) _) = refl

    collapse : joined → cofib W.axes
    collapse (inl _) = inl tt
    collapse (inr x) = inr x
    collapse (push w i) = push w i

    apex-unit : Iso U Unit
    Iso.fun apex-unit _ = tt
    Iso.inv apex-unit = inl
    Iso.sec apex-unit _ = refl
    Iso.ret apex-unit (inl tt) = refl
    Iso.ret apex-unit (inr tt) = push tt
    Iso.ret apex-unit (push tt i) j = push tt (i ∧ j)

    collapse-is-equiv : isEquiv collapse
    collapse-is-equiv = subst isEquiv (funExt λ
      { (inl _) → refl ; (inr _) → refl
      ; (push w i) → λ t → doubleCompPath-filler refl (push w) refl (~ t) i })
      (isoToIsEquiv (pushoutIso apex W.axes (λ _ → tt) W.axes
        (idEquiv _) (isoToEquiv apex-unit) (idEquiv _) refl refl))

    square : (x : joined) → attach (Iso.fun switch x) ≡ W.quotient-attachment (collapse x)
    square (inl (inl tt)) = refl
    square (inl (inr tt)) = refl
    square (inl (push tt _)) = refl
    square (inr (inl _)) = refl
    square (inr (inr _)) = refl
    square (inr (push _ _)) = refl
    square (push (inl (inl a)) j) t = rUnit (push (inl (f a))) t j
    square (push (inl (inr d)) j) t = rUnit (push (inr d)) t j
    square (push (inl (push tt k)) j) t = rUnit (push (push tt k)) t j
    square (push (inr (inl b)) j) t = rUnit (push (inl b)) t j
    square (push (inr (inr c)) j) t = rUnit (push (inr (g c))) t j
    square (push (inr (push tt k)) j) t = rUnit (push (push tt k)) t j
    square (push (push (inl a) i) j) t = rUnit (push (inl (f a))) t j
    square (push (push (inr c) i) j) t = rUnit (push (inr (g c))) t j
    square (push (push (push tt k) i) j) t = rUnit (push (push tt k)) t j

    under : Latch → cofib W.axes
    under x = collapse (Iso.inv switch x)
    through : (x : Latch) → attach x ≡ W.quotient-attachment (under x)
    through x = sym (cong attach (Iso.sec switch x)) ∙ square (Iso.inv switch x)

  presentation : Iso (cofib attach) (cofib W.quotient-attachment)
  presentation = pushoutIso (λ _ → tt) attach (λ _ → tt) W.quotient-attachment
    (compEquiv (isoToEquiv (invIso switch)) (collapse , collapse-is-equiv))
    (idEquiv _) (idEquiv _) refl (funExt through)

  -- Follow the original cartesian cells into the strict smash square.
  -- This map records both cone parameters on their common corner.
  pure-latch : W.X.Latch → Latch
  pure-latch (inl z) = inl (inr z)
  pure-latch (inr z) = inr (inr z)
  pure-latch (push z i) = push (inr z) i

  pure-total : W.X.total →∙ cofib∙ attach
  pure-total .fst (inl tt) = inl tt
  pure-total .fst (inr z) = inr (inr z)
  pure-total .fst (push (inl z) i) = push (inl (inr z)) i
  pure-total .fst (push (inr z) i) = push (inr (inr z)) i
  pure-total .fst (push (push z j) i) = push (push (inr z) j) i
  pure-total .snd = refl

  private
    trim : {Y Z : Type ℓ} (h : Y → Z) {x : Z} {y : Y} (p : x ≡ h y) →
      (refl ∙∙ p ∙∙ (λ i → h ((refl {x = y} ∙ refl) (~ i)))) ≡ p
    trim h p = cong (λ q → refl ∙∙ p ∙∙ cong h (sym q)) (sym (rUnit refl))
      ∙ λ t i → doubleCompPath-filler refl p refl (~ t) i

  pure-comparison : (u : typ W.X.total) →
    Iso.fun presentation (pure-total .fst u) ≡ ≃∙map W.quotient-equivalence .fst u
  pure-comparison (inl tt) = refl
  pure-comparison (inr z) = refl
  pure-comparison (push (inl z) i) t = trim inr (push (inr (inl z))) t i
  pure-comparison (push (inr z) i) t = trim inr (push (inr (inr z))) t i
  pure-comparison (push (push z j) i) t = trim inr (push (inr (push z j))) t i

  pure-is-equiv : isEquiv (pure-total .fst)
  pure-is-equiv = subst isEquiv (funExt λ x →
    cong (Iso.inv presentation) (sym (pure-comparison x)) ∙ Iso.ret presentation (pure-total .fst x))
    (compEquiv (W.quotient-equivalence .fst) (isoToEquiv (invIso presentation)) .snd)

  -- The maps below have the native smash carriers. Their attaching
  -- square is the one defined by the constructors in this module.
  equivalence : cofib∙ attach ≃∙ W.X.tensor
  equivalence = compEquiv∙ (isoToEquiv presentation , refl)
    (compEquiv∙ (invEquiv∙ W.quotient-equivalence) (Cart.At.equivalence f g))
