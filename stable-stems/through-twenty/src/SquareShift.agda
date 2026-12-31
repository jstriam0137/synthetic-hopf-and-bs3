{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SquareShift where

-- Put the output degree on the left. This keeps successive cofiber
-- sequences in the same grading as suspension and the sphere library.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substSubst⁻; subst⁻Subst)
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
import HopfInvariantOne.SteenrodSource.TotalSquares as Total

H : ℕ → Pointed₀ → Type₀
H n A = coHomRed n ℤ/2 A

module Index (n i : ℕ) where
  module At (m : ℕ) (p : n + i ≡ m) where
    act : {X : Pointed₀} → H n X → H m X
    act {X} x = subst (λ d → H d X) p (SqRed⁺ n i x)

    abstract
      value : {X : Pointed₀} (x : H n X) →
        fst (Reduced.At.embed X m) (act x) ≡
          fst (Total.Construction.Sq (typ X) i) (fst (Reduced.At.embed X n) x)
      value {X} x = sym (λ j → fst (Reduced.At.embed X (p j))
        (subst-filler (λ d → H d X) p (SqRed⁺ n i x) j)) ∙ Reduced.At.square X n i x

      natural : {X Y : Pointed₀} (f : X →∙ Y) (x : H n Y) →
        coHomFun∙ m f (act x) ≡ act (coHomFun∙ n f x)
      natural {X} {Y} f x = sym (fromPathP {A = λ j → H (p j) X} (λ j → coHomFun∙ (p j) f
        (subst-filler (λ d → H d Y) p (SqRed⁺ n i x) j)))
        ∙ cong (subst (λ d → H d X) p) (SqRed⁺-natural n i f x)

      reflects : {X : Pointed₀} (x : H n X) →
        act x ≡ 0ₕ∙ m → SqRed⁺ n i x ≡ 0ₕ∙ (n + i)
      reflects {X} x q = sym (subst⁻Subst (λ d → H d X) p (SqRed⁺ n i x))
        ∙ cong (subst (λ d → H d X) (sym p)) q
        ∙ fromPathP {A = λ j → H (p (~ j)) X} (λ j → 0ₕ∙ (p (~ j)))

      onto : {X : Pointed₀} → ((y : H (n + i) X) → T.∥ Σ[ x ∈ H n X ] SqRed⁺ n i x ≡ y ∥₁)
        → (z : H m X) → T.∥ Σ[ x ∈ H n X ] act x ≡ z ∥₁
      onto {X} e z = T.map (λ { (v , t) → v ,
        cong (subst (λ d → H d X) p) t ∙ substSubst⁻ (λ d → H d X) p z })
        (e (subst (λ d → H d X) (sym p) z))

  open At (i + n) (+-comm n i) public
