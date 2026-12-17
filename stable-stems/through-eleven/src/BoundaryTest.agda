{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BoundaryTest where

-- Adjunction carries precomposition to ordinary suspension. A
-- nullhomotopy after the loop-to-fibre boundary supplies an actual
-- lift after one more suspension, before passing to homotopy groups.
open import Cubical.Foundations.Prelude hiding (lower; Lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun; north; south; merid; toSuspPointed; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
open import CellObstruction using (Null; pointed)

module Adj {A B : Pointed₀} (v : Susp∙ (typ A) →∙ B) where
  lower : A →∙ Ω B
  lower = Iso.inv ΩSuspAdjointIso v

  abstract
    raise : {Z : Type₀} (g : Z → typ A) → Null (fst lower ∘ g) → Null (fst v ∘ suspFun g)
    raise {Z} g = T.map λ { (p , s) → pt B , funExt (λ x →
      sym (cong (λ u → fst u (suspFun g x)) (Iso.sec (ΩSuspAdjointIso {A = A}) v))
      ∙ compare x ∙ cong (λ u → evaluate u x) s ∙ shrink p x) }
      where
      evaluate : (Z → typ (Ω B)) → Susp Z → typ B
      evaluate u north = pt B
      evaluate u south = pt B
      evaluate u (merid z i) = u z i
      compare : (x : Susp Z) →
        fst (Iso.fun (ΩSuspAdjointIso {A = A}) lower) (suspFun g x) ≡ evaluate (fst lower ∘ g) x
      compare north = refl
      compare south = refl
      compare (merid z i) = refl
      shrink : (p : typ (Ω B)) (x : Susp Z) → evaluate (λ _ → p) x ≡ pt B
      shrink p north = refl
      shrink p south = sym p
      shrink p (merid z i) j = p (i ∧ ~ j)

module Fibre {A : Pointed₀} (f : A →∙ A) {D : Pointed₀} (v : D →∙ Ω A) where
  test : D →∙ fiber∙ f
  test = boundary f ∘∙ v

  module At {Z : Pointed₀} (g : Z →∙ D) where
    private
      module Lift (p : test ∘∙ g ≡ const∙ _ _) where
        l : typ Z → typ (Ω A)
        l z i = fst (fst (p i) z)
        bridge : (z : typ Z) → fst (Ω→ f) (l z) ≡ fst v (fst g z)
        bridge z = BoundaryFiber.projection-point f (fst v (fst g z) , λ i → fst (p i) z)

        map : Susp∙ (typ Z) →∙ A
        fst map north = pt A
        fst map south = pt A
        fst map (merid z i) = l z i
        snd map = refl

        step : (x : Susp (typ Z)) → fst f (fst map x)
          ≡ fst (Iso.fun (ΩSuspAdjointIso {A = Z}) (v ∘∙ g)) x
        step north = snd f ∙ refl
        step south = snd f ∙ refl
        step (merid z i) = (λ j → doubleCompPath-filler (sym (snd f))
          (cong (fst f) (l z)) (snd f) j i) ∙ (λ j → bridge z j i)
    abstract
      factor : Null (fst test ∘ fst g) →
        T.∥ Σ[ u ∈ (Susp∙ (typ Z) →∙ A) ]
          fst f ∘ fst u ≡ fst (Iso.fun (ΩSuspAdjointIso {A = Z}) (v ∘∙ g)) ∥₁
      factor q = T.map (λ p → Lift.map p , funExt (Lift.step p))
        (Iso.fun ST.PathIdTrunc₀Iso (pointed (test ∘∙ g) q))
