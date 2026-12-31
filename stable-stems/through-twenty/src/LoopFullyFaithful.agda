{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopFullyFaithful where

-- An unstable full-faithfulness range for the loop functor. The
-- triangle on the suspension unit makes the counit as connected
-- as required for mapping into a truncated target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
open import Cubical.Functions.Fibration using (fiberCong)
open import Cubical.HITs.Susp using (Susp∙; north; toSusp; ΩSuspAdjointIso)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import PointedEmbedding using (based)

module Reflect {A B : Type} (a : A) (f : A → B)
  (c : isConnected 2 A) (d : isConnected 2 B) (n : ℕ)
  (e : isConnectedFun n (cong {x = a} {y = a} f)) where
  private
    along : (x : A) → isConnectedFun n (cong {x = x} {y = a} f)
    along x = T.rec (isPropΠ λ _ → isPropIsContr)
      (λ p → subst (λ u → isConnectedFun n (cong {x = u} {y = a} f)) p e)
      (fst (isConnectedPath 1 c a x))

    center : fiber f (f a)
    center = a , refl

    at : (u : fiber f (f a)) → isConnected n (u ≡ center)
    at (x , q) = subst (isConnected n) (fiberCong f q) (along x q)

    connected : isConnected (suc n) (fiber f (f a))
    connected = T.∣ center ∣ₕ , T.elim (λ _ → isOfHLevelPath _ (T.isOfHLevelTrunc _) _ _)
      (λ x → sym (Iso.inv (T.PathIdTruncIso n) (fst (at x))))

  abstract
    unloop : isConnectedFun (suc n) f
    unloop y = T.rec isPropIsContr
      (λ p → subst (λ z → isConnected (suc n) (fiber f z)) p connected)
      (fst (isConnectedPath 1 d (f a) y))

module For (k : ℕ) (X : Pointed₀) (c : isConnected (3 + k) (typ X)) where
  L = Ω X
  R = Susp∙ (typ L)
  n = suc k + suc k
  ε : R →∙ X
  ε = Iso.fun ΩSuspAdjointIso (idfun∙ L)
  private
    loops = isConnectedPath (2 + k) c (pt X) (pt X)
    triangle : (p : typ L) → cong (fst ε) (toSusp L p) ≡ p
    triangle p = doubleCompPath-filler refl (cong (fst ε) (toSusp L p)) refl
      ∙ cong (λ g → fst g p) (Iso.ret ΩSuspAdjointIso (idfun∙ L))

  abstract
    counit : isConnectedFun (2 + n) (fst ε)
    counit = Reflect.unloop north (fst ε)
      (isConnectedSubtr' (suc k) 2 (isConnectedSusp (2 + k) loops))
      (isConnectedSubtr' (suc k) 2 c) (suc n)
      (isConnectedFunCancel (toSusp L) (cong (fst ε)) n
        (isConnectedσ k {A = L} loops)
        (subst (isConnectedFun (suc n)) (sym (funExt triangle)) isConnectedId))

    loop : (m : ℕ) (Z : Pointed₀) → m ≤ 2 + n → isOfHLevel m (typ Z) →
      isEquiv (Ω→ {A = X} {B = Z})
    loop m Z bound h = subst isEquiv (funExt λ f → →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ p → cong (λ q → sym (snd f) ∙∙ cong (fst f) q ∙∙ snd f) (triangle p)))
      (snd (compEquiv (based north (fst ε) Z , test) (isoToEquiv (invIso ΩSuspAdjointIso))))
      where
      test : isEquiv (based north (fst ε) Z)
      test = snd (Σ-cong-equiv-fst {B = λ g → g north ≡ pt Z}
        (_ , elim.isEquivPrecompose (fst ε) m (λ _ → typ Z , h)
          (isConnectedFun≤ m (2 + n) _ bound counit)))
