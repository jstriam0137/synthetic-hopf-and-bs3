{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimeSectionRestriction where

-- At height eight, acyclicity below eight allows restriction
-- across a six-connected map for a loop family of exponent p.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→const; Ω→pres∙)
open import Cubical.Homotopy.Connected
open import LoopDetection using (Mod)
import LoopMultiple
import LoopFullyFaithful
import FiniteCoefficientDetection

Exponent : ℕ → Pointed₀ → Type
Exponent p X = (x : typ (Ω X)) → fst (LoopMultiple.On.pow X p) x ≡ refl

module Vanish (p : ℕ) (X : Pointed₀) (c : isConnected 6 (typ X))
  (m : Mod p X 7) (Y : Pointed₀) (h : isOfHLevel 8 (typ Y)) (q : Exponent p Y) where
  private
    module A = LoopMultiple.On X
    module B = LoopMultiple.On Y
    a = fst (A.pow p)

    abstract
      connected : isConnectedFun 7 a
      connected y = T.rec isPropIsContr (λ r → subst (λ z → isConnected 7 (fiber a z)) r
        (FiniteCoefficientDetection.By.On.connected p X (isConnectedSubtr 4 2 c) 5 m))
        (fst (isConnectedPath 1 (isConnectedPath 2 (isConnectedSubtr 3 3 c) _ _) refl y))

      act : (f : X →∙ Y) (k : ℕ) (x : typ (Ω X)) →
        fst (Ω→ f) (fst (A.pow k) x) ≡ fst (B.pow k) (fst (Ω→ f) x)
      act f zero x = snd (Ω→ f)
      act f (suc k) x = Ω→pres∙ f x _ ∙ cong (fst (Ω→ f) x ∙_) (act f k x)

      null : (f : X →∙ Y) → Ω→ f ≡ Ω→ (const∙ X Y)
      null f = →∙Homogeneous≡ (isHomogeneousPath _ _)
        (isoFunInjective (elim.isIsoPrecompose a 7 (λ _ → typ (Ω Y) , h _ _) connected) _ _
          (funExt λ x → act f p x ∙ q _)) ∙ sym Ω→const

  abstract
    maps : isContr (X →∙ Y)
    maps = const∙ X Y , λ f → sym (sym (retEq e f) ∙ cong (invEq e) (null f) ∙ retEq e _)
      where
      e : (X →∙ Y) ≃ (Ω X →∙ Ω Y)
      e = Ω→ , LoopFullyFaithful.For.loop 3 X c 8 Y (2 , refl) h

module Along {A B : Pointed₀} (j : A →∙ B) (u : isConnectedFun 6 (fst j))
  (c : isConnected 2 (typ B)) (p : ℕ) (Q : typ B → Type) (q : (b : typ B) → Q b)
  (h : isOfHLevel 8 (Q (pt B))) (hom : isHomogeneous (Q (pt B) , q (pt B)))
  (d : Exponent p (Q (pt B) , q (pt B))) where
  private
    a = pt A
    f = fst j
  F : Pointed₀
  F = fiber f (pt B) , (a , snd j)

  module With (m : Mod p F 7) where
    private
      abstract
        base : isContr (F →∙ (Q (pt B) , q (pt B)))
        base = Vanish.maps p F (u (pt B)) m _ h d

        based : isContr ((fiber f (f a) , (a , refl)) →∙ (Q (f a) , q (f a)))
        based = transport (λ i → isContr
          ((fiber f (snd j (~ i)) , a , λ l → snd j ((~ i) ∧ l))
            →∙ (Q (snd j (~ i)) , q (snd j (~ i))))) base

        same : isHomogeneous (Q (f a) , q (f a))
        same = subst (λ y → isHomogeneous (Q y , q y)) (sym (snd j)) hom
      diag : (b : typ B) → Q b → fiber f b → Q b
      diag _ v _ = v

      abstract
        local : (y : Q (f a)) → isContr ((fiber f (f a) , (a , refl)) →∙ (Q (f a) , y))
        local y = subst (λ Z → isContr ((fiber f (f a) , (a , refl)) →∙ Z)) (same y)
          based

        first : isEquiv (diag (f a))
        first = isoToIsEquiv (iso (diag (f a)) (λ v → v (a , refl))
          (λ v → cong fst (isContr→isProp (local (v (a , refl)))
            (const∙ _ _) (v , refl))) (λ _ → refl))

        each : (b : typ B) → isEquiv (diag b)
        each b = T.rec (isPropIsEquiv _) (λ t → subst (λ z → isEquiv (diag z)) t first)
          (fst (isConnectedPath 1 c (f a) b))

      e : (b : typ B) → Q b ≃ (fiber f b → Q b)
      e b = diag b , each b
      pull : ((b : typ B) → Q b) → (x : typ A) → Q (f x)
      pull t x = t (f x)
      read : ((x : typ A) → Q (f x)) → (b : typ B) → fiber f b → Q b
      read t b (x , r) = subst Q r (t x)
      back : ((x : typ A) → Q (f x)) → (b : typ B) → Q b
      back t b = invEq (e b) (read t b)

    abstract
      equiv : isEquiv pull
      equiv = isoToIsEquiv (iso pull back
        (λ t → funExt λ x → funExt⁻ (secEq (e (f x)) (read t (f x))) (x , refl) ∙ substRefl {B = Q} (t x))
        (λ t → funExt λ b → cong (invEq (e b)) (funExt λ { (x , r) → fromPathP (cong t r) })
          ∙ retEq (e b) (t b)))
