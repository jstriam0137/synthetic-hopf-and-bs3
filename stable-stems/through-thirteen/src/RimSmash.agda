{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimSmash where

-- The Hopf construction splits the suspended product after collapse of
-- the wedge. The chosen section is natural in the six-sphere variable.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp; Susp∙; Susp^'; north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
open import Cubical.Data.Sigma using (_×_; map-×)
open import Cubical.HITs.Wedge using (⋁↪; _⋁∙ₗ_)
open import Cubical.HITs.SmashProduct.Base using (SmashJoinIso)
open import Cubical.HITs.Susp using (suspFunComp; suspFunConst; suspFunIdFun)
import Cubical.HITs.Join as J
import StemSeven.JamesJoin as JJ
open import StemSeven.NineRunExcision using (up; compose; quotient)

B = S₊∙ 3 ⋁∙ₗ S₊∙ 6
U = S₊ 3 × S₊ 6
incl : typ B → U
incl = ⋁↪ {A = S₊∙ 3} {B = S₊∙ 6}

shift : (S₊ 6 → S₊ 6) → U → U
shift = map-× (idfun _)

abstract
  identity : {A : Type₀} (k : ℕ) → up k (idfun A) ≡ idfun _
  identity zero = refl
  identity (suc k) = cong suspFun (identity k) ∙ suspFunIdFun

  constant : {A C : Type₀} (k : ℕ) (b : C) → up (suc k) (λ (_ : A) → b) ≡ λ _ → north
  constant zero b = suspFunConst b
  constant (suc k) b = cong suspFun (constant k b) ∙ suspFunConst north

private
  E = JJ.left 3 (S₊ 6)
  I₀ = SmashJoinIso {A = S₊∙ 3} {B = S₊∙ 6}
  sm = compEquiv (isoToEquiv I₀) E
  col : U → P.cofib incl
  col = P.inr

  hopf : J.join (S₊ 3) (S₊ 6) → Susp U
  hopf (J.inl x) = north
  hopf (J.inr y) = south
  hopf (J.push x y i) = merid (x , y) i

  compute : (z : J.join (S₊ 3) (S₊ 6)) → suspFun col (hopf z) ≡ Iso.inv I₀ z
  compute (J.inl x) = refl
  compute (J.inr y) = refl
  compute (J.push x y i) = refl

  natural : (ρ : S₊ 6 → S₊ 6) (z : J.join (S₊ 3) (S₊ 6)) →
    hopf (J.join→ (idfun _) ρ z) ≡ suspFun (shift ρ) (hopf z)
  natural ρ (J.inl x) = refl
  natural ρ (J.inr y) = refl
  natural ρ (J.push x y i) = refl

  s₀ = hopf ∘ invEq E
  p₀ = fst sm ∘ suspFun col

  abstract
    sec₀ : (x : S₊ 10) → p₀ (s₀ x) ≡ x
    sec₀ x = cong (fst sm) (compute (invEq E x))
      ∙ cong (fst E) (Iso.sec I₀ (invEq E x)) ∙ secEq E x

    null₀ : p₀ ∘ suspFun incl ≡ (λ _ → fst sm north)
    null₀ = cong (fst sm ∘_) (sym (suspFunComp col incl)
      ∙ cong suspFun (funExt λ x → sym (P.push x)) ∙ suspFunConst (P.inl tt))

    move₀ : (ρ : S₊ 6 → S₊ 6) (x : S₊ 10) → s₀ (up 4 ρ x) ≡ suspFun (shift ρ) (s₀ x)
    move₀ ρ x = cong hopf (cong (invEq E)
      (sym (cong (up 4 ρ) (secEq E x)) ∙ sym (JJ.natural-left 3 ρ (invEq E x)))
      ∙ retEq E (J.join→ (idfun _) ρ (invEq E x))) ∙ natural ρ (invEq E x)

p = up 7 p₀
s : S₊∙ 17 →∙ Susp∙ (Susp^' 7 U)
s = up 7 s₀ , refl

abstract
  sphere : P.cofib (up 8 incl) ≃ S₊ 17
  sphere = quotient 7 (suspFun incl) (compEquiv (quotient 1 incl (idEquiv _)) sm)

  null : (x : Susp^' 8 (typ B)) → north ≡ p (up 8 incl x)
  null = funExt⁻ (sym (sym (compose 7 p₀ (suspFun incl)) ∙ cong (up 7) null₀ ∙ constant 6 (fst sm north)))

  sec : (x : S₊ 17) → p (fst s x) ≡ x
  sec = funExt⁻ (sym (compose 7 p₀ s₀) ∙ cong (up 7) (funExt sec₀) ∙ identity 7)

  move : (ρ : S₊ 6 → S₊ 6) → fst s ∘ up 11 ρ ≡ up 8 (shift ρ) ∘ fst s
  move ρ = sym (compose 7 s₀ (up 4 ρ)) ∙ cong (up 7) (funExt (move₀ ρ))
    ∙ compose 7 (suspFun (shift ρ)) s₀
