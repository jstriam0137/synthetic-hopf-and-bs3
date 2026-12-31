{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BoundedSuspension where

-- Passing to the next odd sphere only needs boundedness in two
-- consecutive degrees. At a suitable auxiliary scalar the double
-- suspension gives divisibility in the higher degree.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T

private module AuxiliaryFactors where
  -- For two known exponents and a finite list of word lengths, choose
  -- a scalar p ≥ 2 acting by the identity on both groups, with every
  -- word length invertible modulo p. No primality test is needed.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-zero)
  open import Cubical.Data.Unit using (tt*)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Tactics.NatSolver using (solveℕ!)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (Inverse; inverse)
  open import RelativeMultiple using (Divisible; Killed)
  open import PrimaryVanishing using (Free)
  open import OddWordRange using (Factors)

  private
    unit : (j u : ℕ) → Inverse (suc ((2 + j) · u)) (2 + j)
    unit j u = inverse _ (2 + j) (suc (suc j · u)) (suc j) solveℕ!

    product : (r : ℕ) → Σ[ m ∈ ℕ ] ((u : ℕ) → Factors (suc (suc m · u)) r)
    product zero = 0 , λ _ → tt*
    product (suc r) with product r
    ... | m , w = (m + suc r · suc m) , extend
      where
      extend : (u : ℕ) → Factors (suc (((2 + r) · suc m) · u)) (suc r)
      extend u = subst (λ q → Inverse q (2 + r)) (cong suc solveℕ!) (unit r (suc m · u)) ,
        subst (λ q → Factors q r) (cong suc solveℕ!) (w ((2 + r) · u))

    Id : ℕ → Group₀ → Type₀
    Id p G = (x : fst G) → pos p ℤ[ G ]· x ≡ x

    acts : {G : Group₀} (d k p : ℕ) → p ≡ suc (k · d) → Killed d G → Id p G
    acts {G} d k p eq t x = let i = inverse d p 1 k (+-zero p ∙ eq)
      in sym (GroupStr.·IdR (snd G) _) ∙ snd i G x (t x)

  abstract
    choose : {G H : Group₀} (r d e : ℕ) → Killed (suc d) G → Killed (suc e) H →
      Σ[ n ∈ ℕ ] Factors (2 + n) r × Free (2 + n) G × Divisible (2 + n) H
    choose {G} {H} r d e a b with product r
    ... | m , w = n , w (suc d · suc e) ,
      (λ x q → sym (first x) ∙ q) , λ y → T.∣ y , second y ∣₁
      where
      n : ℕ
      n = (e + d · suc e) + m · (suc d · suc e)
      first : Id (2 + n) G
      first = acts (suc d) (suc m · suc e) (2 + n) solveℕ! a
      second : Id (2 + n) H
      second = acts (suc e) (suc m · suc d) (2 + n) solveℕ! b

open import Cubical.Data.Nat using (ℕ; suc; _+_; isEvenT)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import RelativeMultiple using (Killed; Divisible)
open AuxiliaryFactors using (choose)
import OddWordRange

Bounded : Group₀ → Type₀
Bounded G = T.∥ Σ[ m ∈ ℕ ] Killed (suc m) G ∥₁

Divisor : Group₀ → Type₀
Divisor G = T.∥ Σ[ m ∈ ℕ ] Divisible (2 + m) G ∥₁

abstract
  along : {G H : Group₀} → GroupEquiv G H → Bounded G → Bounded H
  along {G} {H} (e , h) = T.map (λ { (m , a) → m , λ y →
    cong (pos (suc m) ℤ[ H ]·_) (sym (secEq e y))
    ∙ sym (homPresℤ· (GroupEquiv→GroupHom (e , h)) (invEq e y) (pos (suc m)))
    ∙ cong (fst e) (a _) ∙ IsGroupHom.pres1 h })

module At (t g : ℕ) (even : isEvenT (4 + g)) where
  module W (p : ℕ) = OddWordRange.At t g p even
  r = t + g
  G = π'Gr (3 + r) (S₊∙ (3 + g))
  H = π'Gr (4 + r) (S₊∙ (3 + g))
  K = π'Gr (6 + r) (S₊∙ (5 + g))

  abstract
    divisor : Bounded G → Bounded H → Divisor K
    divisor = T.rec2 T.squash₁ λ { (d , a) (e , b) →
      let n , w , free , div = choose {G} {H} (W.j 0) d e a b
      in T.∣ n , W.next (2 + n) w free div ∣₁ }
