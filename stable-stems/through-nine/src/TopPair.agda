{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TopPair where

-- The two cells of dimensions seven and eight become a Moore pair
-- of degree four after two suspensions. Its twelfth homotopy group
-- is annihilated by eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; congSuspEquiv)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.PairCollapse using (inc; pair)
open import StemSeven.NineRunExcision using (up; quotient; move-exp)
open import StemSeven.EtaPre using (module With)
import StemSeven.MiddleDegree as M
import TopMoore

private
  module Raise (n : ℕ) where
    X = S₊∙ (suc n)
    Y = S₊∙ (suc (suc n))
    E = suspMapπ'Hom {A = X} n

    identity : With.straight (idfun∙ X) ≡ idfun∙ Y
    identity i .fst north = north
    identity i .fst south = south
    identity i .fst (merid z j) = merid z j
    identity i .snd = refl

    abstract
      degree : (f : X →∙ X) → M.Degree n f 4 → M.Degree (suc n) (With.straight f) 4
      degree f (d , a , p) = d , a , cong ST.∣_∣₂ (With.to-normal f) ∙ cong (fst E) p
        ∙ homPresℤ· E ST.∣ idfun∙ X ∣₂ d
        ∙ cong (d ℤ[ π'Gr (suc n) Y ]·_) (cong ST.∣_∣₂ (sym (With.to-normal (idfun∙ X)) ∙ identity))

module On (e : Enhanced) where
  open Enhanced e using (t; a₅; a₆; a₇; r₆; e₆; r₈; e₈)
  i : P.cofib a₅ → P.cofib a₇
  i = inc a₇ ∘ inc a₆

  private
    module D = M.On t r₆ e₆ r₈ e₈
    u : S₊ 9 → S₊ 9
    u = up 2 D.v

    comparison : Susp (Susp (P.cofib i)) ≃ P.cofib u
    comparison = compEquiv (congSuspEquiv (congSuspEquiv (pair a₆ a₇)))
      (invEquiv (quotient 2 D.v (idEquiv _)))

    connected : isConnected 2 (P.cofib u)
    connected = isConnectedSubtr 2 8 (isConnectedCofib 8 (isConnectedFunCancel' u (λ _ → tt) 9
      (isConnected→isConnectedFun 10 (sphereConnected 9))
      (isConnected→isConnectedFun 9 (isConnectedSubtr 9 1 (sphereConnected 9)))))

  abstract
    eight : Exponent 8 (π'Gr 11 (Susp∙ (Susp (P.cofib i))))
    eight x = T.rec (ST.squash₂ _ _) (λ { (p , d) →
      move-exp 11 8 comparison connected (P.inl tt)
        (TopMoore.eight (u , refl) (Raise.degree 7 (With.straight (D.v , p))
          (Raise.degree 6 (D.v , p) d))) north x }) D.degree₄
