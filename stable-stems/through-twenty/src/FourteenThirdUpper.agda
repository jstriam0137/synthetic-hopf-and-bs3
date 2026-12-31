{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenThirdUpper where

-- Collapse the first four stages of the circle bundle. The Moore
-- pairs of incidences 6 and 7 contribute nothing to π₁₆. For the
-- remaining pairs, the order-five quotient of the seventh stem
-- and a quotient of the first stem suffice.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.PairCollapse using (inc)
open import StemSeven.CircleExponents using (Exponent)
import CofibreTower as Tower
import FourteenThirdCircle as Circle
import NineIncidence as Nine
import MooreCyclic

module Five = MooreCyclic.Model 7 5
module Six = MooreCyclic.Model 9 6
module Seven = MooreCyclic.Model 11 7
module Eight = MooreCyclic.Model 13 8

abstract
  six : isContr (fst (π'Gr 14 (S₊∙ 11))) → isContr (fst (π'Gr 15 (S₊∙ 11))) →
    Exponent 1 (π'Gr 15 Six.Y)
  six c d = B.bound 1 1
    (λ v → sym (homPresℤ· B.b v (pos 1)) ∙ cong (fst B.b) (isContr→isProp d _ _)
      ∙ IsGroupHom.pres1 (snd B.b)) (λ y _ → isContr→isProp c _ _)
    where module B = Six.L.At 14 (5 , refl)

  eight : Exponent 2 (π'Gr 15 (S₊∙ 15)) → Exponent 2 (π'Gr 15 Eight.Y)
  eight = Eight.L.First.first (13 , refl) (13 , refl) 7 Eight.mark

private
  abstract
    connected : (n : ℕ) {X : Type₀} (a : S₊ (8 + n) → X) (b : S₊ (9 + n) → P.cofib a) →
      isConnectedFun 9 (inc b ∘ inc a)
    connected n a b = isConnectedComp _ _ 9
      (inrConnected 9 (λ _ → tt) b (isConnected→isConnectedFun 9
        (isConnectedSubtr' (suc n) 9 (sphereConnected (9 + n)))))
      (inrConnected 9 (λ _ → tt) a (isConnected→isConnectedFun 9
        (isConnectedSubtr' n 9 (sphereConnected (8 + n)))))

  module Next {X Y Z : Type₀} (f : X → Y) (g : Y → Z)
    (u : isConnectedFun 9 f) (v : isConnectedFun 9 g) where
    module A = Tower.Along f g using (module Estimate; map)
    abstract
      composite : isConnectedFun 9 (g ∘ f)
      composite = isConnectedComp g f 9 v u
      low : isConnected 10 (P.cofib f)
      low = isConnectedCofib 8 {f = f} u
      map : isConnectedFun 9 A.map
      map = isConnectedFunCancel' A.map (λ _ → tt) 9
        (isConnected→isConnectedFun 10 (isConnectedCofib 8 {f = g ∘ f} composite))
        (isConnected→isConnectedFun 9 (isConnectedSubtr 9 1 low))

    open A.Estimate 15 9 8 refl low map public using (bound)

    abstract
      step : (a b : ℕ) (D : Pointed₀) → T.∥ P.cofib g Cubical.Foundations.Equiv.≃ typ D ∥₁ →
        isConnected 2 (typ D) → Exponent a (π'Gr 15 (P.cofib∙ f)) → Exponent b (π'Gr 15 D) →
        Exponent (a Cubical.Data.Nat.· b) (π'Gr 15 (P.cofib∙ (g ∘ f)))
      step a b D e c t h = bound a b t (Tower.move 15 b (P.cofib∙ g) D e c h)

  conn : (n p : ℕ) → isConnected 2 (typ (MooreCyclic.Model.Y n p))
  conn n p = isConnectedSubtr' (suc n) 2 (isConnectedCofib (suc n) {f = fst M.g}
    (isConnectedFunCancel' (fst M.g) (λ _ → tt) (2 + n)
      (isConnected→isConnectedFun (3 + n) (sphereConnected (2 + n)))
      (isConnected→isConnectedFun (2 + n) (isConnectedSubtr (2 + n) 1 (sphereConnected (2 + n))))))
    where module M = MooreCyclic.Model n p

module On (s : Nine.Model) where
  private module A = Circle.On s using (module A₄; module A₈; module B₅; module B₆; module B₇; module B₈)
  open A using (module A₄; module A₈; module B₅; module B₆; module B₇; module B₈)
  j : A₄.B → A₈.B
  j = B₈.f ∘ B₇.f ∘ B₆.f ∘ B₅.f
  Z = P.cofib∙ j
  private
    module L = Next B₅.f B₆.f (connected 0 _ _) (connected 2 _ _)
    module M = Next (B₆.f ∘ B₅.f) B₇.f L.composite (connected 4 _ _) using (composite; step)
    module H = Next (B₇.f ∘ B₆.f ∘ B₅.f) B₈.f M.composite (connected 6 _ _) using (composite; step)

  abstract
    connected-quotient : isConnected 10 (typ Z)
    connected-quotient = isConnectedCofib 8 {f = j} H.composite

    exponent : Exponent 5 (π'Gr 15 Five.Y) → Exponent 1 (π'Gr 15 Six.Y) →
      Exponent 1 (π'Gr 15 Seven.Y) → Exponent 2 (π'Gr 15 Eight.Y) →
      Exponent 10 (π'Gr 15 Z)
    exponent e f g h = H.step 5 2 Eight.Y B₈.orient (conn 13 8)
      (M.step 5 1 Seven.Y B₇.orient (conn 11 7)
        (L.step 5 1 Six.Y B₆.orient (conn 9 6)
          (Tower.move 15 5 (P.cofib∙ B₅.f) Five.Y B₅.orient (conn 7 5) e) f) g) h
