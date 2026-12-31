{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenCircleLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send)
open IsGroupHom

-- Blakers–Massey lifts a multiple of each class to the preceding
-- pair of cells. Its exponent then kills this lift.
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
import Cubical.HITs.Truncation as Tr
open import StemSeven.PairCollapse using (inc; collapse; pair)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient)
import FibreConeExcision
import LongMoorePairs as Old

S : Type₀ → Pointed₀
S A = Susp∙ (Susp^' 13 A)

Size : ℕ → Type₀ → Type₀
Size k A = Exponent k (π'Gr 29 (S A))

abstract
  move : {k : ℕ} {A : Type₀} (Y : Pointed₀) → A ≃ typ Y → isConnected 2 (typ Y) →
    Exponent k (π'Gr 29 Y) → (a : A) → Exponent k (π'Gr 29 (A , a))
  move {k} Y e c p = subst (λ X → (x : X) → Exponent k (π'Gr 29 (X , x))) (sym (ua e))
    (λ y → Tr.rec (isPropΠ (λ _ → ST.squash₂ _ _)) (λ q → subst (λ z → Exponent k (π'Gr 29 (typ Y , z))) q p)
      (fst (isConnectedPath 1 c (pt Y) y)))

  first : (u : S₊ 3 → S₊ 3) → isConnected 4 (P.cofib u)
  first u = isConnectedCofib 2 {f = u} (isConnectedFunCancel' u (λ _ → tt) 3
    (isConnected→isConnectedFun 4 (sphereConnected 3))
    (isConnected→isConnectedFun 3 (isConnectedSubtr 3 1 (sphereConnected 3))))

  initial : (u : S₊ 3 → S₊ 3) → Exponent 1 (π'Gr 29 (P.cofib∙ (up 14 u))) → Size 1 (P.cofib u)
  initial u h = move (P.cofib∙ (up 14 u)) (invEquiv (quotient 14 u (idEquiv _)))
    (isConnectedSubtr 2 3 (Old.bottom 12 (up 14 u))) h (pt (S (P.cofib u)))

module Pair (n : ℕ) {A : Type₀} (a : S₊ (4 + n) → A) (b : S₊ (5 + n) → P.cofib a)
  (c : isConnected 4 A) where
  B = P.cofib b
  f = inc b ∘ inc a
  g = collapse ∘ b
  Y = P.cofib∙ (up 14 g)
  i : S A →∙ S B
  i = up 14 f , refl

  abstract
    connected : isConnectedFun 5 f
    connected = isConnectedComp _ _ 5
      (inrConnected 5 (λ _ → tt) b (isConnected→isConnectedFun 5
        (isConnectedSubtr' (suc n) 5 (sphereConnected (5 + n)))))
      (inrConnected 5 (λ _ → tt) a (isConnected→isConnectedFun 5
        (isConnectedSubtr' n 5 (sphereConnected (4 + n)))))

    next : isConnected 4 B
    next = isConnectedFun→isConnected 4 (isConnectedFunCancel f (λ _ → tt) 3
      (isConnectedFunSubtr 3 2 _ connected) (isConnected→isConnectedFun 4 c))

  module E = FibreConeExcision.Attachment 29 17 14 refl (c-up 14 4 c) i
    (isConnectedFunSubtr 15 4 _ (cf-up 14 5 f connected))

  private
    G = π'Gr 29 (S B)
    j = π'∘∙Hom 29 E.j
    p = π'∘∙Hom 29 i

  abstract
    carry : (l h : ℕ) → Size l A → Exponent h (π'Gr 29 Y) → Size (l · h) B
    carry l h low high x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      multiply G x l h ∙ cong (pos l ℤ[ G ]·_) (sym t) ∙ send {n = l} p v (low v) })
      (E.kernel _ (homPresℤ· j x (pos h) ∙ target (fst j x)))
      where
      target : Exponent h (π'Gr 29 E.Y)
      target = move Y (compEquiv (quotient 14 f (pair a b)) (invEquiv (quotient 14 g (idEquiv _))))
        (isConnectedSubtr 2 3 (Old.bottom (14 + n) (up 14 g))) high (pt E.Y)
