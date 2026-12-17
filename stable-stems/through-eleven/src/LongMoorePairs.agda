{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LongMoorePairs where

-- Four suspensions put the remaining cell pairs in the excision range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; move-exp)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.PairCollapse using (inc; pair; collapse)
open import StemThree.FiniteFamilyBound
open import StemThree.TwoPrimaryReadout using (multiply)
import FibreConeExcision

S : Type₀ → Pointed₀
S A = Susp∙ (Susp^' 3 A)
Small : ℕ → Pointed₀ → Type₀
Small d X = ImageBound 3 (pos d ℤ[ π'Gr 16 X ]·_)

abstract
  bottom : (n : ℕ) (f : S₊ (5 + n) → S₊ (5 + n)) → isConnected 5 (P.cofib f)
  bottom n f = isConnectedCofib 3 {f = f}
    (isConnectedFunCancel' f (λ _ → tt) 4
      (isConnected→isConnectedFun 5 (isConnectedSubtr' (suc n) 5 (sphereConnected (5 + n))))
      (isConnected→isConnectedFun 4 (isConnectedSubtr' (suc (suc n)) 4 (sphereConnected (5 + n)))))

  move : (n : ℕ) {A B : Type₀} → A ≃ B → isConnected 2 B →
    (b : B) → Small n (B , b) → (a : A) → Small n (A , a)
  move n {A} {B} e c b q = subst (λ Z → (z : Z) → Small n (Z , z)) (sym (ua e))
    (λ z → Tr.rec (isPropImageBound 3 (pos n ℤ[ π'Gr 16 (B , z) ]·_)) (λ p → subst (λ u → Small n (B , u)) p q)
      (fst (isConnectedPath 1 c b z)))

module Pair (n : ℕ) {A : Type₀} (a : S₊ (6 + n) → A) (b : S₊ (7 + n) → P.cofib a)
  (c : isConnected 5 A) where
  B = P.cofib b
  f = inc b ∘ inc a
  i : S A →∙ S B
  i = up 4 f , refl
  g = collapse ∘ b
  Y = P.cofib∙ (up 4 g)
  G = π'Gr 16 (S A)
  H = π'Gr 16 (S B)
  push = π'∘∙Hom 16 i

  abstract
    connected : isConnectedFun 7 f
    connected = isConnectedComp _ _ 7
      (inrConnected 7 (λ _ → tt) b (isConnected→isConnectedFun 7
        (isConnectedSubtr' (suc n) 7 (sphereConnected (7 + n)))))
      (inrConnected 7 (λ _ → tt) a (isConnected→isConnectedFun 7 (isConnectedSubtr' n 7 (sphereConnected (6 + n)))
        ))
    next : isConnected 5 B
    next = isConnectedFun→isConnected 5 (isConnectedFunCancel f (λ _ → tt) 4
      (isConnectedFunSubtr 4 3 _ connected) (isConnected→isConnectedFun 5 c))

  module E = FibreConeExcision.Attachment 16 8 10 refl (c-up 4 5 c) i (cf-up 4 7 f connected)
  abstract
    carry : (d k : ℕ) → Small d (S A) → Exponent k (π'Gr 16 Y) → Small (d · k) (S B)
    carry d k low high = image-via (pos (d · k) ℤ[ H ]·_)
      (fst push ∘ (pos d ℤ[ G ]·_))
      (λ x → T.map (λ { (v , p) → v , homPresℤ· push v (pos d)
        ∙ cong (pos d ℤ[ H ]·_) p ∙ sym (multiply H x d k) })
        (E.kernel _ (homPresℤ· (π'∘∙Hom 16 E.j) x (pos k) ∙ target _)))
      (image-postcompose (pos d ℤ[ G ]·_) (fst push) low)
      where
      target : Exponent k (π'Gr 16 E.Y)
      target = move-exp 16 k (compEquiv (quotient 4 f (pair a b))
        (invEquiv (quotient 4 g (idEquiv _))))
        (isConnectedSubtr 2 3 (bottom (6 + n) (up 4 g))) (pt Y) high (pt E.Y)
