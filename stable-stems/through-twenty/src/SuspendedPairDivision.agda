{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspendedPairDivision where

-- A pair of successive cells only contributes its Moore quotient
-- in the excision range. A scalar prime to p annihilating the
-- quotient therefore preserves p-divisibility.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv; idEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-suc; +-zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; move-exp)
open import StemSeven.PairCollapse using (inc; collapse; pair)
open import RelativeMultiple using (Divisible; Killed)
import ScalarDivision
import FibreConeExcision
private
  abstract
    connected-cone : {A : Type₀} (f : A → A) → isConnected 2 (P.cofib (up 2 f))
    connected-cone f = isConnectedCofib 0 {f = up 2 f}
      (isConnectedFunCancel' (up 2 f) (λ _ → tt) 1
        (isConnected→isConnectedFun 2 (c-up 2 0 (isConnectedZero _)))
        (isConnected→isConnectedFun 1 (isConnectedSubtr 1 1 (c-up 2 0 (isConnectedZero _)))))

-- Each extra suspension raises the allowed index by two.
module Shift (d : ℕ) where

  S : Type₀ → Pointed₀
  S A = Susp∙ (Susp^' (4 + d) A)

  module At (n r p : ℕ) {X : Type₀} (c : isConnected 4 X)
    (u : S₊ (1 + (r + n)) → X) (v : S₊ (suc (1 + (r + n))) → P.cofib u) where

    b = (4 + d) + n
    j = (d + 4) + b
    f = inc v ∘ inc u
    g = collapse ∘ v
    Y = P.cofib∙ (up (5 + d) g)
    B = S (P.cofib v)
    i : S X →∙ B
    i = up (5 + d) f , refl

    private
      module D = ScalarDivision.At (π'Gr (2 + j) B) (π'-comm (1 + j) {A = B}) p
      abstract
        connected : isConnectedFun n f
        connected = isConnectedComp _ _ n
          (inrConnected n (λ _ → tt) v (isConnected→isConnectedFun n
            (isConnectedSubtr n (3 + r) (sphereConnected (suc (1 + (r + n)))))))
          (inrConnected n (λ _ → tt) u (isConnected→isConnectedFun n
            (isConnectedSubtr n (2 + r) (sphereConnected (1 + (r + n))))))

        index : 4 + j ≡ 3 + j + 1
        index = sym (+-suc (3 + j) 0 ∙ cong suc (+-zero (3 + j)))

      module E = FibreConeExcision.Attachment (2 + j) (4 + (d + 4)) b index (c-up (5 + d) 4 c) i
        (cf-up (5 + d) n f connected)

      abstract
        target : (e : ℕ) → Killed e (π'Gr (2 + j) Y) → Killed e (π'Gr (2 + j) E.Y)
        target e bound = move-exp (2 + j) e (compEquiv (quotient (5 + d) f (pair u v))
          (invEquiv (quotient (5 + d) g (idEquiv _))))
          (connected-cone (up (3 + d) g)) (pt Y) bound (pt E.Y)

    abstract
      divide : (e a b : ℕ) → a · e ≡ suc (p · b) → Killed e (π'Gr (2 + j) Y) →
        Divisible p (π'Gr (2 + j) (S X)) → Divisible p (π'Gr (2 + j) B)
      divide e a b law h q x = D.drop e a b law x (T.rec T.squash₁
        (λ { (v , t) → subst D.Has t (D.along (π'∘∙Hom (2 + j) i) q v) })
        (E.kernel _ (homPresℤ· (π'∘∙Hom (2 + j) E.j) x (pos e) ∙ target e h _)))

open Shift 0 public using (S; module At)
