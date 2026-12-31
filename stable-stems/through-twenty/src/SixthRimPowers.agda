{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthRimPowers where

-- The cofiber of S⁵ → ΩJ₂(S⁶) has exponent dividing four in
-- degrees 13 and 14. After suspending twelve times this bounds the
-- quotient of the relative James fibre by its S¹¹ rim.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides)
open import CofibrePowers using (Power; based; along; onto; module Cut)
open import SixthRimBase using (module M; W; d; C; connected; high; module Q; module L)
open import ThreeByThree using (send; Period)
import AdditiveAdjunction
import SixthRimGap as Gap
import PeriodCharts
import DesuspendPowers as B
import JamesRimQuotient

F = M.Q.fib
V = π'Gr 23 F
private module R = JamesRimQuotient.At 4

private
  module J = AdditiveAdjunction.On.At M.stage using (adj)
  module Cone (n : ℕ) (u : suc (2 + n) + 2 ≤ 18) where
    Z = π'Gr (suc n) C
    f = Q.A→B (suc n)
    g = Q.B→fib n

    abstract
      loops : Killed 2 (π'Gr (3 + n) (S₊∙ 7)) → Killed 2 (π'Gr (suc n) W)
      loops a = PeriodCharts.along 2 (GroupIso→GroupEquiv (J.adj (suc n)))
        (PeriodCharts.along 2 (invGroupEquiv (M.InDegree.equiv (2 + n) u)) a)

      bound : Killed 2 (π'Gr (3 + n) (S₊∙ 7)) →
        ((x : fst (π'Gr n Q.fib)) → isInKer (Q.fib→A n) x → Period 2 (π'Gr n Q.fib) x) →
        Killed 4 Z
      bound a b x = multiply Z x 2 2 ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
        cong (pos 2 ℤ[ Z ]·_) (sym t) ∙ send {n = 2} f v (loops a v) })
        (Q.Ker-B→fib⊂Im-A→B n _ (homPresℤ· g x (pos 2)
          ∙ b _ (Q.Im-B→fib⊂Ker-fib→A n _ T.∣ x , refl ∣₁)))

  Y = Susp∙ (Susp^' 11 (typ W))
  f : S₊∙ 17 →∙ Y
  f = up 12 (fst d) , refl
  abstract
    raised : isConnectedFun 22 (fst f)
    raised = cf-up 12 10 _ connected

    cy : isConnected 2 (typ Y)
    cy = isConnectedSubtr 2 10 (c-up 12 0 (isConnectedZero (typ W)))

  module D = Cut 24 17 9 refl f (sphereConnected 17) (isConnectedFunSubtr 10 12 _ raised) using (power)
  module E = Cut 25 17 10 refl f (sphereConnected 17) (isConnectedFunSubtr 11 11 _ raised) using (power)
  module H = Cut 23 11 14 refl M.rim (sphereConnected 11)
    (isConnectedFunSubtr 15 1 _ M.rim-connected) using (lift)
  module K = Cut 24 11 15 refl M.rim (sphereConnected 11) M.rim-connected using (power)

  abstract
    relative : Killed 4 (π'Gr 12 C) → Killed 2 (π'Gr 24 (S₊∙ 17)) → Power 23 8 (typ R.Q)
    relative c t = B.down 1 15 23 8 R.connected (6 , refl)
      (along 24 8 R.quotient (based 24 8 {X = Y} cy
        (D.power 2 4 (based 24 2 {X = S₊∙ 17} (isConnectedSubtr 2 16 (sphereConnected 17)) t)
          (along 24 4 (quotient 12 (fst d) (idEquiv _))
            (B.raise 12 9 12 4 {X = C} high (5 , refl)
              (based 12 4 {X = C} (isConnectedSubtr 2 9 high) c))))))

    next : Killed 4 (π'Gr 13 C) → Killed 2 (π'Gr 25 (S₊∙ 17)) → Power 24 8 (typ R.Q)
    next c t = B.down 1 15 24 8 R.connected (5 , refl)
      (along 25 8 R.quotient (based 25 8 {X = Y} cy
        (E.power 2 4 (based 25 2 {X = S₊∙ 17} (isConnectedSubtr 2 16 (sphereConnected 17)) t)
          (along 25 4 (quotient 12 (fst d) (idEquiv _))
            (B.raise 12 9 13 4 {X = C} high (4 , refl)
              (based 13 4 {X = C} (isConnectedSubtr 2 9 high) c))))))

abstract
  twenty-four : Killed 2 (π'Gr 14 (S₊∙ 7)) → Killed 30 (π'Gr 11 (S₊∙ 5)) →
    Divides 15 Gap.E² → Killed 2 (π'Gr 24 (S₊∙ 17)) →
    (x : fst V) → isInIm (π'∘∙Hom 23 M.rim) (pos 8 ℤ[ V ]· x)
  twenty-four a b u t = H.lift 8 (relative (Cone.bound 11 (2 , refl) a (Gap.kernel b u)) t)

  twenty-five : Killed 2 (π'Gr 15 (S₊∙ 7)) → Killed 2 (π'Gr 12 (S₊∙ 5)) →
    Killed 2 (π'Gr 25 (S₊∙ 17)) → Killed 16 (π'Gr 24 (S₊∙ 11)) → Killed 128 (π'Gr 24 F)
  twenty-five a b t l = K.power 16 8
    (based 24 16 {X = S₊∙ 11} (isConnectedSubtr 2 10 (sphereConnected 11)) l)
    (next (Cone.bound 12 (1 , refl) a (λ x _ → onto (π'∘∙Hom 12 L.cogap) 2 b
      (post-surjective 12 L.cogap (L.Connectivity.cogap-connected 5 9 (sphereConnected 5) connected)) x)) t)
