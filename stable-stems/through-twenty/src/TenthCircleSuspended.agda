{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TenthCircleSuspended where

-- The two last cells of the circle filtration form M(19,10).
-- After five suspensions the previous filtration is controlled
-- modulo five by M(14,5), and the quotient by its first stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv; idEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; move-exp)
open import StemSeven.PairCollapse using (inc; collapse; pair)
open import RelativeMultiple using (Divisible; Killed)
open import MooreSuspendedComparison using (raise; shift)
open import TenIncidence using (Model)
import EnhancedDegrees
import ScalarDivision
import DivisibleComparison
import FourteenThirdCircle as Circle
import FibreConeExcision
import FifthMooreGaps as M
import MooreIncidence
import LongMoorePairs
import NineIncidence as Nine

S : Type₀ → Pointed₀
S A = Susp∙ (Susp^' 4 A)

private
  module Below (s : Nine.Model) where
    module J = Circle.On s using (module A₅; module A₉; module B₅; module Five)
    open J.Five using (X; U; f; comparison; small; conn)
    V = S (typ X)
    W = S (typ U)

    abstract
      divide : Divisible 5 (π'Gr 24 W)
      divide x = T.rec T.squash₁ (λ { (q , a) →
        DivisibleComparison.From.target 20 5 {A = M.Five.Y} {X = V} {B = W}
          M.connected (isConnectedSubtr 4 5 (c-up 5 4 J.A₅.next))
          (isConnectedSubtr 3 6 (c-up 5 4 J.A₉.next))
          q a (up 5 f , refl) (isConnectedFunSubtr 4 5 _ (cf-up 5 4 f conn))
          (raise 5 5 (pt X) f comparison) M.twenty-four M.twenty-five x })
        (shift 5 7 4 5 (pt X) (J.B₅.retain 5 small))

module On (s : Model) where
  open Model s
  open Nine.Model previous using (a₁₈)
  private module A = Below previous
  f = inc a₁₉ ∘ inc a₁₈
  g = collapse ∘ a₁₉
  Y = P.cofib∙ (up 5 g)
  B = S (P.cofib a₁₉)
  i : A.W →∙ B
  i = up 5 f , refl

  private
    module V = MooreIncidence.Pair 22 (up 4 g) using (module First)
    module D = ScalarDivision.At (π'Gr 24 B) (π'-comm 23 {A = B}) 5 using (Has; along; drop)
    abstract
      connected : isConnectedFun 19 f
      connected = isConnectedComp _ _ 19
        (inrConnected 19 (λ _ → tt) a₁₉ (isConnected→isConnectedFun 19
          (isConnectedSubtr 19 1 (sphereConnected 19))))
        (inrConnected 19 (λ _ → tt) a₁₈ (isConnected→isConnectedFun 19 (sphereConnected 18)))

      upper : Killed 2 (π'Gr 24 Y)
      upper x = T.rec (ST.squash₂ _ _) (λ { (p , t) →
        V.First.first (22 , refl) (22 , refl) 9
          (EnhancedDegrees.suspend-degree 5 18 10 (g , p) t) (EnhancedDegrees.first 21) x }) pointed

    module E = FibreConeExcision.Attachment 24 8 18 refl (c-up 5 4 A.J.A₉.next) i
      (isConnectedFunSubtr 19 5 _ (cf-up 5 19 f connected)) using (Y; j; kernel)

    abstract
      target : Killed 2 (π'Gr 24 E.Y)
      target = move-exp 24 2 (compEquiv (quotient 5 f (pair a₁₈ a₁₉)) (invEquiv (quotient 5 g (idEquiv _))))
        (isConnectedSubtr 2 3 (LongMoorePairs.bottom 19 (up 5 g))) (pt Y) upper (pt E.Y)

  abstract
    divide : Divisible 5 (π'Gr 24 B)
    divide x = D.drop 2 3 1 refl x (T.rec T.squash₁
      (λ { (v , t) → subst D.Has t (D.along (π'∘∙Hom 24 i) A.divide v) })
      (E.kernel _ (homPresℤ· (π'∘∙Hom 24 E.j) x (pos 2) ∙ target _)))
