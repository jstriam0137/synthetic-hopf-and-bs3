{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthRimNext where

-- In degree 22 the relative axis covers after multiplication by 8.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import RelativeMultiple using (Killed)
open import CofibrePowers using (Power; based; along; onto; module Cut)
open import SixthRimBase using (module M; W; d; C; connected; high; module Q; module L)
import DesuspendPowers as B
import JamesRimQuotient

F = M.Q.fib
V = π'Gr 21 F
module R = JamesRimQuotient.At 4 using (Q; connected; quotient)

open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv; invGroupIso; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PeriodCharts using () renaming (along to push)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open IsGroupHom

private
  A = π'Gr 10 C
  abstract
    loops : Killed 2 (π'Gr 12 (S₊∙ 7)) → Killed 2 (π'Gr 10 W)
    loops p = push 2 (GroupIso→GroupEquiv (invGroupIso (π'Gr≅πGr 10 W)))
      (push 2 (GroupIso→GroupEquiv (invGroupIso (GrIso-πΩ-π {A = M.stage} 10)))
      (push 2 (GroupIso→GroupEquiv (π'Gr≅πGr 11 M.stage))
      (push 2 (invGroupEquiv (M.InDegree.equiv 11 (4 , refl))) p)))

    bottom : Killed 2 (π'Gr 12 (S₊∙ 7)) → Killed 2 (π'Gr 9 (S₊∙ 5)) → Killed 4 A
    bottom p e x = multiply A x 2 2 ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
      cong (pos 2 ℤ[ A ]·_) (sym t) ∙ sym (homPresℤ· (Q.A→B 10) v (pos 2))
      ∙ cong (fst (Q.A→B 10)) (loops p v) ∙ pres1 (snd (Q.A→B 10)) })
      (Q.Ker-B→fib⊂Im-A→B 9 _ (homPresℤ· (Q.B→fib 9) x (pos 2)
        ∙ onto (π'∘∙Hom 9 L.cogap) 2 e (post-surjective 9 L.cogap
          (isConnectedFunSubtr 11 3 _ (L.Connectivity.cogap-connected 5 9 (sphereConnected 5) connected))) _))

  Y = Susp∙ (Susp^' 11 (typ W))
  f : S₊∙ 17 →∙ Y
  f = up 12 (fst d) , refl
  abstract
    raised : isConnectedFun 22 (fst f)
    raised = cf-up 12 10 _ connected

    cy : isConnected 2 (typ Y)
    cy = isConnectedSubtr 2 10 (c-up 12 0 (isConnectedZero (typ W)))

  module D = Cut 22 17 7 refl f (sphereConnected 17) (isConnectedFunSubtr 8 14 _ raised)
    using (module E; power)
  module H = Cut 21 11 12 refl M.rim (sphereConnected 11)
    (isConnectedFunSubtr 13 3 _ M.rim-connected) using (lift)

  abstract
    relative : Killed 4 A → Power 22 4 (typ D.E.Y)
    relative p = along 22 4 (quotient 12 (fst d) (idEquiv _))
      (B.raise 12 9 10 4 {X = C} high (7 , refl)
        (based 10 4 {X = C} (isConnectedSubtr 2 9 high) p))

    top : Killed 2 (π'Gr 22 (S₊∙ 17)) → Killed 4 A → Power 21 8 (typ R.Q)
    top c p = B.down 1 15 21 8 R.connected (8 , refl)
      (along 22 8 R.quotient (based 22 8 {X = Y} cy
        (D.power 2 4 (based 22 2 {X = S₊∙ 17} (isConnectedSubtr 2 16 (sphereConnected 17)) c)
          (relative p))))

abstract
  twenty-two : Killed 2 (π'Gr 22 (S₊∙ 17)) → Killed 2 (π'Gr 12 (S₊∙ 7)) →
    Killed 2 (π'Gr 9 (S₊∙ 5)) → (x : fst V) → isInIm (π'∘∙Hom 21 M.rim) (pos 8 ℤ[ V ]· x)
  twenty-two c z t = H.lift 8 (top c (bottom z t))
