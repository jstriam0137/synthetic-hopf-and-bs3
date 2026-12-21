{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenJamesTorsionTest where

-- The fibre of the comparison S² → fib(H₂) has no 2-torsion in
-- degree 14. A lift of an involution has order dividing four since
-- the ambiguity comes from π₁₇(S⁵). Thus all the involutions in the
-- James kernel desuspend, and this suspension vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThirdJamesMark using (module L)
open import ThreeByThree using (send; Period)
open import JamesMuAxis using (G)
open import ThirteenFirstSuspension using (E; zero)
import JamesTest
import EtaAdjointBoundary
import TwelfthJamesColumn
import TwelfthFiveChart
open IsGroupHom

private
  B = π'Gr 16 (S₊∙ 5)
  C = ℤGroup/ 2
  bit : (x : fst C) → Period 2 C x
  bit = ℤ/2-elim {A = Period 2 C} refl refl
  abstract
    two : (x : fst B) → Period 2 B x
    two x = T.rec (S.squash₂ _ _) (λ e →
      let u = invEq (fst e) x in
      cong (pos 2 ℤ[ B ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) TwelfthFiveChart.five

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module M = TwelfthJamesColumn.On h p
  module F = M.F
  module D = M.G
  H = L.H h 14
  private
    module A = L.Source 14
    module U = L.Target 14
    module Boundary = EtaAdjointBoundary.On {X = S₊∙ 5} h
    X = π'Gr 14 F.fib
    W = π'Gr 13 D.fib
    R = π'Gr 14 (Ω (S₊∙ 3))
    j = F.fib→A 14
    i = D.A→B 14
    d = D.B→fib 13

    abstract
      triangle : (a : π' 15 (S₊∙ 2)) → fst E a ≡ fst A.up (fst j (fst i a))
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 2} 14 u)
          ∙ cong (fst A.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      kernel : (v : fst X) → isInKer j v → Period 2 X v
      kernel v q = T.rec (S.squash₂ _ _) (λ { (z , r) →
        cong (pos 2 ℤ[ X ]·_) (sym r) ∙ send {n = 2} (Boundary.δ 14) z (two z) })
        (Boundary.exact 14 v q)

      factor : (v : fst X) → Period 2 R (fst j v) → isInIm i v
      factor v q = D.Ker-B→fib⊂Im-A→B 13 v (M.Cancellation.cancel _
        (sym (homPresℤ· d v (pos 2)) ∙ M.Cancellation.cancel _
          (send {n = 2} d (pos 2 ℤ[ X ]· v) (kernel (pos 2 ℤ[ X ]· v) (homPresℤ· j v (pos 2) ∙ q)))))

  abstract
    detect : (x : fst G) → Period 2 G x → isInKer H x → x ≡ 1π' 16
    detect x t q = T.rec (S.squash₂ _ _) (λ { (v , e) → T.rec (S.squash₂ _ _) (λ { (a , r) →
      sym (cong (fst A.up) (cong (fst j) r ∙ e) ∙ Iso.sec (fst A.adj) x)
        ∙ sym (triangle a) ∙ zero a })
      (factor v (cong (pos 2 ℤ[ R ]·_) e ∙ send {n = 2} A.down x t)) })
      (F.Ker-A→B⊂Im-fib→A 14 (fst A.down x)
        (isoFunInjective (fst U.adj) _ _ (q ∙ sym (pres1 (snd U.up)))))
