{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableEtaKernel where

-- On the James kernel, a binary-primary observation factors
-- pointwise through the complex Hopf operation on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
open import StemThree.GroupImageBound using (kernel-read)
open import SevenFibreHopf using (module Adj)
open import HopfLiftDesuspension using (lift-over-sphere)
open import MuClassification using (twelve-two)
open import ThreeByThree using (send; Period)
open import StableEtaBound using (read; D; eight; two; Source; Stable)
open import EtaTwoFibre using (post; E; next)
import JamesTest
import JamesColumnFourteen as Column
import NineJamesFour as Four
import DivisibleImage
import ThirdJamesMark
open IsGroupHom

private
  module A = Adj (S₊∙ 2) 12
  module B = Adj (S₊∙ 4) 12
  module Z = GroupStr (snd Stable)
  U = Column.BottomTwelve
  abstract
    binary : (x : fst U) → pos 2 ℤ[ U ]· x ≡ 1π' 12
    binary x = T.rec (S.squash₂ _ _) (λ e →
      Four.Mark.exponent U (fst (fst e) ((1 , tt) , (0 , tt))) (e , refl) x) twelve-two

    onto : isSurjective post
    onto = S.elim (λ _ → isProp→isSet T.squash₁) λ f →
      let (u , e) = lift-over-sphere 10 f in T.∣ S.∣ u ∣₂ , cong S.∣_∣₂ e ∣₁

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module M = Column.On h p
  module F = M.F
  module G = M.G
  H = ThirdJamesMark.L.H h 12
  private
    i = G.A→B 12
    d = G.B→fib 11
    j = F.fib→A 12
    test = compGroupHom (compGroupHom j A.up) read

    abstract
      boundary : isSurjective d
      boundary x = G.Ker-fib→A⊂Im-B→fib 11 x
        (M.injective₁₂ binary _ (G.Im-fib→A⊂Ker-A→B 11 _ T.∣ x , refl ∣₁))

      triangle : (a : π' 13 (S₊∙ 2)) → fst E a ≡ fst A.up (fst j (fst i a))
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 2} 12 u)
          ∙ cong (fst A.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

    module Exact = DivisibleImage.Exact i d (G.Ker-B→fib⊂Im-A→B 11) boundary M.halves₁₂

    abstract
      factor : (x : fst (π'Gr 12 F.fib)) → isInIm D (fst test x)
      factor x = T.rec T.squash₁ (λ { (a , y , e) → T.map (λ { (v , t) → v ,
        cong (fst (compGroupHom E read)) t ∙ cong (fst read) (triangle a) ∙ sym (Z.·IdR _)
        ∙ cong (fst test (fst i a) Z.·_)
          (sym (homPresℤ· test y (pos 8) ∙ eight (fst A.up (fst j y))))
        ∙ sym (pres· (snd test) _ _) ∙ cong (fst test) e }) (onto a) }) (Exact.At.decompose 3 x)

  abstract
    lift-kernel : (x : fst Source) → isInKer H x → isInIm D (fst read x)
    lift-kernel x p = T.rec T.squash₁ (λ { (v , q) → T.map
      (λ { (w , r) → w , r ∙ cong (fst read) (cong (fst A.up) q ∙ Iso.sec (fst A.adj) x) })
      (factor v) }) (F.Ker-A→B⊂Im-fib→A 12 (fst A.down x)
        (isoFunInjective (fst B.adj) _ _ (p ∙ sym (pres1 (snd B.up)))))

    bound : ImageBound 2 (kernel-read read H)
    bound = image-via (kernel-read read H) (fst D) (λ { (x , p) → lift-kernel x p }) two
