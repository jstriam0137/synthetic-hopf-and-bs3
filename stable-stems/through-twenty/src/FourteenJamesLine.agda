{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenJamesLine where

-- The four classes on S² all lift to the James boundary image.
-- This leaves one binary coordinate in π₁₇(S⁵), detected by ε₃ν₁₁².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; secEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Unit
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThirdJamesMark using (module L)
open import StemSeven.Cyclic120 using (module Chart)
open import ThirteenLow using (fifteen-two)
open import ThreeByThree using (send; Period)
open import FourteenEpsilonAxis using (x; y; G; A; test; nonzero; james)
open import UnstableClient using (eleven-five)
import JamesTest
import JamesConnectivity
import NineJamesDetection as Detection
import TwelfthJamesColumn
import TwelfthSixChart as Six
import ThirteenFirstSuspension as First
import BoundaryLine
open IsGroupHom
open S using (∣_∣₂)

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  private module J = TwelfthJamesColumn.On h p using (module F; module G; acyclic)
  module F = J.F
  module D = J.G
  module V = Detection.For D.fib (JamesConnectivity.On.connected-four h p) using (halves)
  module M = L.Source 14 using (adj; up)
  module B = L.Target 15

  K = π'Gr 14 (S₊∙ 2)
  W = π'Gr 14 F.fib
  H = L.H h 15
  d = compGroupHom B.down (F.B→fib 14)
  i = D.A→B 14
  r = D.fib→A 14

  abstract
    halves : (z : π' 15 D.fib) → T.∥ Σ[ u ∈ π' 15 D.fib ] pos 2 ℤ[ π'Gr 14 D.fib ]· u ≡ z ∥₁
    halves = V.halves 12 J.acyclic
    exact : (v : fst G) → isInKer d (fst H v)
    exact v = F.Im-A→B⊂Ker-B→fib 14 _
      T.∣ fst (L.Source.down 15) v , sym (Iso.ret (fst B.adj) _) ∣₁

  private
    module X = GroupStr (snd K)
    module Y = GroupStr (snd A)
    e = fst fifteen-two
    t : Iso (Fin 4) (fst K)
    t = compIso (invIso (Iso-Fin×Fin-Fin· {2} {2})) (equivToIso e)
    line : Fin 4 → fst W
    line a = fst i (Iso.fun t a)

    abstract
      second : (v : fst K) → Period 2 K v
      second v = cong (pos 2 ℤ[ K ]·_) (sym (secEq e v))
        ∙ sym (homPresℤ· (Cubical.Algebra.Group.MorphismProperties.GroupEquiv→GroupHom fifteen-two)
          (invEq e v) (pos 2))
        ∙ cong (fst e) (both (invEq e v)) ∙ pres1 (snd fifteen-two)
        where
        open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
        open import Cubical.Data.Sigma using (≡-×)
        open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
        open import ChosenCharts using (C) renaming (K to Klein)
        both : (a : fst Klein) → Period 2 Klein a
        both (a , b) = ≡-× (Chart.period 1 (ℤGroup/ 2) idGroupEquiv a)
          (Chart.period 1 (ℤGroup/ 2) idGroupEquiv b)

      inject : isMono i
      inject = isInjective→isMono i λ v q →
        T.rec (X.is-set _ _) (λ { (z , a) → T.rec (X.is-set _ _) (λ { (u , b) →
          sym a ∙ cong (fst r) (sym b) ∙ homPresℤ· r u (pos 2) ∙ second _ }) (halves z) })
          (D.Ker-A→B⊂Im-fib→A 14 v q)

      distinct : {a b : Fin 4} → line a ≡ line b → a ≡ b
      distinct {a} {b} q = isoFunInjective t a b (inject {Iso.fun t a} {Iso.fun t b} q)

      triangle : (a : fst K) → fst First.E a ≡ fst M.up (fst (F.fib→A 14) (fst i a))
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong ∣_∣₂ (bot□ {A = S₊∙ 2} 14 u)
          ∙ cong (fst M.up) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      incoming : (a : Fin 4) → isInIm d (line a)
      incoming a = T.map (λ { (u , w) → fst B.up u , cong (fst (F.B→fib 14))
        (Iso.ret (fst B.adj) u) ∙ w }) (F.Ker-fib→A⊂Im-B→fib 14 (line a)
          (isoFunInjective (fst M.adj) _ _
            (sym (triangle (Iso.fun t a)) ∙ First.zero _ ∙ sym (pres1 (snd M.up)))))

      twice : y Y.· y ≡ Y.1g
      twice = cong (y Y.·_) (sym (Y.·IdR y))
        ∙ send {n = 2} test (fst (fst eleven-five) (1 , Cubical.Data.Unit.tt)) (Chart.period 1 _ eleven-five (fst (fst eleven-five) (1 , Cubical.Data.Unit.tt)))

      killed : isInKer d y
      killed = cong (fst d) (sym (james h p)) ∙ exact x

    module C = BoundaryLine.At {n = 4} d Six.eight line distinct incoming y killed twice nonzero
      using (cases)

  abstract
    cases : (v : fst G) → T.∥ (fst H v ≡ 1π' 17) ⊎ (fst H v ≡ y) ∥₁
    cases v = C.cases (fst H v) (exact v)

    trivial : (w : π' 15 D.fib) → isInKer r w
    trivial w = inject {fst r w} {1π' 15} (D.Im-fib→A⊂Ker-A→B 14 _ T.∣ w , refl ∣₁ ∙ sym (pres1 (snd i)))
