{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthJamesLive where

-- The involution in π₁₆(S⁹) dies under the boundary. The fibre
-- sequence then forces a nonzero James invariant on π₁₆(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Properties using (pre∘∙equiv)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; compIso; isoFunInjective)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (quaternionic)
open import SevenFibreHopf using (module Adj)
open import SuspensionComposition using (iterate)
open import FiveFibre using (James; Agreement)
open import ThreeByThree using (send; Period)
open import BinaryJamesFour using (E; H; source)
import BinaryJamesFour
import AdditiveAdjunction as A
import EtaOddLift
open import Cubical.Algebra.Group.Base using (GroupStr)
import ElevenFive
import ElevenStability
import KleinKernel
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import EtaTop
import NineWhitehead
import PrimaryEpsilon
import BinaryExponent
import QuaternionicImage
import ThirdDoubleSuspension
import OddFourthReduction
open OddFourthReduction.Coordinates using (module V; module C)
open IsGroupHom

private
  X = S₊∙ 9
  G = π'Gr 13 (S₊∙ 4)
  Y = π'Gr 15 X
  Z = π'Gr 14 (Ω (S₊∙ 5))
  q = quaternionic 12
  b = pos 120 ℤ[ Y ]· V.generator
  module L = Adj (S₊∙ 4) 14
  module R = Adj (S₊∙ 8) 14

  abstract
    exponent : (x : fst G) → Period 120 G x
    exponent x = let t = invEq (fst q) x in
      cong (pos 120 ℤ[ G ]·_) (sym (secEq (fst q) x))
      ∙ send {n = 120} (GroupEquiv→GroupHom q) t (≡-× (C.period (fst t))
        (multiply QuaternionicImage.D (snd t) 10 12
          ∙ cong (pos 10 ℤ[ QuaternionicImage.D ]·_) (ThirdDoubleSuspension.twelve (snd t))
          ∙ rUnitℤ· QuaternionicImage.D (pos 10)))

    two : Period 2 Y b
    two = sym (multiply Y V.generator 2 120) ∙ V.period _

module On (h : James) (p : Agreement h) where
  private
    module J = BinaryJamesFour.On h p
    module O = EtaOddLift.On h p
    module F = FiberSequence h
    module D = π'LES F.inclusion
    module M = J.M
    module N = J.F
    e = invEquiv∙ F.fiber-loop-equiv
    a = A.On.At.adj X 14
    c = A.On.At.adj (Ω X) 13
    stage = compGroupHom (GroupIso→GroupHom a)
      (compGroupHom (GroupIso→GroupHom c) (π'∘∙Hom 13 (≃∙map e)))
    i = compIso (fst a) (compIso (fst c)
      (S.setTruncIso (pre∘∙equiv {A = S₊∙ 14} e)))

    abstract
      dies : isInKer O.d b
      dies = T.rec (S.squash₂ _ _) (λ { (v , t) →
        sym (snd (inverse 2 15 1 7 refl) O.K (fst O.d b) (send {n = 2} O.d b two))
        ∙ cong (pos 1 ℤ[ O.K ]·_) (cong (pos 15 ℤ[ O.K ]·_) (homPresℤ· O.d V.generator (pos 120))
          ∙ BinaryExponent.commute O.K 15 120 (fst O.d V.generator)
          ∙ cong (pos 120 ℤ[ O.K ]·_) (sym t) ∙ send {n = 120} O.i v (exponent v))
        ∙ rUnitℤ· O.K (pos 1) }) O.lift₁₅

      detects : (z : fst Z) → fst (D.B→fib 13) z ≡ fst stage b → ¬ isInKer (N.A→B 14) z
      detects z t k = snotz (V.detect 120 (isoFunInjective i b (1π' 16)
        (sym t ∙ D.Im-A→B⊂Ker-B→fib 13 z (N.Ker-A→B⊂Im-fib→A 14 z k)
          ∙ sym (pres1 (snd stage)))))

      triangle : (a : fst (π'Gr 14 (S₊∙ 4))) → fst E a ≡ fst L.up (fst M.project (fst M.include a))
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 14 u)
          ∙ cong (fst L.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      odd : (z : fst Z) → fst (D.B→fib 13) z ≡ fst stage b →
        fst (D.B→fib 13) (pos 63 ℤ[ Z ]· z) ≡ fst stage b
      odd z t = homPresℤ· (D.B→fib 13) z (pos 63)
        ∙ cong (pos 63 ℤ[ π'Gr 13 D.fib ]·_) t
        ∙ sym (GroupStr.·IdR (snd (π'Gr 13 D.fib)) _)
        ∙ snd (inverse 2 63 1 31 refl) (π'Gr 13 D.fib) (fst stage b) (send {n = 2} stage b two)

  abstract
    live : T.∥ Σ[ x ∈ fst source ] ¬ isInKer (H h) (pos 63 ℤ[ source ]· x) ∥₁
    live = T.map (λ { (z , t) → fst L.up z , λ k → detects _ (odd z t) (isoFunInjective (fst R.adj) _ _
        (cong (λ u → fst R.up (fst (N.A→B 14) u)) (sym
          (homPresℤ· L.down (fst L.up z) (pos 63)
            ∙ cong (pos 63 ℤ[ Z ]·_) (Iso.ret (fst L.adj) z)))
          ∙ k ∙ sym (pres1 (snd R.up)))) })
      (D.Ker-fib→A⊂Im-B→fib 13 (fst stage b) dies)

    kills : (x : fst (π'Gr 14 (S₊∙ 4))) → isInKer (H h) (fst E x)
    kills x = cong (fst (H h)) (triangle x)
      ∙ cong (λ u → fst R.up (fst (N.A→B 14) u)) (Iso.ret (fst L.adj) _)
      ∙ cong (fst R.up) (N.Im-fib→A⊂Ker-A→B 14 _ T.∣ fst M.include x , refl ∣₁)
      ∙ pres1 (snd R.up)

    first : isInKer (H h) ElevenFive.first-class
    first = kills (fst EtaTop.post NineWhitehead.bottom)

    second : isInKer (H h) ElevenFive.second-class
    second = kills (fst EtaTop.post (fst (iterate 13 5 1) PrimaryEpsilon.ε₆))

  private
    module U = GroupStr (snd source)
    module W = GroupStr (snd ElevenStability.Stable)
    module P = GroupStr (snd Y)
    f = ElevenStability.stabilize
    chart = fst ElevenFive.kernel

    abstract
      vanishes : (x : fst source) → isInKer f x → isInKer (H h) x
      vanishes x q = cong (fst (H h)) (sym (cong fst (secEq chart (x , q))))
        ∙ pair (invEq chart (x , q))
        where
        pair : (a : fst KleinKernel.Klein) → isInKer (H h) (fst (fst chart a))
        pair (i , j) = pres· (snd (H h)) (pos (fst i) ℤ[ source ]· ElevenFive.first-class)
          (pos (fst j) ℤ[ source ]· ElevenFive.second-class)
          ∙ cong₂ P._·_
            (homPresℤ· (H h) ElevenFive.first-class (pos (fst i))
              ∙ cong (pos (fst i) ℤ[ Y ]·_) first ∙ rUnitℤ· Y _)
            (homPresℤ· (H h) ElevenFive.second-class (pos (fst j))
              ∙ cong (pos (fst j) ℤ[ Y ]·_) second ∙ rUnitℤ· Y _)
          ∙ P.·IdR _

  abstract
    same : (x y : fst source) → fst f x ≡ fst f y → fst (H h) x ≡ fst (H h) y
    same x y q = GroupTheory.·CancelR Y (P.inv (fst (H h) y))
      (cong (fst (H h) x P.·_) (sym (presinv (snd (H h)) y))
        ∙ sym (pres· (snd (H h)) x (U.inv y))
        ∙ vanishes (x U.· U.inv y) (pres· (snd f) x (U.inv y)
          ∙ cong₂ W._·_ q (presinv (snd f) y) ∙ W.·InvR _)
        ∙ sym (P.·InvR _))
