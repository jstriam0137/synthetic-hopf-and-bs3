{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthWhiteheadNonzero where

-- The stable binary Hopf coordinate of ν₄η₇μ₈ is nonzero.
-- It annihilates both types of James boundary. In particular
-- the marked fifth-sphere element survives suspension from S⁴.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (snotz; ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π'; π'Gr)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import StemSeven.FourthStem using (q)
open import StableStems.Vanishing using (fourth-stem)
open import SuspensionComposition using (raise; module Post)
open import ThreeByThree using (send; Period)
open import ThirteenFive using (A)
open import SeventhDetection using (B; lifted; two)
open import JamesMuPoint using (m)
open import JamesMuInput using (choice)
open import MuClassification using (K; module Charts)
open import NineGeometricKernel using (b)

open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StableStems.Range using (module Stem)
open import FifthHopfDetector using (read; high; doubles; square)
open import FifthKernelMark using (a)
open import TenthSuspensions using () renaming (A to Ten)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.FourthStem using (chart)
open import LowProducts using (ν)
import MarkedNullHopf
import TenthChoices
import TenthMarks
import TenthDetection
import OddTenth
import FifthBoundaryTest
import FiveJames
import RimSeventeen as R
import UnstableQuaternion as Split
import StemSeven.EtaPre as Pre
import Cubical.Data.Empty as Empty
open IsGroupHom
open S using (∣_∣₂)

private
  module X = GroupStr (snd (Ten 12))
  module V = Split.Given q chart 12
  module C = Chart 239 (Stem.G 7 3) (seventh-stem 3)
  pre = Pre.With.At.by (ν 13) (S₊∙ 12)
  low = Pre.With.At.by (ν 8) (S₊∙ 4)
  mid = Pre.With.At.by (ν 8) (S₊∙ 7)
  σ = suspMapπ'Hom {A = S₊∙ 3} 12
  track = compGroupHom R.top OddTenth.stable
  probe = compGroupHom low track

  abstract
    stable-zero : (x : fst (Stem.G 7 3)) → isInKer pre x
    stable-zero x = let k = pos (fst (invEq (fst (seventh-stem 3)) x)) in
      cong (fst pre) (sym (C.generates x)) ∙ homPresℤ· pre C.generator k
        ∙ cong (k ℤ[ Ten 12 ]·_) (cong (fst pre) (seventh-stem-at-one 3)
          ∙ MarkedNullHopf.full) ∙ rUnitℤ· (Ten 12) k

    upper : (x : fst V.B) → isInKer probe (fst V.post x)
    upper x = cong (fst track) (sym (Pre.With.commute (ν 8) q x))
      ∙ cong (fst OddTenth.stable) (high (fst mid x)) ∙ zero x
      where
      zero : (x : fst V.B) → isInKer OddTenth.stable (fst mid x)
      zero = S.elim (λ _ → S.isSetPathImplicit) λ g →
        Post.natural 16 13 6 g 5 ∣ ν 9 ∣₂ ∙ stable-zero ∣ raise 13 6 5 g ∣₂

    tail : (y : π' 13 (S₊∙ 3)) → isInKer probe (fst σ y)
    tail = S.elim (λ _ → S.isSetPathImplicit) λ g →
      cong (fst track) (sym (cong ∣_∣₂ (suspend-composite-at 12 15 g (ν 8))))
        ∙ cong (fst OddTenth.stable) (cong fst (R.tail ∣ g ∘∙ ν 8 ∣₂))
        ∙ pres1 (snd OddTenth.stable)

    product : (x : π' 14 (S₊∙ 4)) → isInKer read (fst low x)
    product x = let e = fst V.splitting
                    t = invEq e x
                    l = fst V.post (fst t)
                    r = fst σ (snd t)
      in cong (pos 3 ℤ[ Ten 12 ]·_)
        (cong (fst probe) (sym (secEq e x) ∙ V.formula (fst t) (snd t))
          ∙ pres· (snd probe) l r ∙ cong₂ X._·_ (upper (fst t)) (tail (snd t)) ∙ X.·IdR _)
        ∙ rUnitℤ· (Ten 12) (pos 3)

  u v : fst K
  u = (1 , tt) , (0 , tt)
  v = (0 , tt) , (1 , tt)
  source = Charts.twelve-three choice
  e = fst source

  abstract
    live : ¬ (m ≡ 1π' 12)
    live p = snotz (cong (λ w → fst (snd w))
      (sym (retEq e v) ∙ cong (invEq e) (p ∙ sym (pres1 (snd source))) ∙ retEq e ((0 , tt) , (0 , tt))))

    other : ¬ (m ≡ b)
    other p = snotz (cong (λ w → fst (snd w))
      (sym (retEq e v) ∙ cong (invEq e) (p ∙ sym (Charts.mark choice)) ∙ retEq e u))

  module U = TenthChoices.AtSeven.With m live other

  module Test = FifthBoundaryTest.Test read doubles square product
  z = fst R.A.post (fst lifted m)

  abstract
    detected : fst read z ≡ TenthMarks.μη
    detected = cong (pos 3 ℤ[ Ten 12 ]·_) (cong (fst OddTenth.stable) (high (fst lifted m))
      ∙ U.stable) ∙ cong (TenthMarks.μη X.·_) TenthMarks.two ∙ X.·IdR _

abstract
  nonzero : ¬ (a ≡ 1π' 18)
  nonzero e = T.rec Empty.isProp⊥ (λ { (h , p) →
    TenthDetection.mu-eta (sym detected ∙ Test.On.kills h p z e) }) FiveJames.extension
