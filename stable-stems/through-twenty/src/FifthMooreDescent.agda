{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthMooreDescent where

-- The Moore reading annihilates the ambiguity in the James lift.
-- Thus it detects nonzero realizations, including after scaling by
-- any integer prime to three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open IsGroupHom
open import Cubical.HITs.Susp using (north)
open import StemSeven.JamesReading using (module M)
open import StemSeven.TorsionTransfer using (Inverse)
open import PrimaryHeight using (cancel)
open import RelativeMultiple using (Killed)
open import IteratedReadout using (module J; up; up³; inject³)
open import FifthRimMoore using (Y; Z; F; b; compose; p; module Via)
open import RimRetraction using (fold)
open import MooreThirteen renaming (M to Moore; Z to Top) using ()
open import CubicJamesDescent using (module Degree)
import StemSeven.EtaPre as Pre
import FifthCubicBridge
import EtaAdjointBoundary

module D = Degree 18
G = π'Gr 20 Z
W = π'Gr 20 Y
H = π'Gr 22 (S₊∙ 5)
r = compGroupHom (up M.stage 20) D.V.realize

abstract
  period : Killed 3 Top → Killed 3 G
  period t x = inject³ Moore 20 _ (homPresℤ· (up³ Moore 20) x (pos 3) ∙ t _)

  projection : (x : π' 10 Y) → isInKer p (fst (π'∘∙Hom 9 b) x)
  projection = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂ (constantPointed≡ _ refl)

module At (base : fold north ≡ north) (c : Via.Criterion base) where
  module A = Via base
  module B = A.AtZero c
  test = A.At.w 19
  down = GroupIso→GroupHom (J.adj M.stage 20)
  f = compGroupHom down test

  abstract
    bottom : (x : π' 10 Y) → isInKer (A.At.w 8) x
    bottom x = compose 9 A.test b x ∙ B.vanishes _ (projection x)

    products : (z : D.Z₀) (x : π' 11 M.stage) →
      isInKer f (fst (Pre.With.At.by z M.stage) x)
    products z x = cong (fst test) (EtaAdjointBoundary.With.down z M.stage x)
      ∙ move (Iso.fun (fst (J.adj M.stage 9)) x)
      where
      move : (u : π' 10 Y) → isInKer test (S.map (_∘∙ z) u)
      move = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong ∣_∣₂ (sym (∘∙-assoc A.detect g z)) ∙ cong (S.map (_∘∙ z)) (bottom ∣ g ∣₂)
          ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

  module Given (onto : isSurjective D.E) (size : Killed 504 D.K) (three : Killed 3 Top) where
    private
      module L = D.By 0 refl onto 56 9 (StemSeven.TorsionTransfer.inverse 3 56 2 37 refl)
        FifthCubicBridge.On.By.divide-nine size f (λ _ → period three _) products

    abstract
      descends : (x : fst W) → isInKer r x → isInKer test x
      descends x t = cong (fst test) (sym (Iso.sec (fst (J.adj M.stage 20)) x))
        ∙ L.descend (fst (up M.stage 20) x) t

      reflects : (k : ℕ) → Inverse 3 k → (x : fst W) → Period k H (fst r x) → isInKer test x
      reflects k unit x t = cancel {G} 3 k unit _ (period three _)
        (sym (homPresℤ· test x (pos k))
          ∙ descends _ (homPresℤ· r x (pos k) ∙ t))
