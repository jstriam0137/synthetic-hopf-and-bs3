{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineWhitehead where

-- The two orders of composition agree one sphere higher. Their
-- difference here is detected by the first bit after composing with η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupEquiv→GroupHom; compGroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HopfLiftDesuspension using (suspend-composite-at)
open import BS3OctonionicProjection using (projection)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (η; η·η)
open import MuClassification using (C₂; Candidate; exists)
open import SixClassification using (P)
open import SevenClassification using (at-seven; Q)
open import SevenLiftDeath using (E₇; E₈; upper; natural)
open import HopfCoordinates using (at-nine; V; ση²)
open import NineKernel using (A₉; right; wη)
import HopfCoordinates as Charts
import CriticalSuspension
module W = CriticalSuspension.Square
module L = CriticalSuspension.Lifts
import EtaSigma
import SevenDescent as D

private
  open IsGroupHom
  module A = GroupStr (snd A₉)
  module B = GroupStr (snd W.G)
  module C = GroupStr (snd C₂)
  module R = GroupStr (snd W.GΣ)
  z = GroupStr.1g (snd P)
  pr : GroupHom V C₂
  pr = fst , makeIsGroupHom (λ _ _ → refl)

ησ : fst W.G
ησ = S.∣ η 6 ∘∙ σ 1 ∣₂

bottom : π' 15 (S₊∙ 7)
bottom = S.∣ η 4 ∘∙ projection ∣₂

difference : fst W.G
difference = L.ση B.· B.inv ησ

abstract
  agree : fst W.E ησ ≡ fst W.E L.ση
  agree = cong S.∣_∣₂ (suspend-composite-at 9 16 (η 6) (σ 1))
    ∙ EtaSigma.commute ∙ sym L.E-ση

  vanishes : isInKer W.E difference
  vanishes = pres· (snd W.E) L.ση (B.inv ησ)
    ∙ cong₂ R._·_ (sym agree) (presinv (snd W.E) ησ) ∙ R.·InvR _

  desuspend : fst D.upper bottom ≡ ησ
  desuspend = cong S.∣_∣₂ (cong (suspMap 15) (suspend-composite-at 7 14 (η 4) projection)
    ∙ suspend-composite-at 8 15 (η 5) (σ 0))

  marked : fst E₈ ση² ≡ fst right L.ση
  marked = cong S.∣_∣₂ (suspend-composite-at 14 16 projection (LowProducts.η² 11))
    ∙ cong (S.map {A = S₊∙ 18 →∙ S₊∙ 16} (σ 0 ∘∙_)) (sym (η·η 12))
    ∙ cong S.∣_∣₂ (sym (∘∙-assoc (σ 0) (η 13) (η 14)))

module On (c : Candidate) where
  private
    e = fst (at-nine c)
    bit = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (at-nine c))) pr
    test = compGroupHom right bit

  abstract
    zero : (x : π' 16 (S₊∙ 7)) → fst (invEq e (fst upper x)) ≡ C.1g
    zero x = cong (fst bit) (sym (cong (fst upper) (secEq (fst (at-seven c)) x))
      ∙ sym (cong (fst E₈) (Charts.suspension c u b)))
      ∙ cong (λ y → fst (invEq e y))
         (Charts.project c ((0 , tt) , u) b)
      ∙ cong fst (retEq e ((0 , tt) , u))
      where
      u : fst P
      u = fst (invEq (fst (at-seven c)) x)
      b : fst C₂
      b = snd (invEq (fst (at-seven c)) x)

    left-zero : isInKer test ησ
    left-zero = cong (fst bit) (sym (natural bottom ∙ cong (fst right) desuspend))
      ∙ zero (S.map (_∘∙ η 12) bottom)

    right-one : fst test L.ση ≡ (1 , tt)
    right-one = cong (fst bit) (sym (Charts.first c ∙ marked)) ∙ cong fst (retEq e ((1 , tt) , z))

    detects : fst test difference ≡ (1 , tt)
    detects = pres· (snd test) L.ση (B.inv ησ)
      ∙ cong₂ C._·_ right-one (presinv (snd test) ησ ∙ cong C.inv left-zero ∙ GroupTheory.inv1g C₂)
      ∙ C.·IdR _

    distinguish : difference ≡ B.1g → ⊥
    distinguish p = fzero≠fone {k = 0} (sym (pres1 (snd test)) ∙ cong (fst test) (sym p) ∙ detects)

abstract
  square : difference ≡ W.square
  square = Cubical.Data.Sum.Base.rec
    (λ p → Empty.rec (T.rec isProp⊥ (λ c → On.distinguish c p) exists))
    (λ p → p) (W.kernel difference vanishes)

  odd : (c : Candidate) → fst (invEq (fst (at-nine c)) wη) ≡ (1 , tt)
  odd c = cong (λ x → fst (invEq (fst (at-nine c)) (fst right x))) (sym square)
    ∙ On.detects c

  nonzero : wη ≡ 1π' 18 → ⊥
  nonzero p = T.rec isProp⊥ (λ c → fzero≠fone {k = 0}
    (sym (cong fst (pres1 (snd (invGroupEquiv (at-nine c)))))
      ∙ cong (λ y → fst (invEq (fst (at-nine c)) y)) (sym p) ∙ odd c)) exists
