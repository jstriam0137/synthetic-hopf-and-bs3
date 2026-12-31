{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSevenAxis where

-- σ′μ₁₄ is an involution. Its James invariant is η₁₃μ₁₄,
-- the order-two point of the tenth stem. Its double suspension is zero.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import SevenRestriction using (encode; u)
open import SevenFibreHopf using (H)
open import LowProducts using (η)
open import SevenLiftClass using (σ′)
open import ThreeByThree using (send; Period)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post)
open import SixteenSixExponent using (A₇)
open import SevenEvenComposite using (E²; killed)
import SevenLift
import SevenColumns
import SixthFibre
import JamesCupLift
import MarkedNullHopf as Null
import MuClassification as M
import TenthComplete as Ten
import MuProduct
import NineClassification as N
import EtaShift
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import LoopHopf
open S using (∣_∣₂)

module Cup = JamesCupLift.At 4
Y = Stem.G 10 1
point : fst Y
point = fst (fst (Ten.stable 1)) (3 , tt)
axis : fst MuProduct.Nine → fst A₇
axis = S.rec S.squash₂ (λ f → S.map (_∘∙ fst-map f) σ′)
  where
  fst-map : S₊∙ 20 →∙ S₊∙ 11 → S₊∙ 23 →∙ S₊∙ 14
  fst-map u = suspMap 21 (suspMap 20 (suspMap 19 u))

private
  module J = LoopHopf.Between (S₊∙ 6) (S₊∙ 12) using (module Right)
  move = iterate 21 11 1
  read : fst MuProduct.Nine → fst Y
  read x = fst move (fst EtaShift.left x)

  F₂ = ℤGroup/ 2
  bit : (x : fst F₂) → Period 2 F₂ x
  bit = ℤ/2-elim {A = Period 2 F₂} refl refl
  abstract
    nine : (x : fst (Stem.G 9 3)) → Period 2 (Stem.G 9 3) x
    nine x = T.rec (S.squash₂ _ _) (λ c →
      let v = invEq (fst c) x in
      cong (pos 2 ℤ[ Stem.G 9 3 ]·_) (sym (secEq (fst c) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom c) v
        (≡-× (bit (fst v)) (≡-× (bit (fst (snd v))) (bit (snd (snd v)))))) (N.classified 3)

    lift : (x : fst MuProduct.Nine) → isInKer E² (axis x)
    lift = S.elim (λ _ → S.isSetPathImplicit) λ f → die (suspMap 21 (suspMap 20 (suspMap 19 f))) σ′
      where
      die : (g : S₊∙ 23 →∙ S₊∙ 14) (k : π' 14 (S₊∙ 7)) → isInKer E² (S.map (_∘∙ g) k)
      die g = S.elim (λ _ → S.isSetPathImplicit) λ k → killed k g

    period : (x : fst MuProduct.Nine) → Period 2 A₇ (axis x)
    period = S.elim (λ _ → S.isSetPathImplicit) λ f → two (suspMap 21 (suspMap 20 (suspMap 19 f))) σ′
      where
      two : (g : S₊∙ 23 →∙ S₊∙ 14) (k : π' 14 (S₊∙ 7)) → Period 2 A₇ (S.map (_∘∙ g) k)
      two g = S.elim (λ _ → S.isSetPathImplicit) λ k → send {n = 2} (π'∘∙Hom 22 k) ∣ g ∣₂ (nine ∣ g ∣₂)

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  abstract
    detection : (x : fst MuProduct.Nine) → fst (H h 21) (axis x) ≡ read x
    detection = S.elim (λ _ → S.isSetPathImplicit) λ f →
      let g = suspMap 20 (suspMap 19 f) in
      J.Right.natural 21 12 g h σ′
      ∙ cong (S.map (_∘∙ suspMap 21 g)) (SevenLift.On.lower-value h (fst p)
        (SevenColumns.On.embedding h (SixthFibre.On.pulls h p)))
      ∙ sym (Post.natural 21 12 11 (η 9) 1 ∣ g ∣₂)

    mark : (c : M.Candidate) → fst (H h 21) (axis (N.μ c)) ≡ point
    mark c = detection (N.μ c)
      ∙ cong (fst move) (EtaShift.commutes (N.μ c) ∙ sym (Null.Eta.computes c))
      ∙ sym (Ten.Stable.residue-three 1)

    witness : T.∥ Σ[ x ∈ fst A₇ ] Period 2 A₇ x × (fst (H h 21) x ≡ point) × isInKer E² x ∥₁
    witness = T.map (λ c → axis (N.μ c) , period (N.μ c) , mark c , lift (N.μ c)) M.exists
