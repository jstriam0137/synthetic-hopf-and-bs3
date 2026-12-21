{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicInvolution where

-- An explicit map representing the distinguished
-- involution in π₁₄(S⁷). The loop-to-fibre retraction desuspends
-- the oriented correction 2σ₈ − [ι₈,ι₈].
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; ∙Π; -Π; 1Π; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; bot□; suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Projection using (Projection; SphereFibre; A; D₇; module W)
open import StemSeven.SuspensionZero using (first)
open import StemSeven.Parity using (double)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (fourteen-seven)
open import BS3OctonionicProjection using (projection; spherical)
open import ThreeByThree using (send; Period)
import StemSeven.CanonicalChart as Chart₇
import StemSeven.Reduction as Reduction
import StemSeven.NormalForm as Form
import StemSeven.Parity as Parity
import StemSeven.Client as Seven
open ST using (∣_∣₂)

module Power {X : Pointed₀} {n : ℕ} (f : S₊∙ (suc n) →∙ X) where
  times : ℕ → S₊∙ (suc n) →∙ X
  times zero = 1Π
  times (suc k) = ∙Π f (times k)

  abstract
    reads : (k : ℕ) → ∣ times k ∣₂ ≡ pos k ℤ[ π'Gr n X ]· ∣ f ∣₂
    reads zero = refl
    reads (suc k) = cong (GroupStr._·_ (snd (π'Gr n X)) ∣ f ∣₂) (reads k)

module From (f : Projection) (p : SphereFibre f) where
  private
    module R = Reduction.On f p
    module N = Form.On f p
    module C = Chart₇.On f p
    module B = GroupStr (snd A)
    module V = Chart 119 D₇ fourteen-seven

    orient : (v : fst A) → Reduction.SA.Signed v W.square →
      Σ[ w ∈ Projection ] ∣ w ∣₂ ≡ v
    orient v (inl q) = W.w , sym q
    orient v (inr q) = -Π W.w , sym q

    correction : Projection
    correction = ∙Π (Power.times f 2) (-Π (fst (orient R.v R.sign)))

    adj = botᵣIso {A = S₊∙ 7} 14

    read : Projection → S₊∙ 14 →∙ S₊∙ 7
    read g = C.eval ∘∙ Iso.inv adj g

    abstract
      value : ∣ correction ∣₂ ≡ R.c
      value = cong₂ B._·_ (Power.reads f 2) (cong B.inv (snd (orient R.v R.sign)))

      unit : (g : S₊∙ 14 →∙ S₊∙ 7) → read (suspMap 13 g) ≡ g
      unit g = cong (C.eval ∘∙_) (cong (Iso.inv adj) (bot□ 13 g)
          ∙ Iso.ret adj (toSuspPointed (S₊∙ 7) ∘∙ g))
        ∙ sym (∘∙-assoc C.eval (toSuspPointed (S₊∙ 7)) g)
        ∙ cong (_∘∙ g) C.eval-unit ∙ ∘∙-idʳ g

      retract : (x : fst D₇) → ST.map read (fst first x) ≡ x
      retract = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂ (unit g)

  δ : S₊∙ 14 →∙ S₊∙ 7
  δ = read correction

  a : S₊∙ 14 →∙ S₊∙ 7
  a = Power.times δ 60

  abstract
    representative : ∣ δ ∣₂ ≡ N.carry
    representative = cong (ST.map read) (value ∙ sym N.correction) ∙ retract N.carry

    twice : Period 2 D₇ ∣ a ∣₂
    twice = cong (pos 2 ℤ[ D₇ ]·_) (Power.reads δ 60)
      ∙ sym (multiply D₇ ∣ δ ∣₂ 2 60) ∙ V.period _

    live : ¬ (∣ a ∣₂ ≡ 1π' 14)
    live q = Seven.On.no-half f p (N.half-to-square (V.divide 59 2 refl N.carry
      (cong (pos 60 ℤ[ D₇ ]·_) (sym representative) ∙ sym (Power.reads δ 60) ∙ q)))

    stable : ¬ isInKer double ∣ a ∣₂
    stable q = live (Parity.On.mono f p _ q)

open From projection spherical public
