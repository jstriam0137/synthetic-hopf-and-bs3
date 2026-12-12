{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PairingPinch where

-- Put the integer factor on the first input of the pairing. In this
-- form we can use pullback in ordinary H² on a single projective line.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (suspFun; suspFunIdFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isHomogeneousKn; is2ConnectedKn)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
open import StemSeven.EtaPre using (module With)
import HalfSmashAxisHomotopy as Half
open import ThirdPairing
import PairingRestriction as R

private
  S = S₊∙ 2
  C = coHomK-ptd 2
  module P = Half.Axes C C 1
  plus : (C ×∙ C) →∙ C
  plus = (λ u → fst u +[ 2 ]ₖ snd u) , rUnitₖ 2 _
  add : (f g : S →∙ C) → plus ∘∙ P.pair f g ≡ ∙Π f g
  add f g = cong (plus ∘∙_) (sym (P.pair-splits f g))
    ∙ ∙Π∘∙ 1 (P.pair f 1Π) (P.pair 1Π g) plus
    ∙ cong₂ ∙Π (→∙Homogeneous≡ (isHomogeneousKn 2) (funExt λ x → rUnitₖ 2 (fst f x)))
                (→∙Homogeneous≡ (isHomogeneousKn 2) (funExt λ x → lUnitₖ 2 (fst g x)))

  forget : GroupHom (π'Gr 1 C) (coHomGr 2 (S₊ 2))
  fst forget = ST.map fst
  snd forget = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    (λ f g → cong ST.∣_∣₂ (cong fst (sym (add f g)))))

  Id : (n : ℕ) → π' (suc n) (S₊∙ (suc n))
  Id n = ST.∣ idfun∙ _ ∣₂

  step : (n k : ℕ) (f : S₊∙ (suc n) →∙ S₊∙ (suc n)) →
    ST.∣ f ∣₂ ≡ pos k ℤ[ π'Gr n (S₊∙ (suc n)) ]· Id n →
    ST.∣ With.straight f ∣₂ ≡ pos k ℤ[ π'Gr (suc n) (S₊∙ (suc (suc n))) ]· Id (suc n)
  step n k f e = cong ST.∣_∣₂ (With.to-normal f) ∙ cong (fst h) e ∙ homPresℤ· h (Id n) (pos k)
    ∙ cong (pos k ℤ[ π'Gr (suc n) (S₊∙ (suc (suc n))) ]·_)
      (cong ST.∣_∣₂ (sym (With.to-normal (idfun∙ _)) ∙ ΣPathP (suspFunIdFun , refl)))
    where
    h = suspMapπ'Hom {A = S₊∙ (suc n)} n

module Multiple (k : ℕ) where
  d = pinchMultiple k (idfun∙ S)
  private
    e : ST.∣ d ∣₂ ≡ pos k ℤ[ π'Gr 1 S ]· Id 1
    e = sym (pinchMultiple-class 1 k (idfun∙ S))
    d₅ = With.straight (With.straight (With.straight d))

    abstract
      suspended : ST.∣ d₅ ∣₂ ≡ pos k ℤ[ π'Gr 4 (S₊∙ 5) ]· Id 4
      suspended = step 3 k _ (step 2 k _ (step 1 k d e))

      pre : {Y : Pointed₀} (f : S →∙ Y) →
        ST.∣ f ∘∙ d ∣₂ ≡ pos k ℤ[ π'Gr 1 Y ]· ST.∣ f ∣₂
      pre {Y} f = cong (fst h) e ∙ homPresℤ· h (Id 1) (pos k)
        ∙ cong (pos k ℤ[ π'Gr 1 Y ]·_) (cong ST.∣_∣₂ (∘∙-idˡ f))
        where
        h : GroupHom (π'Gr 1 S) (π'Gr 1 Y)
        h = π'∘∙Hom 1 f

      shift : (h : S₊∙ 5 →∙ K) → ST.∣ h ∘∙ d₅ ∣₂ ≡ pos k ℤ[ G ]· ST.∣ h ∣₂
      shift h = cong (fst (π'∘∙Hom 4 h)) suspended ∙ homPresℤ· (π'∘∙Hom 4 h) (Id 4) (pos k)
        ∙ cong (pos k ℤ[ G ]·_) (cong ST.∣_∣₂ (∘∙-idˡ h))

  abstract
    action : (v : coHom 2 (S₊ 2)) →
      coHomFun 2 (fst d) v ≡ pos k ℤ[ coHomGr 2 (S₊ 2) ]· v
    action = ST.elim (λ _ → ST.isSetPathImplicit) λ f → Tr.rec (ST.squash₂ _ _)
      (λ p → cong (fst forget) (pre {C} (f , p)) ∙ homPresℤ· forget ST.∣ f , p ∣₂ (pos k))
      (fst (isConnectedPath 1 (is2ConnectedKn 1) _ _))

    through : (F : Family) (v : fst G) → pos k ℤ[ G ]· v ≡ On.value F →
      T.∥ R.At.Factor F (fst d) ∥₁
    through F = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
      λ h e → T.rec T.squash₁ (λ p → R.At.unroll F (fst d) (fst h) (λ u → cong (λ z → fst z u) p))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = On.bottom F} {b = h ∘∙ d₅}) (sym (shift h ∙ e)))
