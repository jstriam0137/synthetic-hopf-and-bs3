{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module MetastableEtaClassification where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isSurjective)
import AttachmentBottomSurjective as Bottom
open import TwoSphereSquareInjective using (square-mono)
open import MetastableSuspensionEta using (module W; suspension-onto-from-bottom)
open import SuspendedEtaChain using (η₃; η₄; η₅; η₄-choice)
open import HopfLiftDesuspension using (lift-four-through-Hopf; suspend-composite-at; module Rim)

private
  module Cell = Bottom.Cell 2 (S₊∙ 2) (sphereConnected 2) (fst W.w)

suspension-onto : isSurjective (suspMapπ'Hom {A = S₊∙ 2} 3)
suspension-onto = suspension-onto-from-bottom
  (Cell.bottom-onto (subst (λ q → isInjective (π'∘∙Hom 2 q)) (sym W.w∙) square-mono))

desuspend-five-three : (f : S₊∙ 5 →∙ S₊∙ 3) →
  T.∥ Σ[ a ∈ (S₊∙ 4 →∙ S₊∙ 2) ] (suspMap 3 a ≡ f) ∥₁
desuspend-five-three f = T.rec T.squash₁ (λ { (x , p) → representative x p })
  (suspension-onto ST.∣ f ∣₂)
  where
  representative : (x : _) → fst (suspMapπ'Hom {A = S₊∙ 2} 3) x ≡ ST.∣ f ∣₂ →
    T.∥ Σ[ a ∈ (S₊∙ 4 →∙ S₊∙ 2) ] (suspMap 3 a ≡ f) ∥₁
  representative = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ a e →
    T.map (a ,_) (Iso.fun ST.PathIdTrunc₀Iso e)

private
  after-const : {A B C : Pointed₀} (f : B →∙ C) → f ∘∙ const∙ A B ≡ const∙ A C
  after-const f = ΣPathP (refl , sym (lUnit (snd f))) ∙
    (λ i → (λ _ → snd f i) , λ j → snd f (i ∨ j))

  susp-const : (n : ℕ) (B : Pointed₀) →
    suspMap n (const∙ (S₊∙ (suc n)) B) ≡ const∙ _ _
  susp-const n B i .fst north = north
  susp-const n B i .fst south = north
  susp-const n B i .fst (merid a j) = rCancel (merid (pt B)) i j
  susp-const n B i .snd = refl

η₃η₄ = η₃ ∘∙ η₄
η₄η₅ = η₄ ∘∙ η₅

-- The first desuspension is outside the ordinary Freudenthal
-- surjectivity range. It uses the Whitehead attachment above.
five-three : (f : S₊∙ 5 →∙ S₊∙ 3) →
  T.∥ (f ≡ const∙ _ _) ⊎ (f ≡ η₃η₄) ∥₁
five-three f = T.rec T.squash₁ (λ { (a , p) → at-bottom a p }) (desuspend-five-three f)
  where
  at-bottom : (a : S₊∙ 4 →∙ S₊∙ 2) → suspMap 3 a ≡ f → T.∥ (f ≡ const∙ _ _) ⊎ (f ≡ η₃η₄) ∥₁
  at-bottom a p = T.map cases (η₄-choice b)
    where
    lift-pair = lift-four-through-Hopf a
    b = suspMap 3 (fst lift-pair)
    express : f ≡ η₃ ∘∙ b
    express = sym p ∙ cong (suspMap 3) (sym (snd lift-pair)) ∙ suspend-composite-at 2 3 HopfMap (fst lift-pair)

    cases : (b ≡ const∙ _ _) ⊎ (b ≡ η₄) → (f ≡ const∙ _ _) ⊎ (f ≡ η₃η₄)
    cases (inl q) = inl (express ∙ cong (η₃ ∘∙_) q ∙ after-const η₃)
    cases (inr q) = inr (express ∙ cong (η₃ ∘∙_) q)

six-four : (b : S₊∙ 6 →∙ S₊∙ 4) →
  T.∥ (b ≡ const∙ _ _) ⊎ (b ≡ η₄η₅) ∥₁
six-four b = T.rec T.squash₁ (λ { (a , p) → T.map (cases a p) (five-three a) })
  (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 4 2) b)
  where
  cases : (a : S₊∙ 5 →∙ S₊∙ 3) → suspMap 4 a ≡ b → (a ≡ const∙ _ _) ⊎ (a ≡ η₃η₄)
    → (b ≡ const∙ _ _) ⊎ (b ≡ η₄η₅)
  cases a p (inl q) = inl (sym p ∙ cong (suspMap 4) q ∙ susp-const 4 (S₊∙ 3))
  cases a p (inr q) = inr (sym p ∙ cong (suspMap 4) q ∙ suspend-composite-at 3 4 η₃ η₄)

module Fibre {F : Pointed₀} (chart : F ≃∙ S₊∙ 3) (r : S₊∙ 6 →∙ F) where
  module D = Rim chart r
  candidate : S₊∙ 6 →∙ F
  candidate = D.eta-leg ∘∙ η₄η₅

  ZeroOrEta = T.∥ (r ≡ const∙ _ _) ⊎ (r ≡ candidate) ∥₁

  private
    classify : (b : S₊∙ 6 →∙ S₊∙ 4) → r ≡ D.eta-leg ∘∙ b →
      (b ≡ const∙ _ _) ⊎ (b ≡ η₄η₅) → (r ≡ const∙ _ _) ⊎ (r ≡ candidate)
    classify b p (inl q) = inl (p ∙ cong (D.eta-leg ∘∙_) q ∙ after-const D.eta-leg)
    classify b p (inr q) = inr (p ∙ cong (D.eta-leg ∘∙_) q)

    from-choice : (r ≡ const∙ _ _) ⊎ (r ≡ candidate) → D.ThroughFour
    from-choice (inl p) = T.∣ const∙ _ _ , D.eta-leg , cong ST.∣_∣₂ (p ∙ sym (after-const D.eta-leg)) ∣₁
    from-choice (inr p) = T.∣ η₄η₅ , D.eta-leg , cong ST.∣_∣₂ p ∣₁

  factors≃zero-or-eta : D.ThroughFour ≃ ZeroOrEta
  factors≃zero-or-eta = propBiimpl→Equiv T.squash₁ T.squash₁
    (λ t → T.rec T.squash₁ (λ { (b , p) → T.map (classify b p) (six-four b) })
      (D.desuspension→fixed (D.factors→desuspension t)))
    (T.rec T.squash₁ from-choice)
