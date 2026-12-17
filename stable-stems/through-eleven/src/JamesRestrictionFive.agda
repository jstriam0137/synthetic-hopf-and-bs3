{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesRestrictionFive where

-- A map out of ΩS³ into a loop space with vanishing π₄
-- is determined on π₅ by its restriction to S².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; sphere→Join)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed; Susp; Susp∙; suspFun)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Join using (join)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import HopfKernel.AttachmentKernel using (post-surjective)
import JamesRimPrimaryLift as J

private
  module Read = J.J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))
  Z = Ω (S₊∙ 3)
  σ = toSuspPointed (S₊∙ 2)
  C = typ J.stage
  W = join (S₊ 1) (S₊ 1)
  w : W → S₊ 2
  w x = fold⋁ {A = S₊∙ 2} (J.J₂.W x)

module On (Y : Pointed₀) (vanish : (a : π' 4 (Ω Y)) → a ≡ 1π' 4)
          (f g : Z →∙ Ω Y) (eq : (x : S₊ 2) → fst f (fst σ x) ≡ fst g (fst σ x)) where
  private
    L = typ (Ω Y)
    a b : C → L
    a t = fst f (fst J.read-word t)
    b t = fst g (fst J.read-word t)
    δ : C → L
    δ t = a t ∙ sym (b t)

    bottom : (x : S₊ 2) → δ (P.inr x) ≡ refl
    bottom x = cong (_∙ sym (b (P.inr x))) (cong (fst f) (Read.bottom-is-suspension-unit x)
      ∙ eq x ∙ cong (fst g) (sym (Read.bottom-is-suspension-unit x))) ∙ rCancel (b (P.inr x))

    rim : W → δ (P.inl tt) ≡ refl
    rim x = cong δ (P.push x) ∙ bottom (w x)

    collapse : C → Susp W
    collapse (P.inl _) = south
    collapse (P.inr x) = north
    collapse (P.push x i) = merid x (~ i)

    arrow : Susp∙ W →∙ Ω Y
    fst arrow north = refl
    fst arrow south = δ (P.inl tt)
    fst arrow (merid x i) = rim x (~ i)
    snd arrow = refl

    factor : (t : C) → fst arrow (collapse t) ≡ δ t
    factor (P.inl _) = refl
    factor (P.inr x) = sym (bottom x)
    factor (P.push x i) j = compPath-filler (cong δ (P.push x)) (bottom (w x)) (~ j) i

    quotient : S₊∙ 4 →∙ Ω Y
    quotient = arrow ∘∙ (suspFun (sphere→Join 1 1) , refl)

    unfold : (t : Susp W) → fst quotient (suspFun (Iso.fun (IsoSphereJoin 1 1)) t) ≡ fst arrow t
    unfold north = refl
    unfold south = refl
    unfold (merid x i) j = fst arrow (merid (Iso.ret (IsoSphereJoin 1 1) x j) i)

    recover : (p q : L) → p ∙ sym q ≡ refl → p ≡ q
    recover p q t = rUnit p ∙ cong (p ∙_) (sym (lCancel q)) ∙ assoc p (sym q) q
      ∙ cong (_∙ q) t ∙ sym (lUnit q)

    agree : T.∥ f ∘∙ J.read-word ≡ g ∘∙ J.read-word ∥₁
    agree = T.map (λ r → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ t →
      recover (a t) (b t) (sym (factor t) ∙ sym (unfold (collapse t)) ∙ cong (λ z → fst z (suspFun (Iso.fun (IsoSphereJoin 1 1)) (collapse t))) r)))
      (Iso.fun S.PathIdTrunc₀Iso (vanish S.∣ quotient ∣₂))

  abstract
    compare : (x : π' 5 Z) → fst (π'∘∙Hom 4 f) x ≡ fst (π'∘∙Hom 4 g) x
    compare x = T.rec (S.squash₂ _ _) (λ r → T.rec (S.squash₂ _ _) (λ { (v , t) →
      cong (fst (π'∘∙Hom 4 f)) (sym t) ∙ step r v ∙ cong (fst (π'∘∙Hom 4 g)) t })
      (post-surjective 4 J.read-word Read.cell→Ω-connected x)) agree
      where
      step : f ∘∙ J.read-word ≡ g ∘∙ J.read-word → (v : π' 5 J.stage) →
        fst (π'∘∙Hom 4 f) (fst (π'∘∙Hom 4 J.read-word) v) ≡
        fst (π'∘∙Hom 4 g) (fst (π'∘∙Hom 4 J.read-word) v)
      step r = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (λ t → cong (λ z → fst z (fst u t)) r)))
