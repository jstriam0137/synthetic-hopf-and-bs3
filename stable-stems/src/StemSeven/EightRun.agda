{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EightRun where

-- Products in dimensions 4,5,6,7 have a common right factor η₇.
-- In particular they all lie in the same subgroup of π₈ S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection; isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap; suspMapπ'Hom; isConnectedSuspMap; isSurjectiveSuspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspendedEtaChain using (η₃; η₄; η₅; six-five-choice)
open import StemThree.SmallSphereBounds using (five-three-choice)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.JamesEta using (η₆; η₇)
import StemSeven.JamesCoordinates as C
open import StemSeven.EtaPre using (module With)
open import StemSeven.FourthThrough using (module At)
open import StemSeven.LowerLift using (Eight)

module AtTarget (A : Pointed₀) where
  h = With.At.by η₆ A
  Hit = isInIm h

  private
    module G = GroupStr (snd (π'Gr 6 A))
    module H = GroupStr (snd (π'Gr 7 A))
  abstract
    zero : Hit (1π' 8)
    zero = T.∣ 1π' 7 , IsGroupHom.pres1 (snd h) ∣₁
    join : (x y : π' 8 A) → Hit x → Hit y → Hit (x H.· y)
    join x y = T.map2 λ { (a , p) (b , q) →
      a G.· b , IsGroupHom.pres· (snd h) a b ∙ cong₂ H._·_ p q }
    after : {B : Pointed₀} (f : B →∙ A) (x : π' 8 B) →
      isInIm (With.At.by η₆ B) x → Hit (fst (π'∘∙Hom 7 f) x)
    after f x = T.map λ { (a , p) →
      fst (π'∘∙Hom 6 f) a , sym (With.commute η₆ f a) ∙ cong (fst (π'∘∙Hom 7 f)) p }

private
  abstract
    increase : {m n : ℕ} (u : S₊∙ (2 + m) →∙ S₊∙ (1 + m)) →
      isSurjective (With.At.by u (S₊∙ (1 + n))) →
      isSurjective (At.E n (2 + m)) →
      isSurjective (With.At.by (suspMap (1 + m) u) (S₊∙ (2 + n)))
    increase {m} {n} u old up x = T.rec T.squash₁
      (λ { (y , p) → T.map (λ { (z , q) → fst (At.E n (1 + m)) z ,
        compare z ∙ cong (fst (At.E n (2 + m))) q ∙ p }) (old y) }) (up x)
      where
      compare : (z : π' (2 + m) (S₊∙ (1 + n))) →
        fst (With.At.by (suspMap (1 + m) u) (S₊∙ (2 + n))) (fst (At.E n (1 + m)) z) ≡
        fst (At.E n (2 + m)) (fst (With.At.by u (S₊∙ (1 + n))) z)
      compare = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (sym (suspend-composite-at (1 + m) (2 + m) f (suspMap (1 + m) u)))

    seed-one : isSurjective (With.At.by η₄ (S₊∙ 5))
    seed-one x = T.map (λ { (inl p) → 1π' 5 , IsGroupHom.pres1 (snd (With.At.by η₄ (S₊∙ 5))) ∙ sym p
                           ; (inr p) → ST.∣ idfun∙ _ ∣₂ , cong ST.∣_∣₂ (∘∙-idˡ η₅) ∙ sym p })
      (six-five-choice x)
    seed-two : isSurjective (With.At.by η₃ (S₊∙ 3))
    seed-two x = T.map (λ { (inl p) → 1π' 4 , IsGroupHom.pres1 (snd (With.At.by η₃ (S₊∙ 3))) ∙ sym p
                           ; (inr p) → ST.∣ η₃ ∣₂ , sym p }) (five-three-choice x)

    up₃ : isSurjective (At.E 2 4)
    up₃ = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 4 2) f)
    up₄ : isSurjective (At.E 3 5)
    up₄ = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 1} (isConnectedSuspMap 5 3) f)
    up₅ : isSurjective (At.E 4 6)
    up₅ = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 2} (isConnectedSuspMap 6 4) f)

abstract
  seven : isSurjective (AtTarget.h (S₊∙ 7))
  seven = increase η₅ (increase η₄ seed-one (isSurjectiveSuspMap 3)) (isSurjectiveSuspMap 4)
  six : isSurjective (AtTarget.h (S₊∙ 6))
  six = increase η₅ (increase η₄ (increase η₃ seed-two up₃) up₄) up₅

module On (q : Map) (s : Chart q) (eta : EtaOnto) where
  private
    module B = C.On q s 6
    module G = GroupStr (snd B.A)
    module H = GroupStr (snd B.D)
    module F = AtTarget (S₊∙ 4)
    open IsGroupHom

    abstract
      low : (u : fst B.D₃) → F.Hit (fst B.E u)
      low u = T.map (λ { (z , p) → fst (At.E 2 5) z , eq z ∙ cong (fst B.E) p }) (eta u)
        where
        eq : (z : π' 6 (S₊∙ 3)) → fst F.h (fst (At.E 2 5) z) ≡ fst B.E (fst (With.At.by η₅ (S₊∙ 3)) z)
        eq = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ST.∣_∣₂ (sym (suspend-composite-at 5 6 f η₆))

  abstract
    four : isSurjective F.h
    four x = subst F.Hit cancel (F.join d y top (low u))
      where
      u : fst B.D₃
      u = fst (B.representative x)
      y d : fst B.A
      y = fst B.E u
      d = x G.· G.inv y
      null : isInKer B.∂ d
      null = pres· (snd B.∂) x _ ∙ cong (fst B.∂ x H.·_)
        (presinv (snd B.∂) y ∙ cong H.inv (snd (B.representative x))) ∙ H.·InvR _
      cancel : d G.· y ≡ x
      cancel = sym (G.·Assoc _ _ y) ∙ cong (x G.·_) (G.·InvL _) ∙ G.·IdR _
      top : F.Hit d
      top = T.rec T.squash₁ (λ { (z , p) → subst F.Hit p (F.after q z (seven z)) })
        (B.Q.Ker-B→fib⊂Im-A→B 6 d null)

  module K = AtTarget (S₊∙ 3)

  abstract
    via-four : (a : S₊∙ 4 →∙ S₊∙ 3) (b : S₊∙ 8 →∙ S₊∙ 4) → K.Hit ST.∣ a ∘∙ b ∣₂
    via-four a b = K.after a ST.∣ b ∣₂ (four ST.∣ b ∣₂)

    via-five : (a : S₊∙ 5 →∙ S₊∙ 3) (b : S₊∙ 8 →∙ S₊∙ 5) → K.Hit ST.∣ a ∘∙ b ∣₂
    via-five a b = T.rec T.squash₁ (λ {
      (inl p) → subst K.Hit (sym (cong (ST.map (_∘∙ b)) p)
        ∙ refl) (via-four (const∙ _ _) (const∙ _ _))
      ; (inr p) → subst K.Hit (cong ST.∣_∣₂ (sym (∘∙-assoc η₃ η₄ b))
        ∙ sym (cong (ST.map (_∘∙ b)) p)) (via-four η₃ (η₄ ∘∙ b)) })
      (five-three-choice ST.∣ a ∣₂)

    via-six : (a : S₊∙ 6 →∙ S₊∙ 3) (b : S₊∙ 8 →∙ S₊∙ 6) → K.Hit ST.∣ a ∘∙ b ∣₂
    via-six a b = K.after a ST.∣ b ∣₂ (six ST.∣ b ∣₂)

    via-seven : (a : S₊∙ 7 →∙ S₊∙ 3) (b : S₊∙ 8 →∙ S₊∙ 7) → K.Hit ST.∣ a ∘∙ b ∣₂
    via-seven a b = K.after a ST.∣ b ∣₂ (seven ST.∣ b ∣₂)

abstract
  finish : isSurjective (AtTarget.h (S₊∙ 3)) → Eight
  finish onto x = T.rec T.squash₁ (λ { (a , p) → subst (At.Via 2 7 6) p (on a) }) (onto x)
    where
    on : (z : π' 7 (S₊∙ 3)) → At.Via 2 7 6 (fst (AtTarget.h (S₊∙ 3)) z)
    on = ST.elim (λ _ → isProp→isSet T.squash₁) λ g → T.∣ g , η₇ , refl ∣₁

abstract
  seven-five : isSurjective (With.At.by η₅ (S₊∙ 5))
  seven-five = increase η₄ (increase η₃ seed-two up₃) up₄
