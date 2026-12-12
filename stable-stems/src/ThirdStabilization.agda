{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdStabilization where

-- A common adjoint to the six suspension steps used on π₆S³ and π₁₀S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; toSuspPointed; toΩ→fromSusp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; isMono→isInjective)
open import Cubical.Foundations.Equiv using (invEq; retEq)
import StemSeven.SixKernel as Six
import StemSeven.DoubleThree
import StemSeven.ThirdWitness as W
import StableStems.Range as Range

private
  module At (m : ℕ) where
    X = S₊∙ (suc m)
    private
      straight : {A : Pointed₀} {B : Type₀} (v : X →∙ Ω A) (f : typ A → B) →
        toΩ→fromSusp {A = X} {B = B , f (pt A)} (Ω→ (f , refl) ∘∙ v) ≡
          ((f , refl) ∘∙ toΩ→fromSusp v)
      straight {A} v f j .fst north = f (pt A)
      straight {A} v f j .fst south = f (pt A)
      straight v f j .fst (merid x i) = doubleCompPath-filler refl (cong f (fst v x)) refl (~ j) i
      straight v f j .snd = rUnit refl j

      natural : {A B : Pointed₀} (v : X →∙ Ω A) (f : A →∙ B) →
        toΩ→fromSusp (Ω→ f ∘∙ v) ≡ f ∘∙ toΩ→fromSusp v
      natural {A} {B} v = →∙J {A = A} {B = typ B}
        (λ _ f → toΩ→fromSusp (Ω→ f ∘∙ v) ≡ f ∘∙ toΩ→fromSusp v) (straight v)

      zero : {B : Pointed₀} →
        toΩ→fromSusp (const∙ X (Ω B)) ≡ const∙ (S₊∙ (suc (suc m))) B
      zero {B} j .fst north = pt B
      zero {B} j .fst south = pt B
      zero {B} j .fst (merid x i) = pt B
      zero j .snd = refl

      on-unit : {A : Pointed₀} (a : X →∙ A) →
        toΩ→fromSusp (toSuspPointed A ∘∙ a) ≡ suspMap m a
      on-unit a j .fst north = north
      on-unit a j .fst south = north
      on-unit {A} a j .fst (merid x i) = fst (toSuspPointed A) (fst a x) i
      on-unit a j .snd = refl

    abstract
      down : {A B : Pointed₀} (v : X →∙ Ω A) (f : A →∙ B) →
        ST.∣ Ω→ f ∘∙ v ∣₂ ≡ 1π' (suc m) →
        ST.∣ f ∘∙ toΩ→fromSusp v ∣₂ ≡ 1π' (suc (suc m))
      down {B = B} v f e = cong ST.∣_∣₂ (sym (natural v f))
        ∙ cong (ST.map (toΩ→fromSusp {A = X} {B = B})) e ∙ cong ST.∣_∣₂ zero

      peel : {A B : Pointed₀} (a : X →∙ A) (f : Susp∙ (typ A) →∙ B) →
        ST.∣ (Ω→ f ∘∙ toSuspPointed A) ∘∙ a ∣₂ ≡ 1π' (suc m) →
        ST.∣ f ∘∙ suspMap m a ∣₂ ≡ 1π' (suc (suc m))
      peel {A} a f e = cong ST.∣_∣₂ (cong (f ∘∙_) (sym (on-unit a)))
        ∙ down (toSuspPointed A ∘∙ a) f (cong ST.∣_∣₂ (sym (∘∙-assoc (Ω→ f) (toSuspPointed A) a)) ∙ e)

      last : {A : Pointed₀} (a : X →∙ A) → ST.∣ toSuspPointed A ∘∙ a ∣₂ ≡ 1π' (suc m) →
        ST.∣ suspMap m a ∣₂ ≡ 1π' (suc (suc m))
      last {A} a e = cong ST.∣_∣₂ (sym (on-unit a))
        ∙ cong (ST.map (toΩ→fromSusp {A = X} {B = Susp∙ (typ A)})) e ∙ cong ST.∣_∣₂ zero

  s₈ = toSuspPointed (S₊∙ 8)
  s₇ = Ω→ s₈ ∘∙ toSuspPointed (S₊∙ 7)
  s₆ = Ω→ s₇ ∘∙ toSuspPointed (S₊∙ 6)
  s₅ = Ω→ s₆ ∘∙ toSuspPointed (S₊∙ 5)
  s₄ = Ω→ s₅ ∘∙ toSuspPointed (S₊∙ 4)

unit : S₊∙ 3 →∙ ((Ω^ 6) (S₊∙ 9))
unit = Ω→ s₄ ∘∙ toSuspPointed (S₊∙ 3)

private
  module Chain (n : ℕ) (f : S₊∙ (suc n) →∙ S₊∙ 3) where
    f₄ = suspMap n f
    f₅ = suspMap (suc n) f₄
    f₆ = suspMap (suc (suc n)) f₅
    f₇ = suspMap (suc (suc (suc n))) f₆
    f₈ = suspMap (suc (suc (suc (suc n)))) f₇
    f₉ = suspMap (suc (suc (suc (suc (suc n))))) f₈

    abstract
      sends : ST.∣ unit ∘∙ f ∣₂ ≡ 1π' (suc n) → ST.∣ f₉ ∣₂ ≡ 1π' (suc (suc (suc (suc (suc (suc (suc n)))))))
      sends e = At.last _ f₈ (At.peel _ f₇ s₈ (At.peel _ f₆ s₇
        (At.peel _ f₅ s₆ (At.peel _ f₄ s₅ (At.peel n f s₄ e)))))

  module S = Range.Stem 3

abstract
  survives : (a : S₊∙ 6 →∙ S₊∙ 3) → ST.∣ a ∣₂ ≡ W.element →
    ST.∣ unit ∘∙ a ∣₂ ≡ 1π' 6 → W.element ≡ 1π' 6
  survives a rep kill = let e = S.stabilize 4
                            x = fst StemSeven.DoubleThree.double W.element
    in StemSeven.DoubleThree.injective W.element
      (sym (retEq (fst e) x) ∙ cong (invEq (fst e))
        (sym (cong (fst (fst e)) (cong (fst StemSeven.DoubleThree.double) rep))
          ∙ S.on-representative (Chain.f₅ 5 a) 4 ∙ Chain.sends 5 a kill
          ∙ sym (IsGroupHom.pres1 (snd e))) ∙ retEq (fst e) (1π' 8))

  forward : (v : S₊∙ 9 →∙ Ω (S₊∙ 3)) → ST.∣ Ω→ unit ∘∙ v ∣₂ ≡ 1π' 9 →
    fst Six.E ST.∣ botᵣ {A = S₊∙ 2} 9 v ∣₂ ≡ 1π' 16
  forward v p = cong (fst Six.E) (cong ST.∣_∣₂ same)
    ∙ Chain.sends 9 (toΩ→fromSusp v) (At.down 8 v unit p)
    where
    same : botᵣ {A = S₊∙ 2} 9 v ≡ toΩ→fromSusp v
    same j .fst north = north
    same j .fst south = north
    same j .fst (merid x i) = fst v x i
    same j .snd = refl
