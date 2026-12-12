{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module MeridionalTwelve where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; cong-∙; assoc; lUnit)
open import Cubical.Foundations.Path using (compPathl-isEquiv)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int using (ℤ; pos; abs)
open import Cubical.HITs.Sn using (S₊; S₊∙; σSn; σ-invSphere; invSphere)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.HSpace using (HSpace; LeftInvHSpace)
open import PointwiseSpherePowers using (module Powers)
open import Cubical.Homotopy.Group.Base
open import FirstColumnDegree using (degree; degree-iso; degree-id)
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
open import SpherePolarAntipode using (polar-antipode; antipode₆-is-reflection)

private
  S = S₊∙ 7
  o = pt (S₊∙ 6)
  N = pt S
  Loop = N ≡ N

-- Negate the polar coordinate and the equatorial direction recursively.
antipode₆ : S₊ 6 → S₊ 6
antipode₆ = polar-antipode 5

excursion : S₊ 6 → Loop
excursion v = merid v ∙ sym (merid (antipode₆ v))

word : ℕ → Loop → Loop
word zero p = refl
word (suc k) p = p ∙ word k p

private
  realize : (S₊ 6 → Loop) → S →∙ S
  realize r .fst north = N
  realize r .fst south = N
  realize r .fst (merid v i) = r v i
  realize r .snd = refl

two : S →∙ S
two = realize excursion

-- Each meridian runs six times from north to south and back.
twelve : S →∙ S
twelve = realize (λ v → word 6 (excursion v))

private
  normalize : (v : S₊ 6) → excursion v ≡ (σSn 6 v ∙ σSn 6 v)
  normalize v = cong (λ a → merid v ∙ sym (merid a)) (antipode₆-is-reflection v)
              ∙ (λ k → compPath-filler (merid v) (sym (merid o)) k
                      ∙ sym (compPath-filler (merid (invSphere v)) (sym (merid o)) k))
              ∙ cong (σSn 6 v ∙_) (cong sym (σ-invSphere 5 v))

  base-excursion : excursion o ≡ refl
  base-excursion = normalize o
    ∙ cong₂ _∙_ (rCancel (merid o)) (rCancel (merid o)) ∙ sym (rUnit refl)

  twice-id : two ≡ ∙Π (idfun∙ S) (idfun∙ S)
  twice-id k .fst north = N
  twice-id k .fst south = N
  twice-id k .fst (merid v i) =
    (normalize v ∙ cong₂ _∙_ (rUnit (σSn 6 v)) (rUnit (σSn 6 v))) k i
  twice-id k .snd = refl

  projected-loop : (r : S₊ 6 → Loop) → r o ≡ refl → (v : S₊ 6) →
    (refl ∙∙ cong (fst (realize r)) (σSn 6 v) ∙∙ refl) ≡ r v
  projected-loop r ro v = sym (rUnit _)
    ∙ cong-∙ (fst (realize r)) (merid v) (sym (merid o))
    ∙ cong (r v ∙_) (cong sym ro) ∙ sym (rUnit (r v))

  word-base : (k : ℕ) → word k (excursion o) ≡ refl
  word-base zero = refl
  word-base (suc k) = cong₂ _∙_ base-excursion (word-base k) ∙ sym (rUnit refl)

  step : (k : ℕ) →
    ∙Π two (realize (λ v → word k (excursion v)))
      ≡ realize (λ v → word (suc k) (excursion v))
  step k t .fst north = N
  step k t .fst south = N
  step k t .fst (merid v i) = cong₂ _∙_ (projected-loop excursion base-excursion v)
    (projected-loop (λ x → word k (excursion x)) (word-base k) v) t i
  step k t .snd = refl

  fold : (k : ℕ) → pinchMultiple k two ≡ realize (λ v → word k (excursion v))
  fold zero t .fst north = N
  fold zero t .fst south = N
  fold zero t .fst (merid v i) = N
  fold zero t .snd = refl
  fold (suc k) = cong (∙Π two) (fold k) ∙ step k

  G = π'Gr 6 S
  deg : GroupHom G ℤGroup
  deg = Iso.fun (fst degree-iso) , snd degree-iso

  even : ℕ → ℕ
  even zero = zero
  even (suc n) = suc (suc (even n))

  doubled-fold : (n : ℕ) → pinchMultiple n two ≡ pinchMultiple (even n) (idfun∙ S)
  doubled-fold zero = refl
  doubled-fold (suc n) = cong₂ ∙Π twice-id (doubled-fold n)
    ∙ sym (∙Π-assoc (idfun∙ S) (idfun∙ S) (pinchMultiple (even n) (idfun∙ S)))

twelve-pinch : twelve ≡ pinchMultiple 12 (idfun∙ S)
twelve-pinch = sym (fold 6) ∙ doubled-fold 6

degree-two : degree two ≡ pos 2
degree-two = cong degree twice-id
  ∙ IsGroupHom.pres· (snd deg) ST.∣ idfun∙ S ∣₂ ST.∣ idfun∙ S ∣₂
  ∙ cong₂ (Cubical.Algebra.Group.Base.GroupStr._·_ (snd ℤGroup)) degree-id degree-id

degree-twelve : degree twelve ≡ pos 12
degree-twelve = cong degree (sym (fold 6))
  ∙ cong (fst deg) (sym (pinchMultiple-class 6 6 two))
  ∙ homPresℤ· deg ST.∣ two ∣₂ (pos 6)
  ∙ cong (pos 6 ℤ[ ℤGroup ]·_) degree-two


-- Three of the six excursions are the loop used in MeridionalTwelveCaps.half.
half-point : word 3 (excursion o) ≡ refl
half-point = word-base 3

half∙ : S₊∙ 6 →∙ Ω (S₊∙ 7)
half∙ = (λ v → word 3 (excursion v)) , half-point

private
  doubled-word : (k : ℕ) (p : Loop) → word k (p ∙ p) ≡ word (even k) p
  doubled-word zero p = refl
  doubled-word (suc k) p = sym (assoc p p (word k (p ∙ p)))
    ∙ cong (λ z → p ∙ (p ∙ z)) (doubled-word k p)

half-is-six-word : (v : S₊ 6) → fst half∙ v ≡ word 6 (σSn 6 v)
half-is-six-word v = cong (word 3) (normalize v) ∙ doubled-word 3 (σSn 6 v)

private
  right-law : {y : S₊ 7} (p : N ≡ y) → p ∙ refl ≡ p
  right-law = J (λ y p → p ∙ refl ≡ p) (sym (lUnit (refl {x = N})))

  concatH : HSpace (Ω S)
  HSpace.μ concatH = _∙_
  HSpace.μₗ concatH p = sym (lUnit p)
  HSpace.μᵣ concatH = right-law
  HSpace.μₗᵣ concatH = sym (JRefl (λ y p → p ∙ refl ≡ p) (sym (lUnit (refl {x = N}))))

  concat-invertible : LeftInvHSpace concatH
  LeftInvHSpace.μ-equiv concat-invertible p = compPathl-isEquiv p

  module LP = Powers (Ω S) 5 concatH concat-invertible
  unit = toSuspPointed (S₊∙ 6)

  word-computes : (k : ℕ) (v : S₊ 6) →
    fst (LP.pointwisePower k unit) v ≡ word k (σSn 6 v)
  word-computes zero v = refl
  word-computes (suc k) v = cong (σSn 6 v ∙_) (word-computes k v)

six-word∙ : S₊∙ 6 →∙ Ω (S₊∙ 7)
six-word∙ = (λ v → word 6 (σSn 6 v)) , sym (word-computes 6 o) ∙ snd (LP.pointwisePower 6 unit)

half-is-six-word∙ : half∙ ≡ six-word∙
half-is-six-word∙ = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt half-is-six-word)

half-six : ST.∣ half∙ ∣₂ ≡
  (pos 6 ℤ[ π'Gr 5 (Ω (S₊∙ 7)) ]· ST.∣ toSuspPointed (S₊∙ 6) ∣₂)
half-six = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt (λ v → half-is-six-word v ∙ sym (word-computes 6 v))))
  ∙ LP.pointwisePower-class 6 unit
