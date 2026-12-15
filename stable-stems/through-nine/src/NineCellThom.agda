{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineCellThom where

-- A Thom coordinate for the circle family pulled back from K(ℤ,2).
-- The fibrewise cup generator uses the path defining a point of the
-- bundle. Its sign under negation is therefore explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.S1 using (isGroupoidS¹)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; suspFun; congSuspEquiv)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as T
import Cubical.HITs.PropositionalTruncation as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel↑∙; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; -ₖ_; -ₖ^2)
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn≃ΩKn+1)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₖ-⌣ₖ; ⌣ₖ-0ₖ; -Distₗ; -Distᵣ)
open import StemSeven.ProjectiveExtension using (L)
open import NineCellInversion using (D; five)
import CohomologyCoordinates as C
import CoefficientShift as Shift
import DividedCoordinates as DC

B = coHomK 2
o = 0ₖ 2
F : B → Type₀
F z = o ≡ z
Q : B → Pointed₀
Q z = Susp∙ (F z)

orientation : (z : B) → typ (Q z) → B
orientation z north = o
orientation z south = z
orientation z (merid p i) = p i

private
  K = coHomK-ptd
  circle : S₊ 1 ≃ F o
  circle = compEquiv (invEquiv (isoToEquiv (T.truncIdempotentIso 3 isGroupoidS¹))) Kn≃ΩKn+1

  base : S₊∙ 2 ≃∙ Q o
  base = congSuspEquiv circle , refl

  unit : (x : S₊ 2) → orientation o (fst (fst base) x) ≡ T.∣ x ∣ₕ
  unit north = refl
  unit south = cong T.∣_∣ₕ (merid (ptSn 1))
  unit (merid x i) j = T.∣ compPath-filler
    (merid x) (sym (merid (ptSn 1))) (~ j) i ∣ₕ

  paths : (z : B) → T.∥ o ≡ z ∥ 2
  paths z = fst (isConnectedPath 2 (isConnectedKn 1) o z)

module On (A : AbGroup ℓ-zero) where
  Y = EM∙ A 12
  M = S₊∙ 2 →∙ Y ∙
  N : B → Pointed₀
  N z = Q z →∙ Y ∙

  private
    abstract
      identify : M ≡ EM∙ A 10
      identify = C.With.sphere A 2 10

    hom = isHomogeneousEM {G = A} 12
    pre : N o →∙ M
    pre = (λ h → h ∘∙ ≃∙map base) , →∙Homogeneous≡ hom refl

    at : (z : B) → o ≡ z → N z →∙ M
    at z = J (λ z _ → N z →∙ M) pre

    abstract
      sets : (z : B) → isSet (N z →∙ M)
      sets z = T.rec (isProp→isOfHLevelSuc 1 isPropIsSet)
        (J (λ z _ → isSet (N z →∙ M))
          (subst (λ X → isSet (X →∙ M)) (cong (λ X → X →∙ Y ∙) (ua∙ (fst base) (snd base)))
            (subst (λ X → isSet (X →∙ X)) (sym identify) (isOfHLevel↑∙ {G = A} {H = A} 0 9))))
        (paths z)

    abstract
      θ : (z : B) → N z →∙ M
      θ z = T.rec (sets z) (at z) (paths z)

      θ₀ : θ o ≡ pre
      θ₀ = cong (T.rec (sets o) (at o)) (isContr→isProp (isConnectedPath 2 (isConnectedKn 1) o o)
        (paths o) T.∣ refl ∣ₕ) ∙ JRefl (λ z _ → N z →∙ M) pre

    abstract
      equiv : (z : B) → isEquiv (fst (θ z))
      equiv z = T.rec (isProp→isOfHLevelSuc 1 (isPropIsEquiv _))
        (J (λ z _ → isEquiv (fst (θ z))) (subst (λ (f : N o →∙ M) → isEquiv (fst f))
          (sym θ₀) (isoToIsEquiv (invIso (post∘∙equiv {C = Y} base))))) (paths z)

    module Sft = Shift.On 2 8 A
    shift = Sft.shift (DC.cup 2 10)
    coefficients : (K 10 →∙ M) ≃ S.∥ (L → typ M) ∥₂
    coefficients = C.realize 10 D M , subst (C.Coordinates 10 D) (sym identify) (DC.On.U₁₀ A)

  coeff = K 12 →∙ Y
  column : coeff → (z : B) → K 10 →∙ N z
  column f z = a , →∙Homogeneous≡ hom (funExt λ y →
    cong (fst f) (⌣ₖ-0ₖ 2 10 (orientation z y)) ∙ snd f)
    where
    a : coHomK 10 → typ (N z)
    a d = (λ y → fst f (orientation z y ⌣ₖ d)) , cong (fst f) (0ₖ-⌣ₖ 2 10 d) ∙ snd f

  private
    abstract
      maps : isSet (K 10 →∙ M)
      maps = subst (λ X → isSet (K 10 →∙ X)) (sym identify)
        (isOfHLevel→∙EM 9 0 below)
        where
        below : isProp (K 10 →∙ EM∙ A 9)
        below f g = →∙Homogeneous≡ (isHomogeneousEM {G = A} 9) (funExt λ x →
            cong (T.rec (hLevelEM A 9) (fst f)) (isContr→isProp (isConnectedKn 9) T.∣ x ∣ₕ T.∣ pt (K 10) ∣ₕ)
          ∙ snd f ∙ sym (snd g)
          ∙ cong (T.rec (hLevelEM A 9) (fst g)) (isContr→isProp (isConnectedKn 9) T.∣ pt (K 10) ∣ₕ T.∣ x ∣ₕ))

      law : (f : coeff) (z : B) → θ z ∘∙ column f z ≡ shift f
      law f z = T.rec (isProp→isOfHLevelSuc 1 (maps _ _))
        (J (λ z _ → θ z ∘∙ column f z ≡ shift f) (cong (_∘∙ column f o) θ₀
          ∙ →∙Homogeneous≡ (isHomogeneous→∙ hom) (funExt λ d →
            →∙Homogeneous≡ hom (funExt λ s → cong (fst f) (cong (_⌣ₖ d) (unit s)))))) (paths z)

    display : {U W : Type₀} (c : U → L → W) → isEquiv (λ u → S.∣ c u ∣₂) →
      (w : L → W) → P.∥ Σ[ u ∈ U ] c u ≡ w ∥₁
    display c p w = let u , eq = fst (isEquiv.equiv-proof p S.∣ w ∣₂) in
      P.map (u ,_) (Iso.fun (S.PathIdTrunc₀Iso {a = c u} {b = w}) eq)

    abstract
      choose : (w : L → typ M) → P.∥ Σ[ f ∈ coeff ] fst (shift f) ∘ D ≡ w ∥₁
      choose = display (λ f → fst (shift f) ∘ D)
        (snd (compEquiv (shift , Sft.shifts (DC.cup 2 10)) coefficients))

      cancel : (z : B) (v : typ (N z)) (f : coeff) (d : coHomK 10) →
        fst (shift f) d ≡ fst (θ z) v → v ≡ fst (column f z) d
      cancel z v f d r = isoFunInjective (equivToIso (fst (θ z) , equiv z))
        v (fst (column f z) d) (sym r ∙ sym (cong (λ t → fst t d) (law f z)))

  abstract
    represent : (b : L → B) (h : (x : L) → typ (N (b x))) →
      P.∥ Σ[ f ∈ coeff ] ((x : L) → h x ≡ fst (column f (b x)) (D x)) ∥₁
    represent b h = P.map (λ { (f , r) → f , λ x → cancel (b x) (h x) f (D x) (funExt⁻ r x) })
      (choose (λ x → fst (θ (b x)) (h x)))
