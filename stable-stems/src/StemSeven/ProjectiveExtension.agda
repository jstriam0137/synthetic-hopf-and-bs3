{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveExtension where

-- The obstruction to extending an ordinary map CPⁿ → ΩS³ over the next
-- projective cell. Normalizing the restriction by its base value defines
-- a specific class, without any choice of a path to the constant loop.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻; botᵣIso; hom-botᵣ⁻)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1)
import SyntheticGeometry.PathProjective as PP
import SyntheticGeometry.BS3.TorusSource as TS
import SyntheticGeometry.BS3.Polar.JoinMaps as J
open import TorusSmallRestriction using (BT)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)

module CP = PP.Projective (typ BT) (pt BT)

circle : typ (Ω BT) ≃ S₊ 1
circle = compEquiv (invEquiv (EM≃ΩEM+1 {G = ℤAbGroup} 1)) (fst TS.Circle.equivalence)

line : CP.HP 1 ≃ S₊ 2
line = compEquiv CP.line-suspension (isoToEquiv (S.congSuspIso (equivToIso circle)))

L = typ (Ω (S₊∙ 3))
power : ℕ → L → L
power zero u = refl
power (suc k) u = u ∙ power k u

basis : CP.HP 1 → L
basis z = S.toSusp (S₊∙ 2) (fst line z)

private
  loose : (v : L) → PT.∥ v ≡ refl ∥₁
  loose v = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
    (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3))) v refl))

module Sphere (k : ℕ) (f : S₊ (suc k) → L) where
  private
    center = f (ptSn (suc k))
    based : S₊∙ (suc k) →∙ Ω (S₊∙ 3)
    based = (λ x → f x ∙ sym center) , rCancel center

    susp = botᵣIso {A = S₊∙ 2} (suc k)
    adj = Iso.inv susp
    r = Iso.fun susp based

  value : π' (suc (suc k)) (S₊∙ 3)
  value = ST.∣ r ∣₂

  Null : ℕ → Type₀
  Null d = pos d ℤ[ π'Gr (suc k) (S₊∙ 3) ]· value ≡ 1π' (suc (suc k))

  private
    zero-loop : (x : S₊ (suc k)) → fst (adj (const∙ _ _)) x ≡ refl
    zero-loop x i = doubleCompPath-filler refl refl refl (~ i)

    module Choose (c : center ≡ refl) where
      single : (x : S₊ (suc k)) → fst (adj r) x ≡ f x
      single x = cong (λ g → fst g x) (Iso.ret susp based)
        ∙ cong (λ y → f x ∙ sym y) c ∙ sym (rUnit (f x))

      read : (d : ℕ) (x : S₊ (suc k)) → fst (adj (pinchMultiple d r)) x ≡ power d (f x)
      read zero = zero-loop
      read (suc d) x = cong (λ g → fst g x) (hom-botᵣ⁻ {A = S₊∙ 2} (suc k) r (pinchMultiple d r))
        ∙ cong₂ _∙_ (single x) (read d x)

  abstract
    to-null : (d : ℕ) → Null d → PT.∥ ((x : S₊ (suc k)) → power d (f x) ≡ refl) ∥₁
    to-null d eq = PT.map2 (λ c p x →
      sym (Choose.read c d x) ∙ cong (λ g → fst (adj g) x) p ∙ zero-loop x)
      (loose center) (Iso.fun ST.PathIdTrunc₀Iso (sym (pinchMultiple-class (suc k) d r) ∙ eq))

    from-null : (d : ℕ) → ((x : S₊ (suc k)) → power d (f x) ≡ refl) → Null d
    from-null d null = PT.rec (ST.squash₂ _ _) (λ c → pinchMultiple-class (suc k) d r
      ∙ cong ST.∣_∣₂ (sym (Iso.sec susp _) ∙ cong (Iso.fun susp)
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
          Choose.read c d x ∙ null x ∙ sym (zero-loop x))) ∙ Iso.sec susp _))
      (loose center)

private
  next : (n : ℕ) → suc (suc (n + n) + 1) ≡ suc (suc n + suc n)
  next n = cong (λ m → suc (suc m))
    (+-suc (n + n) 0 ∙ cong suc (+-zero (n + n)) ∙ sym (+-suc n n))

  coords : (n : ℕ) → CP.coordinates n (pt BT) ≃ S₊ (suc (n + n))
  coords zero = circle
  coords (suc n) = subst (λ d → CP.coordinates (suc n) (pt BT) ≃ S₊ d) (next n)
    (compEquiv (J.map-equiv (coords n) circle) (fst (joinSphereEquiv∙ (suc (n + n)) 1)))

total : (n : ℕ) → CP.Total n ≃ S₊ (suc (n + n))
total n = compEquiv (CP.total-coordinates n) (coords n)

attach : (n : ℕ) → S₊ (suc (n + n)) → CP.HP n
attach n = CP.projection n ∘ invEq (total n)

obs : (n : ℕ) → (CP.HP n → L) → π' (suc (suc (n + n))) (S₊∙ 3)
obs n f = Sphere.value (n + n) (f ∘ attach n)

E : ℕ → ℕ → Type₀
E n d = (x : π' (suc (suc (n + n))) (S₊∙ 3)) →
  pos d ℤ[ π'Gr (suc (n + n)) (S₊∙ 3) ]· x ≡ 1π' _

Extension : (n d : ℕ) → (CP.HP n → L) → Type₀
Extension n d f = Σ[ g ∈ (CP.HP (suc n) → L) ]
  ((u : CP.HP n) → g (CP.inclusion n u) ≡ power d (f u))

abstract
  extend' : (n d : ℕ) (f : CP.HP n → L) →
    pos d ℤ[ π'Gr (suc (n + n)) (S₊∙ 3) ]· obs n f ≡ 1π' _ →
    PT.∥ Extension n d f ∥₁
  extend' n d f killed = PT.map build (Sphere.to-null (n + n) (f ∘ attach n) d killed)
    where
    build : ((x : S₊ (suc (n + n))) → power d (f (attach n x)) ≡ refl) → Extension n d f
    build nul = g ∘ fst (CP.Successor.successor n) , (λ _ → refl)
      where
      g : P.Pushout (CP.projection n) (λ _ → tt) → L
      g (P.inl z) = power d (f z)
      g (P.inr _) = refl
      g (P.push a i) = (cong (power d ∘ f ∘ CP.projection n) (sym (retEq (total n) a))
        ∙ nul (fst (total n) a)) i

  extend : (n d : ℕ) → E n d → (f : CP.HP n → L) → PT.∥ Extension n d f ∥₁
  extend n d exp f = extend' n d f (exp (obs n f))
