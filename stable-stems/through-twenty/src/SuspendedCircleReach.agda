{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedCircleReach where

-- Double suspension of a connected model of the circle bundle
-- still maps onto the corresponding homotopy group of S³.
-- After evaluating once, split off the suspension summand of S⁴.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; merid; north; south; suspFun; suspFun∙; suspFunComp)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; botᵣIso)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
open import SuspendedClasses using (normalize; pointed)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.FourthStem using (q; chart)
import CircleReach
import UnstableQuaternion

module From (n : ℕ) {X : Type₀} (i : X → R) where
  Y = Susp∙ (Susp X)
  G = π'Gr (3 + n) (S₊∙ 3)
  H = π'Gr (4 + n) (S₊∙ 4)
  E = suspMapπ'Hom {A = S₊∙ 3} (3 + n)
  private
    module A = UnstableQuaternion.Given q chart (3 + n)
    module U = GroupStr (snd A.B)
    module W = GroupStr (snd H)
    r : GroupHom H G
    r = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv A.splitting))
      (snd , makeIsGroupHom (λ _ _ → refl))

    eval : Susp X → S₊ 3
    eval north = north
    eval south = north
    eval (merid x j) = fst (i x) j

    m = suspFun∙ eval
    post = π'∘∙Hom (4 + n) m

    abstract
      split : (x : fst G) → fst r (fst E x) ≡ x
      split x = cong snd (cong (invEq (fst A.splitting)) (sym (A.formula U.1g x
        ∙ cong (W._· fst E x) (IsGroupHom.pres1 (snd A.post))
        ∙ W.·IdL _)) ∙ retEq (fst A.splitting) _)

    module FromSphere (v : S₊ (3 + n) → X) where
      y : S₊∙ (5 + n) →∙ Y
      y = suspFun∙ (suspFun v)
      loop = fst ∘ i ∘ v
      a = loop (ptSn (3 + n))
      t : S₊∙ (3 + n) →∙ Ω (S₊∙ 3)
      t = (λ x → loop x ∙ sym a) , rCancel a
      u = Iso.fun (botᵣIso {A = S₊∙ 2} (3 + n)) t
      abstract
        same : (p : a ≡ refl) → eval ∘ suspFun v ≡ fst u
        same p = funExt λ { north → refl ; south → refl
          ; (merid x j) → λ k → (rUnit (loop x) ∙ cong (λ b → loop x ∙ sym b) (sym p)) k j }

        sends : fst post S.∣ y ∣₂ ≡ fst E (Sphere.value (2 + n) loop)
        sends = Tr.rec (S.squash₂ _ _) (λ p →
          pointed (isConnectedSubtr 3 2 (sphereConnected 4)) (m ∘∙ y) (suspFun∙ (fst u))
            (sym (suspFunComp eval (suspFun v)) ∙ cong suspFun (same p))
            ∙ cong S.∣_∣₂ (normalize (3 + n) u))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 1
            (isConnectedPath 3 (sphereConnected 3) _ _)) a refl))

  read : GroupHom (π'Gr (4 + n) Y) G
  read = compGroupHom post r

  abstract
    represents : (v : S₊ (3 + n) → X) →
      fst read S.∣ suspFun∙ (suspFun v) ∣₂ ≡ Sphere.value (2 + n) (fst ∘ i ∘ v)
    represents v = cong (fst r) (FromSphere.sends v) ∙ split _

module At (n : ℕ) {X : Type₀} (i : X → R) (c : isConnectedFun (4 + n) i) where
  open From n i public
  abstract
    onto : isSurjective read
    onto x = T.map (λ { (v , t) → S.∣ suspFun∙ (suspFun v) ∣₂ ,
      represents v ∙ t }) (CircleReach.From.reach n i c x)
