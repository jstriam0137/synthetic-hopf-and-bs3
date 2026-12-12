{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdPairing where

-- Take the two line restrictions after forming a pairing with
-- suspensions in the projective coordinates. The third input is
-- normalized at its basepoint before applying the sphere adjunction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (Susp; Susp∙; merid; north; south; suspFun)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base
open import ThirdTargets public using (Z; A; K; G)
open import ThirdLine using (X; Y; mark; inclusion)

M = X × X × S₊ 2
Bottom = S₊ 2 × S₊ 2 × S₊ 2
Target = (Ω^ 3) Z
Family = M → typ Target

axes : Bottom → M
axes (x , y , z) = inclusion x , inclusion y , z

cone : {B : Pointed₀} {U : Type₀} → (U → typ (Ω B)) → Susp U → typ B
cone {B} f north = pt B
cone {B} f south = pt B
cone f (merid u i) = f u i

read : (S₊ 2 → typ Target) → typ ((Ω^ 5) Z)
read f = Iso.fun (IsoSphereMapΩ {A = Target} 2)
  ((λ z → f z ∙ sym (f (ptSn 2))) , rCancel (f (ptSn 2)))

D = Susp∙ (Susp (typ Y))

outer : S₊∙ 5 →∙ D
outer = suspFun (suspFun (fst mark)) , refl

module On (F : Family) where
  section : (x y : X) → typ ((Ω^ 5) Z)
  section x y = read (λ z → F (x , y , z))

  curves : typ D → X → typ ((Ω^ 2) Z)
  curves v y = cone (cone (cone (λ x → section x y))) v

  pair : typ D → Y →∙ A
  pair v = cone (curves v) , refl

  lowered : typ D → typ K
  lowered v = pair v ∘∙ mark

  private
    at-base : (x : S₊ 3) → fst (lowered north) x ≡ refl
    at-base north = refl
    at-base south = refl
    at-base (merid x i) = refl

  bottom : S₊∙ 5 →∙ K
  bottom = (lowered ∘ fst outer) , →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt at-base)

  value : fst G
  value = ST.∣ bottom ∣₂
