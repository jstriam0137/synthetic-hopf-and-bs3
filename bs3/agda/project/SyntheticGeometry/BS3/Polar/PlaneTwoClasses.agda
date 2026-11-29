{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.PlaneTwoClasses where

-- Integral degree-two classes of the actual plane have just the two
-- possible values zero and the produced pinch.  This uses the proved
-- H²(S²;Z) generator calculation, the complete pinch factorization and
-- its null double.  It does not truncate the plane to a groupoid.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Int using (ℤ; pos; _+_; ·Comm)
import Cubical.Data.Empty as Empty
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·≡·; homPresℤ·; rUnitℤ·)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.GroupStructure using (coHomGr; coHomMorph)
import Cubical.ZCohomology.Groups.Sn as Sphere
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K
import SyntheticGeometry.BS3.FiniteExtensions.PrimitiveSignLift as Parity
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
import SyntheticGeometry.BS3.Polar.PlanePinch as Pinch

Classes : Type₁
Classes = coHom 2 Plane

private
  H = coHomGr 2 Plane
  module G = GroupStr (H .snd)

zero : Classes
zero = G.1g

pinch-class : Classes
pinch-class = ST.∣ Pinch.pinch ∣₂

private
  coefficient-restriction : GroupIso (coHomGr 2 K.K) (coHomGr 2 (S₊ 2))
  coefficient-restriction = ST.setTruncIso (Tr.univTrunc 4 {B = K.K , K.K-level})
    , coHomMorph 2 (Tr.∣_∣ {n = 3}) .snd

  integers : GroupIso (coHomGr 2 K.K) ℤGroup
  integers = compGroupIso coefficient-restriction (Sphere.Hⁿ-Sⁿ≅ℤ 1)

  identity-generator : Iso.fun (integers .fst) ST.∣ idfun K.K ∣₂ ≡ pos 1
  identity-generator = Sphere.HⁿSⁿ-gen 1

  inverse-generator : Iso.inv (integers .fst) (pos 1) ≡ ST.∣ idfun K.K ∣₂
  inverse-generator = cong (Iso.inv (integers .fst)) (sym identity-generator)
    ∙ Iso.ret (integers .fst) ST.∣ idfun K.K ∣₂

  from-integers : GroupHom ℤGroup H
  from-integers = compGroupHom (GroupIso→GroupHom (invGroupIso integers))
    (coHomMorph 2 Pinch.pinch)
  φ : ℤ → Classes
  φ = from-integers .fst
  module Map = IsGroupHom (from-integers .snd)

  one-value : φ (pos 1) ≡ pinch-class
  one-value = cong (coHomMorph 2 Pinch.pinch .fst) inverse-generator

  two-value : φ (pos 2) ≡ zero
  two-value = Map.pres· (pos 1) (pos 1)
    ∙ cong₂ G._·_ one-value one-value
    ∙ cong ST.∣_∣₂ (funExt (λ x → sym (Pinch.double-null x)))

  doubles-zero : (n : ℤ) → φ (n + n) ≡ zero
  doubles-zero n = cong φ (sym (·Comm n (pos 2)) ∙ ℤ·≡· n (pos 2))
    ∙ homPresℤ· from-integers (pos 2) n
    ∙ cong (λ x → n ℤ[ H ]· x) two-value
    ∙ rUnitℤ· H n

  parity-value : (n : ℤ) → Σ[ b ∈ Bool ] φ (Parity.bit b) ≡ φ n
  parity-value n = finish (Parity.representation n)
    where
    finish : (Σ[ j ∈ ℤ ] Σ[ b ∈ Bool ] n ≡ (j + j) + Parity.bit b)
      → Σ[ b ∈ Bool ] φ (Parity.bit b) ≡ φ n
    finish (j , b , p) = b , sym (cong φ p
      ∙ Map.pres· (j + j) (Parity.bit b)
      ∙ cong (λ x → G._·_ x (φ (Parity.bit b))) (doubles-zero j)
      ∙ G.·IdL (φ (Parity.bit b)))

  represented : (a : Classes) → PT.∥ Σ[ n ∈ ℤ ] φ n ≡ a ∥₁
  represented = ST.elim (λ _ → isProp→isSet PT.squash₁)
    (λ f → PT.map make (Pinch.Factor.plane (K.K , K.point) K.K-connected K.K-level f))
    where
    make : {f : Plane → K.K}
      → (Σ[ g ∈ (K.K → K.K) ] ((x : Plane) → g (Pinch.pinch x) ≡ f x))
      → Σ[ n ∈ ℤ ] φ n ≡ ST.∣ f ∣₂
    make (g , h) = Iso.fun (integers .fst) ST.∣ g ∣₂ ,
      cong (coHomMorph 2 Pinch.pinch .fst) (Iso.ret (integers .fst) ST.∣ g ∣₂)
        ∙ cong ST.∣_∣₂ (funExt h)

color : Bool → Classes
color false = zero
color true = pinch-class

private
  color-value : (b : Bool) → φ (Parity.bit b) ≡ color b
  color-value false = Map.pres1
  color-value true = one-value

two-values : (a : Classes) → PT.∥ Σ[ b ∈ Bool ] color b ≡ a ∥₁
two-values a = PT.map make (represented a)
  where
  make : (Σ[ n ∈ ℤ ] φ n ≡ a) → Σ[ b ∈ Bool ] color b ≡ a
  make (n , p) = parity-value n .fst , sym (color-value (parity-value n .fst))
    ∙ parity-value n .snd ∙ p

nonzero-is-pinch : (a : Classes) → (a ≡ zero → Empty.⊥) → a ≡ pinch-class
nonzero-is-pinch a nonzero = PT.rec (ST.squash₂ a pinch-class) choose (two-values a)
  where
  choose : (Σ[ b ∈ Bool ] color b ≡ a) → a ≡ pinch-class
  choose (false , p) = Empty.rec (nonzero (sym p))
  choose (true , p) = sym p
