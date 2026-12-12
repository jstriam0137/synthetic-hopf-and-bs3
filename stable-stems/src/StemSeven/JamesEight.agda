{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesEight where

-- Every class killed by four in π₁₀(S³) comes from the eight-skeleton
-- of the total space. There is no assertion that a chosen lift in
-- the homotopy group of that skeleton is itself killed by four.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
open import StemSeven.FromThree using (S)
open import StemSeven.MooreGeometry using (Represents; section)
open import StemSeven.MooreJamesCell using (R; b)
open import StemSeven.CellChain using (Chain; module On)
open import StemSeven.JamesChain using (stages)
open import StemSeven.JamesNine using (module Final)
import StemSeven.ChainEight as Lower
import StemSeven.ConeFive as F

private
  module H = GroupStr (snd S)
  a = botᵣIso {A = S₊∙ 2} 9
  abstract
    loops : Represents (idfun L)
    loops = ST.elim (λ _ → isProp→isSet T.squash₁) λ g →
      T.∣ fst (Iso.inv a g) , Read.pointed 8 (Iso.inv a g) ∙ cong ST.∣_∣₂ (Iso.sec a g) ∣₁

    total : Represents (λ (x : R) → fst x)
    total x = T.rec T.squash₁ (λ { (y , p) → T.map
      (λ { (z , q) → z , cong (Sphere.value 8) q ∙ p }) (section b y) }) (loops x)

module For (t : Chain R) where
  open On t
  open Lower.For t public using (X₈; read₈; Reaches)
  open Lower.For t using (f; w; compress)

  private
    abstract
      represent : Represents f
      represent x = T.rec T.squash₁ (λ { (y , p) → T.map
        (λ h → (λ z → fst (h z)) , cong (Sphere.value 8)
          (funExt λ z → cong fst (snd (h z))) ∙ p)
        (Dim.sphere 9 (λ z → fiber link (y z)) (λ z → covers (y z))) }) (total x)

  abstract
    times-five : (x : fst S) → Reaches (pos 5 ℤ[ S ]· x)
    times-five x = T.rec T.squash₁ (λ { (y , p) → subst Reaches
      (cong (pos 5 ℤ[ S ]·_) p) (compress (F.five w (Final.multiple t)) y) }) (represent x)

    four : (x : fst S) → pos 4 ℤ[ S ]· x ≡ H.1g → Reaches x
    four x p = subst Reaches (cong (x H.·_) p ∙ H.·IdR x) (times-five x)

  Along : {G : Group₀} → GroupHom S G → Type₀
  Along E = (z : S₊ 9 → X₈) →
    pos 4 ℤ[ S ]· Sphere.value 8 (read₈ ∘ z) ≡ H.1g →
    isInKer E (Sphere.value 8 (read₈ ∘ z))

Test : {G : Group₀} → GroupHom S G → Type₀
Test E = T.∥ Σ[ t ∈ Chain R ] For.Along t E ∥₁

module _ {G : Group₀} (E : GroupHom S G) where
  abstract
    reduce : Test E → (x : fst S) → pos 4 ℤ[ S ]· x ≡ H.1g → isInKer E x
    reduce test x p = T.rec (GroupStr.is-set (snd G) _ _) (λ { (t , h) →
      T.rec (GroupStr.is-set (snd G) _ _) (λ { (z , q) →
        cong (fst E) (sym q) ∙ h z (cong (pos 4 ℤ[ S ]·_) q ∙ p) }) (For.four t x p) }) test

    necessary : ((x : fst S) → pos 4 ℤ[ S ]· x ≡ H.1g → isInKer E x) → Test E
    necessary kill = T.map (λ t → t , λ z → kill (Sphere.value 8 (For.read₈ t ∘ z))) stages
