{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.StableFiniteBound where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; _·_)
open import Cubical.Data.Int.Base using (pos; -_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (kernel-read)
open import StemThree.CyclicCoordinateBound using (coordinate-bound)

module _ {A D P : Group₀}
  (E : GroupHom A P) (H : GroupHom A ℤGroup) (s : GroupHom D P)
  (lift : (a : fst A) → fst H a ≡ pos 0 →
    PT.∥ Σ[ d ∈ fst D ] fst s d ≡ fst E a ∥₁)
  (w : fst A) (degree : (fst H w ≡ pos 2) ⊎ (fst H w ≡ - pos 2))
  (null : fst E w ≡ GroupStr.1g (snd P)) where
  private
    module AA = GroupStr (snd A)
    module PP = GroupStr (snd P)

    choose : (fst H w ≡ pos 2) ⊎ (fst H w ≡ - pos 2) →
      Σ[ v ∈ fst A ] (fst H v ≡ pos 2) × (fst E v ≡ PP.1g)
    choose (inl p) = w , p , null
    choose (inr p) = AA.inv w ,
      (IsGroupHom.presinv (snd H) w ∙ cong -_ p) ,
      (IsGroupHom.presinv (snd E) w ∙ cong PP.inv null ∙ GroupTheory.inv1g P)

    positive = choose degree

  bound-image : {m : ℕ} → Bound m (fst D) → ImageBound (2 · m) (fst E)
  bound-image bound = coordinate-bound E H 1 (fst positive)
    (fst (snd positive)) (snd (snd positive))
    (image-via (kernel-read E H) (fst s)
      (λ { (a , p) → lift a p }) (source-bound (fst s) bound))

  bound-target : {m : ℕ} → isSurjective E → Bound m (fst D) → Bound (2 · m) (fst P)
  bound-target onto bound = image-surjection (fst E) onto (bound-image bound)
